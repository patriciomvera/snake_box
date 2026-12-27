import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s22908 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16643981356) (lf 90117) (lf 90117)) (node (lf 26940786647049) (lf 9371981919621785370682) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107603027) (lf 1071957877390688292) (lf 6107603027) (lf 6107603027)) (lf 3195163)) (node (node (lf 221195) (lf 126458467762266) (lf 221195) (lf 221195)) (node (lf 1387172460461703204) (lf 116555346903124) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 120410617757850) (lf 3342673)) (node (node (lf 83572884127876) (lf 1008926169741606952) (lf 83572884127876) (lf 83572884127876)) (node (lf 140200686117051) (lf 7305703361494888349704) (lf 140200686117051) (lf 140200686117051)) (lf 9076870067985174806694) (lf 10201653272)) (node (node (lf 12819095707) (lf 105559827677236) (lf 12819095707) (lf 12819095707)) (node (lf 15503794375) (lf 738671709728833556) (lf 15503794375) (lf 15503794375)) (lf 17114800375) (lf 109961363914776))) (node (node (node (lf 1204359) (lf 12214435894) (lf 1204359) (lf 1204359)) (node (lf 102266259726474) (lf 1144024264971223112) (lf 102266259726474) (lf 102266259726474)) (node (lf 12544308438262509764628) (lf 891803991053746214) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3195179)) (node (node (lf 253963) (lf 16643981418) (lf 253963) (lf 253963)) (node (lf 105015777091735) (lf 123152416669792) (lf 105015777091735) (lf 105015777091735)) (lf 15101321423) (lf 3408225)) (node (node (lf 100615985488019) (lf 5100699692) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581121) (lf 74773770665992) (lf 1581121) (lf 1581121)) (lf 13355992209000575549482) (lf 13422911560)) (node (node (lf 1008911880453079192) (lf 1035944469373550644) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13490512069) (lf 6272586621870053474326) (lf 13490512069) (lf 13490512069)) (lf 1040507) (lf 1008889885857513496))) (node (node (node (lf 11074084997) (lf 116561118134336) (lf 11074084997) (lf 11074084997)) (node (lf 4228243495) (lf 109958277136456) (lf 4228243495) (lf 4228243495)) (node (lf 1843413) (lf 108864000032838) (lf 1843413) (lf 1843413)) (lf 3522869)) (node (node (lf 1433759) (lf 109955995041832) (lf 1433759) (lf 1433759)) (node (lf 136902151184567) (lf 5903624711100845686792) (lf 136902151184567) (lf 136902151184567)) (lf 15101313184) (lf 3285391)) (node (node (lf 12416393365) (lf 981894675969933356) (lf 12416393365) (lf 12416393365)) (node (lf 5570601027) (lf 8191020978444014092300) (lf 5570601027) (lf 5570601027)) (lf 140203773452495) (lf 17046790270)) (node (node (lf 29140078370853) (lf 1144050653250650164) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 765696604417376282) (lf 44535388921869) (lf 44535388921869)) (lf 140203706269886) (lf 954846691000483864))) (node (node (node (lf 1122313) (lf 14630469708) (lf 1122313) (lf 1122313)) (node (lf 11215841098488869093392) (lf 1144037459110920268) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1117015867118911640) (lf 3547567)) (node (node (lf 11879456905) (lf 102261695397928) (lf 11879456905) (lf 11879456905)) (node (lf 102816351084699) (lf 720650712538939400) (lf 102816351084699) (lf 102816351084699)) (lf 61029942616103) (lf 3375485)) (node (node (lf 1302559) (lf 123152416636972) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 828744804740546580) (lf 55531042054213) (lf 55531042054213)) (lf 2023635) (lf 100064886882358)) (node (node (lf 88859811120682653817520134) (lf 864793389747929146) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6375989319) (lf 6494001601647080685604) (lf 6375989319) (lf 6375989319)) (lf 3260681) (lf 15033172008)))) (node (node (node (node (lf 155659) (lf 13422362676) (lf 155659) (lf 155659)) (node (lf 10920940892388331929636) (lf 8265096213702441074752) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14295916691) (lf 882795692287361060) (lf 14295916691) (lf 14295916691)) (lf 3244321)) (node (node (lf 1269899) (lf 15033204832) (lf 1269899) (lf 1269899)) (node (lf 1499191) (lf 9150621005030519259220) (lf 1499191) (lf 1499191)) (lf 6241869901) (lf 3424597)) (node (node (lf 116558232961156) (lf 1144034160575987752) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117039) (lf 101164197216264) (lf 140200686117039) (lf 140200686117039)) (lf 66527500755017) (lf 83571944030232)) (node (node (lf 14966841503) (lf 1008916274136809524) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 6494019607249497178132) (lf 1646665) (lf 1646665)) (lf 17114783975) (lf 10201366552))) (node (node (node (lf 1335435) (lf 12214632502) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 954873079279550536) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728711) (lf 101166881767472) (lf 1728711) (lf 1728711)) (lf 3457325)) (node (node (lf 647215) (lf 100059182366760) (lf 647215) (lf 647215)) (node (lf 105015642841239) (lf 9150621011627589025888) (lf 105015642841239) (lf 105015642841239)) (lf 14967070927) (lf 3391845)) (node (node (lf 1253401) (lf 6711312428) (lf 1253401) (lf 1253401)) (node (lf 175926222913568) (lf 5682263784414951669772) (lf 175926222913568) (lf 175926222913568)) (lf 69826438324327) (lf 14227767307)) (node (node (lf 2617548835) (lf 119853479051316) (lf 2617548835) (lf 2617548835)) (node (lf 110514207752328) (lf 6272631657866327261206) (lf 110514207752328) (lf 110514207752328)) (lf 1007709) (lf 1143997876691959832))) (node (node (node (lf 13221601413) (lf 136352327729216) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 981901273039798348) (lf 11879702695) (lf 11879702695)) (node (lf 1843401) (lf 891817185193279550) (lf 1843401) (lf 1843401)) (lf 3359035)) (node (node (lf 1187857) (lf 123151745187880) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 7231790284410349322248) (lf 136352328261814) (lf 136352328261814)) (lf 7181492323) (lf 3359091)) (node (node (lf 12416393353) (lf 6711509036) (lf 12416393353) (lf 12416393353)) (node (lf 14161584323) (lf 6272586616372495335436) (lf 14161584323) (lf 14161584323)) (lf 1007735) (lf 100059182333963)) (node (node (lf 55528894275589) (lf 8486403093894271664182) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388872717) (lf 855785095008075808) (lf 44535388872717) (lf 44535388872717)) (lf 3195139) (lf 83569998069784))) (node (node (node (lf 79791760533807327459983364) (lf 868428) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105564995960976) (lf 1144040757645852748) (lf 105564995960976) (lf 105564995960976)) (lf 51133398212635) (lf 3227975)) (node (node (lf 1543675923) (lf 954873077803057192) (lf 1543675923) (lf 1543675923)) (node (lf 102816283967642) (lf 828752500516749320) (lf 102816283967642) (lf 102816283967642)) (lf 131407143526599) (lf 3473789)) (node (node (lf 6375612447) (lf 136347495727148) (lf 6375612447) (lf 6375612447)) (node (lf 954873085387358340) (lf 6051252713483388846100) (lf 954873085387358340) (lf 954873085387358340)) (lf 1728691) (lf 109960223293512)) (node (node (lf 127005875364007) (lf 8043681238323460374586) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 6494019616045590200356) (lf 14966972619) (lf 14966972619)) (lf 3162383) (lf 16643981352)))) (node (node (node (node (lf 548883) (lf 15033172020) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 8486484164185122619456) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569923) (lf 909817290051633188) (lf 14698569923) (lf 14698569923)) (lf 3227943)) (node (node (lf 42334217674757) (lf 139653010145376) (lf 42334217674757) (lf 42334217674757)) (node (lf 11437260579116744491030) (lf 1008926170412744794) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1826911) (lf 3359067)) (node (node (lf 84022336846697872777953286) (lf 1144037459110920232) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551866543) (lf 7305793433487435923464) (lf 140200551866543) (lf 140200551866543)) (lf 66527500738601) (lf 360459)) (node (node (lf 10625756950164884619280) (lf 119852807847988) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57729796874311) (lf 7305793440084505690132) (lf 57729796874311) (lf 57729796874311)) (lf 16577781943) (lf 139648178307096))) (node (node (node (lf 7158066364012550996100) (lf 12482871354) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 8486484168583169130568) (lf 1433647) (lf 1433647)) (node (lf 2023623) (lf 882809992917844030) (lf 2023623) (lf 2023623)) (lf 3244337)) (node (node (lf 1302673) (lf 116553870049320) (lf 1302673) (lf 1302673)) (node (lf 135801968320663) (lf 1144050653250650212) (lf 135801968320663) (lf 135801968320663)) (lf 17114587295) (lf 3539301)) (node (node (lf 18143619751945) (lf 900819985864507436) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288670369) (lf 6272559594774731063308) (lf 106115288670369) (lf 106115288670369)) (lf 13503584176538449985582) (lf 15033524320)) (node (node (lf 11476967587) (lf 123152013983796) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 891795194960723990) (lf 58829979623499) (lf 58829979623499)) (lf 14093884496544902529118) (lf 7822284261949826400280))) (node (node (node (lf 73735) (lf 119860189937736) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 1144030862041055308) (lf 12819226795) (lf 12819226795)) (node (lf 1646745) (lf 108858631127110) (lf 1646745) (lf 1646745)) (lf 3162431)) (node (node (lf 3288473609) (lf 139646432870440) (lf 3288473609) (lf 3288473609)) (node (lf 1531963) (lf 828744803935240200) (lf 1531963) (lf 1531963)) (lf 57731139018789) (lf 3375481)) (node (node (lf 85232590957989897410068490) (lf 981901273039798316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 738667310071709708) (lf 15235342531) (lf 15235342531)) (lf 1007715) (lf 126452897726504)) (node (node (lf 1351812) (lf 100062269636662) (lf 1351812) (lf 1351812)) (node (lf 1695823) (lf 999900283084193824) (lf 1695823) (lf 1695823)) (lf 3293443) (lf 426024))) (node (node (node (lf 110510650499205) (lf 123159530176596) (lf 110510650499205) (lf 110510650499205)) (node (lf 3557187603) (lf 981901273710936148) (lf 3557187603) (lf 3557187603)) (lf 104576584816600607743361050) (lf 3490121)) (node (node (lf 10403111059) (lf 116553870311464) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956091) (lf 738665112659066888) (lf 69823350956091) (lf 69823350956091)) (lf 135805726941351) (lf 3383707)) (node (node (lf 4228112407) (lf 981884780365135924) (lf 4228112407) (lf 4228112407)) (node (lf 116561655931012) (lf 7010483405318030360596) (lf 116561655931012) (lf 116561655931012)) (lf 958549) (lf 1008926172627337306)) (node (node (lf 1035927981531652230) (lf 102261292892218) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040845519) (lf 765702103586127908) (lf 16040845519) (lf 16040845519)) (lf 3293455) (lf 13422362668)))) (node (node (node (node (lf 1138821) (lf 16643981364) (lf 1138821) (lf 1138821)) (node (lf 90068884532267570048622602) (lf 1008916274136842312) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12544308438262509879364) (lf 828759099599880230) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3408169)) (node (node (lf 9463480452) (lf 17046683748) (lf 9463480452) (lf 9463480452)) (node (lf 11437512784544503480342) (lf 9150621008329054142554) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 12913288357932668928030) (lf 3162463)) (node (node (lf 10268893331) (lf 1117019159478976552) (lf 10268893331) (lf 10268893331)) (node (lf 7084410014100092207262) (lf 891787498379329544) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 13282128667113555558440) (lf 1138740)) (node (node (lf 123708011454617) (lf 136347495530548) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535120437257) (lf 891794095449096212) (lf 44535120437257) (lf 44535120437257)) (lf 1693419988264583272) (lf 981868287690604568))) (node (node (node (lf 4630585349) (lf 12483117114) (lf 4630585349) (lf 4630585349)) (node (lf 7449485359) (lf 1008916274405441608) (lf 7449485359) (lf 7449485359)) (node (lf 14161600663) (lf 999906881764573252) (lf 14161600663) (lf 14161600663)) (lf 3391797)) (node (node (lf 1433739) (lf 136347495268392) (lf 1433739) (lf 1433739)) (node (lf 9076626847213796245654) (lf 738671711003901972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1585320401457348688) (lf 3391851)) (node (node (lf 101715094462601) (lf 102261292744748) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115221553312) (lf 7231790286609372577804) (lf 106115221553312) (lf 106115221553312)) (lf 16040911055) (lf 868363)) (node (node (lf 12013887651) (lf 136347495727156) (lf 12013887651) (lf 12013887651)) (node (lf 119860593516682) (lf 6272640667264605274138) (lf 119860593516682) (lf 119860593516682)) (lf 140203773386943) (lf 900803495069286424))) (node (node (node (lf 1122439) (lf 13422641224) (lf 1122439) (lf 1122439)) (node (lf 16040583343) (lf 1117012562409111628) (lf 16040583343) (lf 16040583343)) (lf 15101239449) (lf 3350935)) (node (node (lf 5436219409) (lf 864793387331960872) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957909018) (lf 7305604282303086018568) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 13134604253569890156580) (lf 3473785)) (node (node (lf 981871590588432522) (lf 119853881704492) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1613893) (lf 792710507210866700) (lf 1613893) (lf 1613893)) (lf 811059) (lf 109960223064116)) (node (node (lf 56628540153895) (lf 8486457137089800208438) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747535) (lf 891800692518862880) (lf 7449747535) (lf 7449747535)) (lf 3547567) (lf 13422362664))) (node (node (node (lf 900803497552822404) (lf 136353669906516) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12282388627) (lf 9371927890719907987540) (lf 12282388627) (lf 12282388627)) (lf 120410684874907) (lf 3178833)) (node (node (lf 14161240211) (lf 139646433067048) (lf 14161240211) (lf 14161240211)) (node (lf 96111964126363120197550110) (lf 747672310303211528) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1108016365720846502) (lf 3539327)) (node (node (lf 10805829783) (lf 102261292744756) (lf 10805829783) (lf 10805829783)) (node (lf 12027736542807803314182) (lf 6272631656766815633428) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 8121147447) (lf 10200973336)) (node (node (lf 57727112241189) (lf 9371927876426256826426) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750363153) (lf 792723699739787300) (lf 53331750363153) (lf 53331750363153)) (lf 3227927) (lf 15033172012))))) (node (node (node (node (node (lf 155653) (lf 17046683692) (lf 155653) (lf 155653)) (node (lf 57727649128485) (lf 1144016568390074426) (lf 57727649128485) (lf 57727649128485)) (node (lf 12470404363979179180050) (lf 855774096133701668) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 3244315)) (node (node (lf 352267) (lf 14630600794) (lf 352267) (lf 352267)) (node (lf 1387172460461703188) (lf 1117009263874310228) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 999919527894007962) (lf 3277139)) (node (node (lf 954846693886673028) (lf 119853479051304) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691372719) (lf 792708308187611144) (lf 106115691372719) (lf 106115691372719)) (lf 66527500755045) (lf 83571943735320)) (node (node (lf 14966579355) (lf 109956263641140) (lf 14966579355) (lf 14966579355)) (node (lf 15503777987) (lf 6494001592850987663380) (lf 15503777987) (lf 15503777987)) (lf 16712130791) (lf 10201169944))) (node (node (node (lf 1335431) (lf 116560447045686) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 8043735289215570313288) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295802005) (lf 891803992664358950) (lf 14295802005) (lf 14295802005)) (lf 3244331)) (node (node (lf 385035) (lf 17046683754) (lf 385035) (lf 385035)) (node (lf 101717107859607) (lf 1117015860944076896) (lf 101717107859607) (lf 101717107859607)) (lf 17114603743) (lf 3490145)) (node (node (lf 12282159251) (lf 116553870114860) (lf 12282159251) (lf 12282159251)) (node (lf 35738356162593) (lf 999873891047030792) (lf 35738356162593) (lf 35738356162593)) (lf 13355992209000575352874) (lf 1138764)) (node (node (lf 8265006124671624741008) (lf 116555346772020) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 110514274869385) (lf 828750302432985110) (lf 110514274869385) (lf 110514274869385)) (lf 1007723) (lf 83569594957848))) (node (node (node (lf 13221568645) (lf 123158187999296) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 1117002666804543560) (lf 7449468967) (lf 7449468967)) (node (lf 1745097) (lf 122058139484240) (lf 1745097) (lf 1745097)) (lf 3359031)) (node (node (lf 1695903) (lf 5100699688) (lf 1695903) (lf 1695903)) (node (lf 136901614297241) (lf 6051198663690790535176) (lf 136901614297241) (lf 136901614297241)) (lf 1859683) (lf 3309935)) (node (node (lf 101715631349897) (lf 1035937872303685676) (lf 101715631349897) (lf 101715631349897)) (node (lf 5033746499) (lf 666609717644263436) (lf 5033746499) (lf 5033746499)) (lf 1144045712428351662) (lf 9060122664)) (node (node (lf 55528357437477) (lf 837769592960401462) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132458688581) (lf 6272631663363885400096) (lf 51132458688581) (lf 51132458688581)) (lf 1148553160883421374) (lf 9371900836136794882072))) (node (node (node (lf 22541666230281) (lf 15033172044) (lf 22541666230281) (lf 22541666230281)) (node (lf 11215908654132681310224) (lf 126450683117644) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1794139) (lf 3195205)) (node (node (lf 11879587985) (lf 1116994970222805032) (lf 11879587985) (lf 11879587985)) (node (lf 104466155454634) (lf 720650714149552136) (lf 104466155454634) (lf 104466155454634)) (lf 57731273252903) (lf 3391869)) (node (node (lf 2214846491) (lf 1117015860944044076) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 7305586274501646270484) (lf 55531042086981) (lf 55531042086981)) (lf 2023603) (lf 900825487650652224)) (node (node (lf 88859811120685952419553286) (lf 864793390150582330) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731143) (lf 828753601907441700) (lf 7449731143) (lf 7449731143)) (lf 3293449) (lf 819240)))) (node (node (node (node (lf 286731) (lf 622644) (lf 286731) (lf 286731)) (node (lf 10920940888539839889416) (lf 954868680830386240) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1794259) (lf 882795693897973796) (lf 1794259) (lf 1794259)) (lf 3277089)) (node (node (lf 1400971) (lf 126458870415456) (lf 1400971) (lf 1400971)) (node (lf 34638307680295) (lf 1117009263874359380) (lf 34638307680295) (lf 34638307680295)) (lf 6510321749) (lf 3473749)) (node (node (lf 116558434312324) (lf 123152013983784) (lf 116558434312324) (lf 116558434312324)) (node (lf 140200686117023) (lf 101164197412872) (lf 140200686117023) (lf 140200686117023)) (lf 66527500754985) (lf 1008889888475185176)) (node (node (lf 8191210140627843104918) (lf 109957874253876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453701) (lf 891813891221798932) (lf 44535120453701) (lf 44535120453701)) (lf 2089207) (lf 126454038577176))) (node (node (node (lf 1335443) (lf 12214681654) (lf 1335443) (lf 1335443)) (node (lf 1351106279510458404) (lf 9371900862525073948744) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728663) (lf 891809488611885104) (lf 1728663) (lf 1728663)) (lf 3522861)) (node (node (lf 81605370723245044590002182) (lf 102258474057768) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 100617327796375) (lf 9372063005305799114848) (lf 100617327796375) (lf 100617327796375)) (lf 17114587355) (lf 3424613)) (node (node (lf 18143619768341) (lf 126450682724396) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691389105) (lf 5903624713299868942348) (lf 106115691389105) (lf 106115691389105)) (lf 69826438324303) (lf 14228217940)) (node (node (lf 2885984291) (lf 1035947767908483124) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 738672809240461334) (lf 1663051) (lf 1663051)) (lf 208915397509212) (lf 8486340027006813945880))) (node (node (node (lf 13221666949) (lf 139650862661696) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 1008922871206674508) (lf 12819243183) (lf 12819243183)) (node (lf 2040033) (lf 891817186803892286) (lf 2040033) (lf 2040033)) (lf 3391803)) (node (node (lf 1140957193) (lf 6711312424) (lf 1140957193) (lf 1140957193)) (node (lf 136351858475160) (lf 7305577260705321746440) (lf 136351858475160) (lf 136351858475160)) (lf 15504007363) (lf 3391859)) (node (node (lf 6789122479188201341064) (lf 126450682921004) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15235326147) (lf 6272631652368769122316) (lf 15235326147) (lf 15235326147)) (lf 974947) (lf 109960223064104)) (node (node (lf 11074289796) (lf 900819988146356278) (lf 11074289796) (lf 11074289796)) (node (lf 51132727140365) (lf 882806692772347936) (lf 51132727140365) (lf 51132727140365)) (lf 3227907) (lf 1143997876692353048))) (node (node (node (lf 79791760605864921497911300) (lf 16643981388) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 139646433312844) (lf 1466419) (lf 1466419)) (lf 52232909840411) (lf 3260743)) (node (node (lf 5570207763) (lf 981894675969933352) (lf 5570207763) (lf 5570207763)) (node (lf 855786745484361882) (lf 7231862342004387381256) (lf 855786745484361882) (lf 855786745484361882)) (lf 131407143526567) (lf 3506557)) (node (node (lf 2080595991) (lf 139646433263660) (lf 2080595991) (lf 2080595991)) (node (lf 109964384813188) (lf 6125039689778361270292) (lf 109964384813188) (lf 109964384813188)) (lf 135255098540210) (lf 119856096297036)) (node (node (lf 819750800901554310) (lf 900822186766958650) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 828755800930730020) (lf 16040714443) (lf 16040714443)) (lf 3211535) (lf 17046683688)))) (node (node (node (node (lf 548899) (lf 819252) (lf 548899) (lf 548899)) (node (lf 58827831894059) (lf 981890278997311552) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569875) (lf 90166933454884) (lf 14698569875) (lf 14698569875)) (lf 3260711)) (node (node (lf 9887652990688889487364) (lf 15435874404) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437512784544503578662) (lf 1117012562409193562) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 69825498701915) (lf 3440987)) (node (node (lf 10256524826167014998022) (lf 126450683117608) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140200551866527) (lf 882780299124572168) (lf 140200551866527) (lf 140200551866527)) (lf 57731139051561) (lf 1138732)) (node (node (lf 87046201075363972919787536) (lf 123151745384500) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535120453641) (lf 7453367392674450538516) (lf 44535120453641) (lf 44535120453641)) (lf 2023607) (lf 83565836828696))) (node (node (node (lf 1089541) (lf 116560715481146) (lf 1089541) (lf 1089541)) (node (lf 3288719403) (lf 981894677043822664) (lf 3288719403) (lf 3288719403)) (node (lf 1630359) (lf 104465953325118) (lf 1630359) (lf 1630359)) (lf 3309873)) (node (node (lf 1433745) (lf 119852807585832) (lf 1433745) (lf 1433745)) (node (lf 7010591510958326464662) (lf 1144050653250650218) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9371954918371161129118) (lf 3359079)) (node (node (lf 88520954929289) (lf 954863182198259756) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115624272048) (lf 6493920523659648335884) (lf 106115624272048) (lf 106115624272048)) (lf 13503584176538181550126) (lf 819211)) (node (node (lf 11476983971) (lf 1035951066443415604) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 891795196571336726) (lf 58829979639883) (lf 58829979639883)) (lf 14093884496544902529086) (lf 864774698050256920))) (node (node (node (lf 188423) (lf 123158724870216) (lf 188423) (lf 188423)) (node (lf 16040452267) (lf 1008926169741606988) (lf 16040452267) (lf 16040452267)) (node (lf 2039961) (lf 999907975907491910) (lf 2039961) (lf 2039961)) (lf 3244351)) (node (node (lf 5435957257) (lf 981884780365135912) (lf 5435957257) (lf 5435957257)) (node (lf 34638576050203) (lf 7305586267904576503816) (lf 34638576050203) (lf 34638576050203)) (lf 13134604255219359170628) (lf 3408249)) (node (node (lf 120409073901723) (lf 116555346772012) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161633475) (lf 738667311682322444) (lf 14161633475) (lf 14161633475)) (lf 1007699) (lf 139646432772107)) (node (node (lf 1368103) (lf 1116992771199696950) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 101165808025632) (lf 5436465227) (lf 5436465227)) (lf 3318163) (lf 12214255656))) (node (node (node (lf 684626317392527492) (lf 14227898452) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3959873587) (lf 8486484175180238897236) (lf 3959873587) (lf 3959873587)) (lf 122610245066955) (lf 3195211)) (node (node (lf 12013723795) (lf 123151745384488) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956087) (lf 6494001586253917896712) (lf 69823350956087) (lf 69823350956087)) (lf 131407143297191) (lf 3408255)) (node (node (lf 6375596055) (lf 100062269456436) (lf 6375596055) (lf 6375596055)) (node (lf 56629748359235) (lf 7305631310497920057364) (lf 56629748359235) (lf 56629748359235)) (lf 958517) (lf 136348770959460)) (node (node (lf 8486322024707295297670) (lf 8043735281518988918842) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 828759099465662500) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3326223) (lf 622636)))) (node (node (node (node (lf 1204357) (lf 17046683700) (lf 1204357) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 109957874286664) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308438262509879316) (lf 792724799251415078) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3457321)) (node (node (lf 253969) (lf 15435907174) (lf 253969) (lf 253969)) (node (lf 105015777091763) (lf 1117012562409242714) (lf 105015777091763) (lf 105015777091763)) (lf 12913288357382577569822) (lf 3277151)) (node (node (lf 100615985504407) (lf 100059182432300) (lf 100615985504407) (lf 100615985504407)) (node (lf 9371810785588751483038) (lf 8191246156226359771144) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 13282196222757367775272) (lf 12214951990)) (node (node (lf 123708011454609) (lf 139646433067060) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259970569) (lf 891794097059708948) (lf 57729259970569) (lf 57729259970569)) (lf 206716307161204) (lf 83569594925080))) (node (node (node (lf 4630814725) (lf 139650460008506) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 1008916274808094792) (lf 3154468903) (lf 3154468903)) (node (lf 16577716423) (lf 107764488405060) (lf 16577716423) (lf 16577716423)) (lf 3424565)) (node (node (lf 1302663) (lf 139646432804904) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651826838) (lf 101166076616740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1585320401457348640) (lf 3441003)) (node (node (lf 10268893321) (lf 102261695397932) (lf 10268893321) (lf 10268893321)) (node (lf 1597507) (lf 7305577262904345001996) (lf 1597507) (lf 1597507)) (lf 16040911023) (lf 1138794)) (node (node (lf 15235113123) (lf 139646433263668) (lf 15235113123) (lf 15235113123)) (node (lf 119860392116362) (lf 6494019610548032061466) (lf 119860392116362) (lf 119860392116362)) (lf 140204243271902) (lf 900803495471939608))) (node (node (node (lf 1237127) (lf 136352864600136) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 1144034160575987788) (lf 1450033) (lf 1450033)) (lf 16711852233) (lf 3408193)) (node (node (lf 9731940489) (lf 981886979388424232) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276715) (lf 828750301493461000) (lf 105015911276715) (lf 105015911276715)) (lf 13134604255219358924836) (lf 3539321)) (node (node (lf 981886983952621706) (lf 1117012562409111596) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 55530236715075) (lf 76972793921548) (lf 55530236715075) (lf 55530236715075)) (lf 679987) (lf 9328951348)) (node (node (lf 56628540203047) (lf 954863183674900534) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302214727) (lf 891800694129475616) (lf 5302214727) (lf 5302214727)) (lf 3383707) (lf 622632))) (node (node (node (lf 900803498022609030) (lf 139652204838996) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12550824099) (lf 1008922871475208276) (lf 12550824099) (lf 12550824099)) (lf 122060489244874) (lf 3244369)) (node (node (lf 7748434236364146507923) (lf 981901273039798312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96114251527134608588390430) (lf 747672311913824264) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1071983720075411622) (lf 83571943604235)) (node (node (lf 12819112095) (lf 102261695397940) (lf 12819112095) (lf 12819112095)) (node (lf 12027736546106405347334) (lf 6493992585651732906004) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 8523800679) (lf 100065759117336)) (node (node (lf 26940786663433) (lf 1008908577824047162) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396576851988690042896) (lf 792723701350400036) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3277079) (lf 819244))))) (node (node (node (node (node (lf 286725) (lf 12214255668) (lf 286725) (lf 286725)) (node (lf 57727112224777) (lf 1116998268757835840) (lf 57727112224777) (lf 57727112224777)) (node (lf 1745107) (lf 7305793448880598712356) (lf 1745107) (lf 1745107)) (lf 3277083)) (node (node (lf 614411) (lf 136354072559706) (lf 614411) (lf 614411)) (node (lf 11363716796102272647188) (lf 1144030862041186388) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 6510321755) (lf 3375445)) (node (node (lf 116558434312338) (lf 1035947767908483112) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115691372703) (lf 882806691161735176) (lf 106115691372703) (lf 106115691372703)) (lf 57731273498697) (lf 83565568262155)) (node (node (lf 12819095703) (lf 954873077803057204) (lf 12819095703) (lf 12819095703)) (node (lf 15503843527) (lf 747678907372978196) (lf 15503843527) (lf 15503843527)) (lf 2040055) (lf 116558433779736))) (node (node (node (lf 1597575) (lf 119858981978166) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 8265096218100487585864) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112082825364) (lf 91266445082662) (lf 117112082825364) (lf 117112082825364)) (lf 3309867)) (node (node (lf 385055) (lf 139654620758136) (lf 385055) (lf 385055)) (node (lf 135802102669479) (lf 1144037459110953056) (lf 135802102669479) (lf 135802102669479)) (lf 15101321375) (lf 3514795)) (node (node (lf 12282224791) (lf 119852807651372) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028272) (lf 1071931485487693832) (lf 175926223028272) (lf 175926223028272)) (lf 13355992207350703931434) (lf 14227767303)) (node (node (lf 1008911880453030032) (lf 1144030862041055284) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490512009) (lf 7305631311597431685142) (lf 13490512009) (lf 13490512009)) (lf 1007707) (lf 83569997611032))) (node (node (node (lf 10000375941) (lf 12885721152) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 1144024264971419720) (lf 7449600047) (lf 7449600047)) (node (lf 2040021) (lf 12348883024) (lf 2040021) (lf 2040021)) (lf 3424567)) (node (node (lf 1695919) (lf 116553870114856) (lf 1695919) (lf 1695919)) (node (lf 136902151184537) (lf 6124985639985762959368) (lf 136902151184537) (lf 136902151184537)) (lf 6913040483) (lf 3342703)) (node (node (lf 10805780617) (lf 109958276907052) (lf 10805780617) (lf 10805780617)) (node (lf 13356277955) (lf 8781316788803793485836) (lf 13356277955) (lf 13356277955)) (lf 1958065) (lf 9328558120)) (node (node (lf 55528894308389) (lf 9150422830154240180278) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 828752502127362080) (lf 42336231399437) (lf 42336231399437)) (lf 3162371) (lf 981868288764755992))) (node (node (node (lf 40134926082057) (lf 819276) (lf 40134926082057) (lf 40134926082057)) (node (lf 12953460911) (lf 136347495727180) (lf 12953460911) (lf 12953460911)) (lf 51133398278219) (lf 3162439)) (node (node (lf 792721505079361672) (lf 105560230330408) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 104466155454618) (lf 6125057697579801018376) (lf 104466155454618) (lf 104466155454618)) (lf 61029808136231) (lf 3416479)) (node (node (lf 2214846487) (lf 1144037459110920236) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 8191029990041315360788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1859795) (lf 954873081225707592)) (node (node (lf 88859811120685952352403462) (lf 900822185156345914) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 747687703466000420) (lf 7449862223) (lf 7449862223)) (lf 3326217) (lf 15435874344)))) (node (node (node (node (lf 548875) (lf 14227767348) (lf 548875) (lf 548875)) (node (lf 10920940892388331913224) (lf 8486457142587358347328) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1728707) (lf 891802891542118436) (lf 1728707) (lf 1728707)) (lf 3162407)) (node (node (lf 1663115) (lf 15033253984) (lf 1663115) (lf 1663115)) (node (lf 34638307581975) (lf 9372062998708729348180) (lf 34638307581975) (lf 34638307581975)) (lf 6510321741) (lf 3490133)) (node (node (lf 1237015) (lf 123152416636968) (lf 1237015) (lf 1237015)) (node (lf 105015911309471) (lf 7305766411889671651336) (lf 105015911309471) (lf 105015911309471)) (lf 57731273269289) (lf 1138728)) (node (node (lf 1318945) (lf 1035937872303685684) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 101165002719252) (lf 57729259987013) (lf 57729259987013)) (lf 17114783927) (lf 10201415704))) (node (node (node (lf 1597587) (lf 136351656640566) (lf 1597587) (lf 1597587)) (node (lf 1351104630041640972) (lf 8265123239698251857992) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1827015) (lf 891809490222497840) (lf 1827015) (lf 1827015)) (lf 3178801)) (node (node (lf 1187979) (lf 109955994976296) (lf 1187979) (lf 1187979)) (node (lf 105015642742935) (lf 1117019159478976612) (lf 105015642742935) (lf 105015642742935)) (lf 14967070879) (lf 3457381)) (node (node (lf 13745439023113) (lf 136347495333932) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691389089) (lf 6051198665889813790732) (lf 106115691389089) (lf 106115691389089)) (lf 69826438324271) (lf 14630871130)) (node (node (lf 2886000675) (lf 1117012562409111604) (lf 2886000675) (lf 2886000675)) (node (lf 58829174317131) (lf 882806692101259286) (lf 58829174317131) (lf 58829174317131)) (lf 2089087) (lf 837753100688637976))) (node (node (node (lf 13221798021) (lf 13422395464) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 1035944469373550668) (lf 16040468655) (lf 16040468655)) (node (lf 1843353) (lf 107759119499332) (lf 1843353) (lf 1843353)) (lf 3440955)) (node (node (lf 5435957261) (lf 126450682724392) (lf 5435957261) (lf 5435957261)) (node (lf 1116998273120780440) (lf 666607517010395144) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 15504007331) (lf 3424627)) (node (node (lf 1269787) (lf 136347495530540) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 828752500785184780) (lf 13624729795) (lf 13624729795)) (lf 974931) (lf 116557292929064)) (node (node (lf 1351842) (lf 9371846809433940754486) (lf 1351842) (lf 1351842)) (node (lf 12249052440094493458500) (lf 891813892027105312) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 3252619) (lf 1035911484293300248))) (node (node (node (lf 79791760605869319544422404) (lf 17046683724) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3691421747) (lf 1144050653250650188) (lf 3691421747) (lf 3691421747)) (lf 50033349713947) (lf 3293511)) (node (node (lf 1812127763) (lf 109957874253864) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 7305649318299359805448) (lf 1564735) (lf 1564735)) (lf 127008828350631) (lf 3539325)) (node (node (lf 4228112411) (lf 1144050653250650156) (lf 4228112411) (lf 4228112411)) (node (lf 954873085387358340) (lf 6493974571253223391252) (lf 954873085387358340) (lf 954873085387358340)) (lf 991349) (lf 123154631229516)) (node (node (lf 1035923583015338118) (lf 8486403096093294919738) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 7010528450110397169700) (lf 14966972615) (lf 14966972615)) (lf 3244303) (lf 426028)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15435874356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 954873077803089992) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132995625029) (lf 999889284209819684) (lf 51132995625029) (lf 51132995625029)) (lf 3309863)) (node (node (lf 79174300680324) (lf 868452) (lf 79174300680324) (lf 79174300680324)) (node (lf 11437512784544503578646) (lf 1144034160576069722) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 69825498701855) (lf 3473755)) (node (node (lf 10256632915856673923078) (lf 136347495727144) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 140200551833775) (lf 882780300735184904) (lf 140200551833775) (lf 140200551833775)) (lf 66527500509225) (lf 1105972)) (node (node (lf 106113677910169) (lf 6711509044) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729259986953) (lf 882786896194338836) (lf 57729259986953) (lf 57729259986953)) (lf 2039929) (lf 83566373699608))) (node (node (node (lf 1409359877) (lf 119859250413626) (lf 1409359877) (lf 1409359877)) (node (lf 3288719399) (lf 9150566955237920948296) (lf 3288719399) (lf 3288719399)) (node (lf 2023575) (lf 891820490707484740) (lf 2023575) (lf 2023575)) (lf 3326257)) (node (node (lf 1695889) (lf 123151745122344) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925158) (lf 666609718516678668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843297) (lf 3309929)) (node (node (lf 101715631349911) (lf 100062269456428) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115624272032) (lf 828743704692031500) (lf 106115624272032) (lf 106115624272032)) (lf 110621361574202983892762670) (lf 1138788)) (node (node (lf 12013854883) (lf 1117015860944044084) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 6272631660065350516762) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 14093884496544902398014) (lf 900803493458673688))) (node (node (node (lf 319495) (lf 13422592072) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 119853479051340) (lf 12819226791) (lf 12819226791)) (lf 15101239497) (lf 3277119)) (node (node (lf 3288604689) (lf 100062269456424) (lf 3288604689) (lf 3288604689)) (node (lf 32439015923739) (lf 675614716265152520) (lf 32439015923739) (lf 32439015923739)) (lf 13134604255219359170596) (lf 3424633)) (node (node (lf 120409073868947) (lf 1144030862041055276) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 747674509326467084) (lf 15235375299) (lf 15235375299)) (lf 1007667) (lf 136348770959404)) (node (node (lf 30239321546787) (lf 8043735279319965663286) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436465223) (lf 1071957877122252832) (lf 5436465223) (lf 5436465223)) (lf 3350935) (lf 12482723880))) (node (node (node (lf 7379382255801213173892) (lf 126458065109076) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12550856883) (lf 981901274113589332) (lf 12550856883) (lf 12550856883)) (lf 122610245066907) (lf 3457357)) (node (node (lf 14161207443) (lf 6711509032) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956063) (lf 828753600028393480) (lf 69823350956063) (lf 69823350956063)) (lf 135805189808295) (lf 3441023)) (node (node (lf 6375858207) (lf 1144014369366392884) (lf 6375858207) (lf 6375858207)) (node (lf 12027628456416746422278) (lf 720657311219318804) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 8523817079) (lf 10200875032)) (node (node (lf 26940786663461) (lf 954865382295502906) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412361) (lf 7010555471708161441828) (lf 53331750412361) (lf 53331750412361)) (lf 3162391) (lf 14227767340)))) (node (node (node (node (lf 1335429) (lf 105565330604086) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 1035937872303718472) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12544308434414017740820) (lf 792724800862027814) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3522857)) (node (node (lf 385041) (lf 136354877866086) (lf 385041) (lf 385041)) (node (lf 101717107957927) (lf 1144034160576118874) (lf 101717107957927) (lf 101717107957927)) (lf 15101321435) (lf 3318163)) (node (node (lf 10671562903) (lf 102258474123308) (lf 10671562903) (lf 10671562903)) (node (lf 9371810785588483047582) (lf 891787499989942280) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 61030076604459) (lf 12483387450)) (node (node (lf 864779649745617040) (lf 981901273039798324) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 57729796874249) (lf 909808493958610964) (lf 57729796874249) (lf 57729796874249)) (lf 206716307144808) (lf 1143997876691861528))) (node (node (node (lf 9463472261) (lf 109964048269376) (lf 9463472261) (lf 9463472261)) (node (lf 4228243499) (lf 9371954905720602493000) (lf 4228243499) (lf 4228243499)) (node (lf 14966907031) (lf 1071964475802632260) (lf 14966907031) (lf 14966907031)) (lf 3473717)) (node (node (lf 1433735) (lf 100059182432296) (lf 1433735) (lf 1433735)) (node (lf 9076653868811560468630) (lf 90168208719908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1585320401323032608) (lf 3457387)) (node (node (lf 12416393367) (lf 109956263641132) (lf 12416393367) (lf 12416393367)) (node (lf 4765294659) (lf 7453151215494289850380) (lf 4765294659) (lf 4765294659)) (lf 17114718415) (lf 16644104312)) (node (node (lf 1351717) (lf 1117019159478976564) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 7010528444612839030810) (lf 981897982089117834) (lf 981897982089117834)) (lf 140204243271870) (lf 9371846792941266337816))) (node (node (node (lf 1368199) (lf 139651399532616) (lf 1368199) (lf 1368199)) (node (lf 35737416605737) (lf 123152416637004) (lf 35737416605737) (lf 35737416605737)) (lf 14295834777) (lf 3440961)) (node (node (lf 10805715085) (lf 1008908577555300392) (lf 10805715085) (lf 10805715085)) (node (lf 105015911276699) (lf 7231844327605877866504) (lf 105015911276699) (lf 105015911276699)) (lf 1892455) (lf 3187075)) (node (node (lf 981886983751221386) (lf 1144034160575987756) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 46734412161093) (lf 5903633724897170210836) (lf 46734412161093) (lf 46734412161093)) (lf 111830139851395718072385586) (lf 136348770959412)) (node (node (lf 88858040197222780681601030) (lf 1008906378800791606) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989323) (lf 87967910199328) (lf 6375989323) (lf 6375989323)) (lf 3178761) (lf 14227767336))) (node (node (node (lf 1138699) (lf 123159932829786) (lf 1138699) (lf 1138699)) (node (lf 12550824083) (lf 9150593983432754987092) (lf 12550824083) (lf 12550824083)) (lf 122060489244826) (lf 3260753)) (node (node (lf 1220629) (lf 116554944118824) (lf 1220629) (lf 1220629)) (node (lf 96114251522628260181950494) (lf 8781397851398063046664) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1108012517094375590) (lf 1138695)) (node (node (lf 14966595743) (lf 1116994970222805044) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106338197510) (lf 7231862348601457147924) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8523800631) (lf 102264782405656)) (node (node (lf 57727649128487) (lf 102261695742010) (lf 57727649128487) (lf 57727649128487)) (node (lf 12396644407632502259728) (lf 909828290805055524) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3293463) (lf 15435874348))))) (node (node (node (node (node (lf 548869) (lf 12885426228) (lf 548869) (lf 548869)) (node (lf 57727649128457) (lf 8043735284817523802176) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698586323) (lf 7453367401470543560740) (lf 14698586323) (lf 14698586323)) (lf 3293467)) (node (node (lf 1155211) (lf 139652607492186) (lf 1155211) (lf 1155211)) (node (lf 1387172460461588500) (lf 1035944469642133588) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 6241869909) (lf 3391829)) (node (node (lf 954846693886673028) (lf 119853881704488) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200686117047) (lf 891813890416492552) (lf 140200686117047) (lf 140200686117047)) (lf 57731273498665) (lf 900803497418096664)) (node (node (lf 14966579351) (lf 981894675969933364) (lf 14966579351) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 747678908983590932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16712130743) (lf 119856968712216))) (node (node (node (lf 1204363) (lf 123157516910646) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 954873078876897352) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827027) (lf 792726999885283370) (lf 1827027) (lf 1827027)) (lf 3440941)) (node (node (lf 647199) (lf 3490021416) (lf 647199) (lf 647199)) (node (lf 105015642841255) (lf 1035951066711900256) (lf 105015642841255) (lf 105015642841255)) (lf 140202833862815) (lf 3375461)) (node (node (lf 6715326495144419672198) (lf 123151745187884) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 175926223028256) (lf 5534689831825006821388) (lf 175926223028256) (lf 175926223028256)) (lf 1957999) (lf 14228185172)) (node (node (lf 1335331) (lf 1008926169741606964) (lf 1335331) (lf 1335331)) (node (lf 13490495625) (lf 720658410730946582) (lf 13490495625) (lf 13490495625)) (lf 1007675) (lf 83569595023384))) (node (node (node (lf 11074117765) (lf 12885770304) (lf 11074117765) (lf 11074117765)) (node (lf 11879702699) (lf 9150620998433449492552) (lf 11879702699) (lf 11879702699)) (node (lf 1745049) (lf 130854232637520) (lf 1745049) (lf 1745049)) (lf 3522871)) (node (node (lf 7600842271574581133446) (lf 119852807651368) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105565532897432) (lf 828743704423596040) (lf 105565532897432) (lf 105565532897432)) (lf 7181475939) (lf 3482023)) (node (node (lf 12416458905) (lf 1144024264971190316) (lf 12416458905) (lf 12416458905)) (node (lf 13624713411) (lf 6051225687487578062860) (lf 13624713411) (lf 13624713411)) (lf 1949872) (lf 100064618266664)) (node (node (lf 55528894341157) (lf 900819986133090358) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132458688525) (lf 738678306798600224) (lf 51132458688525) (lf 51132458688525)) (lf 3187075) (lf 9371954879332323426328))) (node (node (node (lf 79790579942186610048679940) (lf 15435874380) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12953460881) (lf 139646433263692) (lf 12953460881) (lf 12953460881)) (lf 51133398278171) (lf 3211591)) (node (node (lf 1204243) (lf 109956263641128) (lf 1204243) (lf 1204243)) (node (lf 104466155389082) (lf 6493992579054663139336) (lf 104466155389082) (lf 104466155389082)) (lf 108203214782563847118798886) (lf 3441021)) (node (node (lf 4228128799) (lf 126450683117612) (lf 4228128799) (lf 4228128799)) (node (lf 116561655931074) (lf 675621314945531924) (lf 116561655931074) (lf 116561655931074)) (lf 1859763) (lf 1008916276754251848)) (node (node (lf 127005875298467) (lf 7822320309438543102010) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 747687705076613156) (lf 13893198023) (lf 13893198023)) (lf 3293453) (lf 868392)))) (node (node (node (node (lf 286739) (lf 14630469684) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 9371900858127027437632) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 891802893152731172) (lf 1728659) (lf 1728659)) (lf 3211559)) (node (node (lf 42334217707533) (lf 136354475212896) (lf 42334217707533) (lf 42334217707533)) (node (lf 65425170161703) (lf 1008926170010091610) (lf 65425170161703) (lf 65425170161703)) (lf 6241820749) (lf 3539285)) (node (node (lf 30238650343447) (lf 1117015860944044072) (lf 30238650343447) (lf 30238650343447)) (node (lf 140200551866551) (lf 855758702970912776) (lf 140200551866551) (lf 140200551866551)) (lf 66527500738633) (lf 360455)) (node (node (lf 53330676293657) (lf 1144024264971190324) (lf 53330676293657) (lf 53330676293657)) (node (lf 40136939708425) (lf 855765300040679444) (lf 40136939708425) (lf 40136939708425)) (lf 2023655) (lf 136349643374616))) (node (node (node (lf 1597603) (lf 139650191573046) (lf 1597603) (lf 1597603)) (node (lf 1351106279510409228) (lf 981894676641169480) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1826967) (lf 96764003221552) (lf 1826967) (lf 1826967)) (lf 3211569)) (node (node (lf 1187975) (lf 5100634152) (lf 1187975) (lf 1187975)) (node (lf 135802505322663) (lf 139646433312868) (lf 135802505322663) (lf 135802505322663)) (lf 17114587343) (lf 3506533)) (node (node (lf 18143619768329) (lf 139646432870444) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691323553) (lf 6124985642184786214924) (lf 106115691323553) (lf 106115691323553)) (lf 13503516619794991923246) (lf 15033491552)) (node (node (lf 11208532131) (lf 1144034160575987764) (lf 11208532131) (lf 11208532131)) (node (lf 58829040083011) (lf 7305793441184017317910) (lf 58829040083011) (lf 58829040083011)) (lf 69826438225983) (lf 9371783742546483036184))) (node (node (node (lf 1105927) (lf 116561655005256) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 1117009263874179148) (lf 11745452199) (lf 11745452199)) (node (lf 2040009) (lf 999907975236288582) (lf 2040009) (lf 2040009)) (lf 3473723)) (node (node (lf 2214731785) (lf 136347495333928) (lf 2214731785) (lf 2214731785)) (node (lf 136352328261784) (lf 666607518621007880) (lf 136352328261784) (lf 136352328261784)) (lf 126459072495778) (lf 3252619)) (node (node (lf 10404368998033136959498) (lf 139646433067052) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161600707) (lf 7010501415318493364236) (lf 14161600707) (lf 14161600707)) (lf 974899) (lf 9328951336)) (node (node (lf 11074289796) (lf 954863182198439990) (lf 11074289796) (lf 11074289796)) (node (lf 12249052438445024641036) (lf 909828290536620064) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3260675) (lf 360488))) (node (node (node (lf 79791760605869320014209030) (lf 119860995244116) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3959857203) (lf 8265123246295321624660) (lf 3959857203) (lf 3959857203)) (lf 104576584825608357357961290) (lf 3342663)) (node (node (lf 10403094675) (lf 1117002666804314152) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 738665111048454152) (lf 35738356244535) (lf 35738356244535)) (lf 135805726941383) (lf 3359103)) (node (node (lf 6375596059) (lf 900819985864507444) (lf 6375596059) (lf 6375596059)) (node (lf 116561454579844) (lf 828750302298767380) (lf 116561454579844) (lf 116561454579844)) (lf 958565) (lf 981901276328181844)) (node (node (lf 1035927981061849222) (lf 900822187169611834) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 7453250307880231714852) (lf 16040714439) (lf 16040714439)) (lf 3260687) (lf 12214255660)))) (node (node (node (node (lf 1106053) (lf 868404) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 981894675969966152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995510293) (lf 1071946878650482724) (lf 51132995510293) (lf 51132995510293)) (lf 3326247)) (node (node (lf 79174300680324) (lf 16643981412) (lf 79174300680324) (lf 79174300680324)) (node (lf 11437512780695877238806) (lf 1035947768177016922) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 12913153249393756454942) (lf 3490139)) (node (node (lf 10256632915856606773254) (lf 139646433263656) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200551833759) (lf 7453376393276635529224) (lf 140200551833759) (lf 140200551833759)) (lf 13282196222757368004680) (lf 425995)) (node (node (lf 106113677861009) (lf 126450682921012) (lf 106113677861009) (lf 106113677861009)) (node (lf 57729796874309) (lf 882786897804951572) (lf 57729796874309) (lf 57729796874309)) (lf 1693419988264583272) (lf 864774695634141208))) (node (node (node (lf 2483101701) (lf 123157785346106) (lf 2483101701) (lf 2483101701)) (node (lf 4228259887) (lf 9371927884122838220872) (lf 4228259887) (lf 4228259887)) (node (lf 14967005383) (lf 107764488208452) (lf 14967005383) (lf 14967005383)) (lf 3375413)) (node (node (lf 1302667) (lf 126450682658856) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925142) (lf 666609718919331852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 53332689952801) (lf 3359083)) (node (node (lf 10805780631) (lf 900822184887795756) (lf 10805780631) (lf 10805780631)) (node (lf 106115624206496) (lf 7010429357724455305228) (lf 106115624206496) (lf 106115624206496)) (lf 17114718439) (lf 15435874315)) (node (node (lf 15235080355) (lf 126450683117620) (lf 15235080355) (lf 15235080355)) (node (lf 113263322349706) (lf 6493992588950267789338) (lf 113263322349706) (lf 113263322349706)) (lf 140204310388959) (lf 8043681219631762702360))) (node (node (node (lf 581639) (lf 126457259802696) (lf 581639) (lf 581639)) (node (lf 16040452263) (lf 119853881704524) (lf 16040452263) (lf 16040452263)) (lf 16711950549) (lf 3309887)) (node (node (lf 5436088337) (lf 1116992771199516712) (lf 5436088337) (lf 5436088337)) (node (lf 11585104751532957909034) (lf 675614717875765256) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 107598678058756990325784612) (lf 3449251)) (node (node (lf 837756402512576650) (lf 1035947767908483116) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8338874188302428700867) (lf 765688909446594572) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 811091) (lf 100064886702132)) (node (node (lf 56628003282983) (lf 954863183272247350) (lf 56628003282983) (lf 56628003282983)) (node (lf 6376005711) (lf 7305793446681575456800) (lf 6376005711) (lf 6376005711)) (lf 3449251) (lf 12885426216))) (node (node (node (lf 900799099506311300) (lf 14227947604) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12282388643) (lf 9150566961834990714964) (lf 12282388643) (lf 12282388643)) (lf 122610245001371) (lf 3490125)) (node (node (lf 12013756563) (lf 136347495530536) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705591) (lf 7305658325498614562824) (lf 69823216705591) (lf 69823216705591)) (lf 1108016365720846534) (lf 3506559)) (node (node (lf 10805829787) (lf 900822184887795764) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 6125057704176870785044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121147495) (lf 10200907800)) (node (node (lf 22542605918217) (lf 981886980462428218) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750395977) (lf 7453277329477995986980) (lf 53331750395977) (lf 53331750395977)) (lf 3211543) (lf 14630469676)))) (node (node (node (node (lf 1597573) (lf 109963377180726) (lf 1597573) (lf 1597573)) (node (lf 95668988559498) (lf 109958276939848) (lf 95668988559498) (lf 95668988559498)) (node (lf 102762974726246480931749908) (lf 101166210678822) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3162411)) (node (node (lf 647185) (lf 139653412798566) (lf 647185) (lf 647185)) (node (lf 105015777091751) (lf 9372063002007264231514) (lf 105015777091751) (lf 105015777091751)) (lf 140202833862875) (lf 3342687)) (node (node (lf 12282175639) (lf 109955995041836) (lf 12282175639) (lf 12282175639)) (node (lf 9371806279240076607646) (lf 8781541966586139164680) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 13355992209000575549514) (lf 13422878792)) (node (node (lf 1008894837821472912) (lf 116554944118836) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12101532530700077006856) (lf 81370840432660) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 16712122552) (lf 83566373732376))) (node (node (node (lf 10000343173) (lf 12885524544) (lf 10000343173) (lf 10000343173)) (node (lf 7449468971) (lf 1035937872303915080) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568218308758) (lf 108863999836230) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3506485)) (node (node (lf 1695879) (lf 102258474123304) (lf 1695879) (lf 1695879)) (node (lf 106115288719513) (lf 5460866824533992112136) (lf 106115288719513) (lf 106115288719513)) (lf 15101321377) (lf 3539307)) (node (node (lf 101715094446217) (lf 954873077803057196) (lf 101715094446217) (lf 101715094446217)) (node (lf 5033730115) (lf 666609716033650700) (lf 5033730115) (lf 5033730115)) (lf 17114718383) (lf 16644137080)) (node (node (lf 55528894275619) (lf 1144040757645852724) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921925) (lf 7453250302382673575962) (lf 44535388921925) (lf 44535388921925)) (lf 140204243140798) (lf 8043735262827291246616))) (node (node (node (lf 1630343) (lf 14227767372) (lf 1630343) (lf 1630343)) (node (lf 91880723694654925561987088) (lf 1117015860944044108) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 16711950537) (lf 3522881)) (node (node (lf 10805715081) (lf 102261292744744) (lf 10805715081) (lf 10805715081)) (node (lf 105015911211163) (lf 7305631303900850290696) (lf 105015911211163) (lf 105015911211163)) (lf 61029942616135) (lf 3219847)) (node (node (lf 8043618172539877081226) (lf 123152013983788) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55530505183301) (lf 6124994653782087483412) (lf 55530505183301) (lf 55530505183301)) (lf 2023651) (lf 900819990092513334)) (node (node (lf 88859811084653856798556166) (lf 1144014369366769718) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731147) (lf 6272640672762163413028) (lf 7449731147) (lf 7449731147)) (lf 3227913) (lf 14630469672))) (node (node (node (lf 106507) (lf 14630551642) (lf 106507) (lf 106507)) (node (lf 837769598262853778) (lf 9371954912317672259668) (lf 837769598262853778) (lf 837769598262853778)) (lf 122060489179290) (lf 3293521)) (node (node (lf 46732801155093) (lf 1144030862041055272) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115691405495) (lf 7305676339897124077576) (lf 106115691405495) (lf 106115691405495)) (lf 1108016365720617126) (lf 100064618266635)) (node (node (lf 10671579287) (lf 981890277923356724) (lf 10671579287) (lf 10671579287)) (node (lf 127007486189767) (lf 738671708118220820) (lf 127007486189767) (lf 127007486189767)) (lf 7986798647) (lf 105563317338136)) (node (node (lf 57727112241161) (lf 1144016568390025274) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 101166076461092) (lf 1728595) (lf 1728595)) (lf 3326231) (lf 868396))))))
set_option maxRecDepth 524288 in
private def p22908 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3346076805319a1355606d803d1999340602e8d0099ef15cc67b4c8f8116323a646c08b19190266043809898bf017462f41eb80ba07aa1dbc08d076d0eee04683ba83e701740f941ef80ba07ba0f6c05d03d907c602e81f0843b022c10e421f8116087a1c3c05f070d049e02d812680eb016403a407b80b201ea04bc087012d01de02c807698b7022462d4159811205620abc08902ad0576044815c98e70104639469980861a6262ac05d18a9354e02d8179026a049a2efc5df0d9e18c41314d518c7a18a6363862899d70344675413380b605e409981269a9f07d41304d4d82fa12fc0cf4d4b99c2194a68cc40b090132ce67186578d3a195a308c24100aa05b468c861119653526120816d05a632cc17e86118c221b3c3294c85808232126a3c02d06dd35160e28c649a4305246424c6780ba05e415181268bdf05e4063446d8116319a234c46d08d231a2055c5ef015531d60208c748bf312dc24b45ed80a202ac02885ed0d9e17e469081109a870d0c6644d4181061922695cccb0bb917a60558d2b0bd1335e66b80aa9a7f08ec65946738dbe19ca69ec08b048e031a1dcc08d077134e60718d389a77014405585e90dba17740358005044134e6198819c9a6f0ab418f43bd811a0ef2332c6650dba19e41fe4d3580ba09240634d3182da02046984d33851a1852698c0ed051a1922696c3d300a20d0c6964d2f80a234b61c983769a4f349c0554d2b8dba19e41fd4d2980a20e4c1bd4d278bda33b403545f38be602aa692c5af0935348e2d782fc822701440978112876b14741da4d21851207aa68fc4b718e1173602885cc8ba7174c1bd4d1d8bd202aa110c22103bd1b2e37286cb0ab9346e02881f7006e019a68cc2d305f1345e67686309a2b014401c839b00d1344e19182629a2312dc1fe4cbd8b5e14ca30ac05119c61a7430a81dd001e001465e4ce380a2178c2fe8ce299af335c0f14d0f80a204bc08a46558d821952662cce10c05172600a80ab198a1722312c69d0c4919be32c866e9a1b06c40e545eb8bd602aa685c331059d31c605583fd18e217a2669c1af19a508561698214995b01746564d098106085267ec56d19f9341e12e83288c971b9432545e78c4a1a742f34d058daa1972681c8170f1b1e3407f88769a0309240f545998b3233fe2d586d30dca1b8a30dc6c70c3501ce05880bb00e532b61248cac99fb15d42cc4cfb99c2188a36ac6d70da917c62f880aa8d0f1b943434cf98ae609bc1414cf784de0a0267ac4c519e7140c632404581ba0112377c6f10dde327a678c05b030a0a84093461f8dba187a677c6cf0c2133b636785de99d701540fd8cea99b3014c089464980a63362317c6f10c911886310862f04c133ae01a806699cf32c41304c698aba16ac63486c88bb715b42ed8c9e99bb1b7c3104cd799ba1842306c05519cd17563fe8815038e224a2e9c66f015617542f945c78c1a18542e385d30bba19b466b46698bda02aa2e6c0ab0bd217b42e385cd0bba19a466bccd700d533a6367866899cf06b40ef4ce586860df2671c06700060442317c6df0c5d01ce01f807299bf337c0554cdb99b602aa670c6cf0bf1337e2fc8cdd8d9e17b266dc5ef18fe044266cc0ab0bda17342fc81168c67174c3194cd7800e0dda022c087008917d636e85f49983014c6604cd580a600dc067812f012b019c05580950bb9334e12a805d053e07aa302c6c10c0932e665c860c99a305ac0884ccf8dba1832666c05900e5180636f860099971b743324cc9815617b42e6866906e9331e0558601198b1b7c2f54cc3816209a2660c0ed197f02ac2f685cd0bf2044a2fdc5fb0d82184a65ec11100ce32ee2fa8cb98dba17720e8c08b03a131e60468c78996f174c30a4cb58de61ae637286b88443185405585d30be107461288220839b073400e81d082b702240ad4cb3835a0772658c0ab0c5a025636e85e8808b011404a4caf80ba0954656c1af03d501e602c8078995715d42d98c5d0b2d176e37785db0dc31b842d5415f8112057a323c5370b7917662ec8646995306d40db856a994f15dc2848596993f15d464f4c97992e1922652c6d30c731b9431c45d78daa175c32e83249947096c19245b58afa16d2650c18f064d190e3788642897312e434386e50d41327e2d085b48c7718ec19385d70cb9327637786f10c6d326e1418c7b8b5631ec31d459b8ada166a366c6cd0ab91a2636b8688993316042de46918de21a4264bc6f10da1325617282e704f6087a267c4cf0ad5324e36b863a9923099c13280c6899f00ac01684ce991f06ec129821e991b093c10f4c8b8afa0bcc1494c8985ca0ba404581b104a2087a643c43d086e03ea642c05901c201ca641c08d07ce0d341de46518dba1942640c66b18ff1b042fd4c7d8b561aac63dc6d70dcd31e61f483bc98ef0fc40634c7581be01640a180728d33037c02c8145074e01d20d2c6dd0d3106860d280b1034131ce02c80e100ed31c636e867898df16ac19286e30dca196a636c4890b4a0ec42378c6b8b561a44634c6f10dc1319e12982208a4716941d8852298cb15b42cc84d518c71b4c354c6e50d51318611585ab0c521b1c37444718b4a12241d8847098bf13cc62a4c5d8da21bc43774c5b81f2056262cc56d0af2166a62bc56d0b36153c1404c558366093c0f9420983b208222cbc56d0b2d) (ReplayFast.packedGroup 6 0x84439d4db1891615b437185d10d1a36c25f6cbed17520a345ef4b718802106a5b6c08d0112383a5aecb6b15822d7414681fb16e20cac5b64e19898e08441d885249c2f106c70ac283176f19043474b47810e022c0448b47176a08945db4e0f880e12026c8c0190052072a14ac295004e02dc09384530e7d1d5e34186ad09a510d61ed8d908377169c0dd4295885e10d438e810d0eae1c6c14a82ed05ee16fc3a0475784e609bc3ab42958af20a522ecc6411c1d0a5614a859b0bb21b6a6dbcdb70ba1384e6e384189c2315b42cb86d30d521a942a884d49c1f1b6c2cb4e0d849e06cc0f64e0b9a2a382665d811091e3092470248e991fa23c41af88e883770844370862f05ad06e60dc81bb0ad5381e04182330be138160d781ec8b8b01540d485c49c07038c19882689c0313941bd4dff848205d43344dfd83020b7c0ab4dfb8af616ca6fcc17b018d37de071817d018d37d612381b1043934c606f8d309be7010403a46ef8dde1b426f8cc630b2d37be26384d89bdb0f041df8b389bd337a41664deb99fe31626f4c17b1bd1361e6c383749bd3112c0d14de787de16ea06ec0dd167d34ae1ea8393053334ac1bd42918522153c14c4de5865a0a240a382c6842f147410b4de389e607ca351c6a30dc537860458251018d377e07480ed165132fe0298cbe9bbb01340184ddb8356089c6844dd9899616442b54dd787c6137c1bb4dcf818a02d40f6801d00ed2d961f38dce96c72d942168b6299bf059466f81149bab060416f82510631374e176820f05c5374617f827505c5042e26284d481df03bc0ab41058216006c0824dcf869a0e1a6e6c6ab0d75372e14283718ab213621b3c367003e0dc26e4c26d0c820a026e3c68d0dc537162ab84189b87101c2124dc184ae150a6dfc11f1b7b164c21f4dbb8b260ada6dcc6830d7a14926dbc689083536d62ba859a9b671b4c2cd4db18daa106c2a6859a9b5f101c23d4dad881611f26d5c53f018d36a6315822c9b4f16ac2a4859a9b4b06c410f4da3810a020c6cd4da18daa1aea6cfccff0b35367634986d50b35366e26385249b33162c2e14d9780aa19b46748cb70cd2002c0ef4d95810a0f7c3304d9385a60bf26c8c343072a363e1bb8d2b9a5601aa364c0530d92320408b4d8d846e0c8c17c4d8b80720344103839b00d5362601c838f06ee361e6958068826703c40994d85804205626c1c40b08f536060bf80f102ad11d623a8c5a9aff137c2974d7d8b1616f26bdc171051a04426bcc40b093a11ea6bbc17702ad13be0ab815b01f211ea10bc223042d13a627484ef0ad535d6071819c86a30d441a7856a9ae719bc1ba4cb99972077a67dccfb043535c629e85ba9adf06a468d8cb903b935b62ee83d70cc135ae02d8185018d35a62c584a30b7d352611d81ad0106015433485f119de18946a44d67827232122f7c05b0bdd359623181509ac70c7413a82e898ef062463b4d6183be004c1bb4d5f846a13842974c7784b231da6aec26f05ad356e1a480669ab30e9c03c4cc5850218e432d832486930d242ee45e7800e0dd20a7ccd9198a053a049c5e7012535260ee821b05120b4418c4c698c66098a16ac2d518d134c60208ccc9a5f138c692c33d06ed347619682c69a27162c2dd4d1184b233961f780c699af16e412c831c99ab31f426c46218bea33421a5c2d106420c621a4c5f50225085e11981ab0c42085a04bc34b069215aa023c047012d32f60338cbb19a132ae2c584a30b75319e2ee85f519b11bc63098c7f022d1bb60978cd08577338408b42b38566158c15d46eb81da045a2f6c05d0bd91ba61f28cbc8443015411046e780aa335a2e3c0570b8d1b960b28cd48dbf01546a442158106085236ec3d71a211b5e11b8d12876b02141da46cf87ca3492366c2411a611b261ee8ce48bb716842ed411382ca044a363c3d51a5d1b162d08caa8b6b16842da406b80a201aa033c05100cd01b6028806c80d30144034406f80a201ba292c5a30a4914862d185208a3f168c28f446f8b4a11ba26bc56f09ad13662b784d883bb01540ee42178106085a0a7c081029d0546040815086f3015c1bc437780ae0dda049c07f01250dd602b837486fb015c1be437b80ae0dea0f0c05503c1079602a81e483bf01540ef41e380aa078a08bc053022d045602981148223014c08842858ae60a12141c57305050a1e2b98286883b15c420e44218ae2108220fc571083d106e2b8841a850315cc140421b8106086a2d8c5a10b610b5e2d382d685b3169c16c459d8ada167220cc571083116ce2d085b28433020c10c44db8ade136a269c56f09a513562b784d48d8704d463346c18dae1b32322c6d70c891aae36b86aa8d4b1b9436445cb8d9e172a330c6dd1a39171636e85c48cbf198432f46418cc21902315c6610c551876330861c8d471a9435146978d4a1a5a346c6a50d1919de35286768ce31a9433846bd8d8e1af233ac6c70ce91ab636386ac8abb1bc42ae46b78de21ada359c6f10d65196632c86c48d3f196434f46818cb21a0234ec69d0d851ad634e86b488071b04201469b8d821a6a305c6c10c15198e36f86628b571bb42d546e38dd616aa364c6e30b551a0e37485aa8ba31b9c2d5455d8d921572201c683080500562e880148b9f173c00a45cb8b9600522e2c5c50029355e169816d047a0be269fc0551a7d)) (q (ReplayFast.packedGroup 6 0x18e414344fb89fe157c27d4763817602bc5ae475f82ca2c9a384cb8b072a2e32383c70707360e3c6204707986a0e5461d41098042005c084414f80be01645c7814f160e0e7462043f98bea04420a7c14f07322e3c1c4870700be016c1fc81290e1238845af8baf025e2f5a384c3f90252053c5c780bb015e016c3af819f0e111d7e098812f16c51c2602f805b174a04b45b943f9829e2e3c1fc87090ebe0e7402f805d00b6005c0118c2317662e6c0a380e917b6044c63f85e11a36072c607470982821c021fac28d0482337a0a7cb8f00b2017c58d876307ea0fe438481290282051c5658adf00b2017c02d8ad302ca03a402e8af7017e02f405d8cbf048608ec1208235163e2bfc5868b010b720cac259831b08c60b7c0a78ad88ec7016402f808501022c5c56c84770ec51c2602f8b8f00b202ec0578709033e2b7a384c3890e0e017c5c7805900b62b4c1fb8b1d072e2c445af8acb02561c225c7c38b07260e441c48059162a2e0e012801706d52d7e0a0842308c12d760a381a2960702fc01283b69583008400b81008ecb05ac6604763817636123acc6d30e9718e4140470b838a33da14ac2950b39136e0e384da8e0f1c1c70c8e1f089e1114385474380be0164583839116151c2e05d80af0252068c02f80590042005c083874b0e861c2c3b4812b159e0e44565474b804204a400b8107017602bc0d187630eca1d64560874a9593004c0028d8e958303fc560476980be016c02c8ad707222b4a3a1c05f00b60e741c98bb3025e2f6a385c05f00b22b8c1c88ade8e0f1d0c29182c50e16113c383470b8a460b143a18e190e161d7e1fb87088e9b017c3a6839307322e423a6c05f00b22b2c1c58ac88e871d1c22787428e8f161c160859e8e8704a470c80590042005c3af85230e8e0e4c1c887690e8611140838b8f0e991da602d8747072601641c88ad707162c5402e8afb004a005c01181cf06da2bc421181f5159e2c0c095833115c51d1e02f805d00b21d1c57b8b1d0ed207e45f28aec8ed3016402f81290042005c3a18445020e1d3407f8aca8e8f04a402f805d00b60e740328c230e8e2eca3afc75f16ba04a402e805b0042005c22287650eb2041c07f876916bd2d76094805d00b6016401080170b0a11142cf87650e961d6408380ff0ed22e1c5628207025e2e0c1988b5c8ed31d643a58059002e008c3b481cf038a2b0c0ff8b809c4f346c2ee81db0cc133161368cc49b130cf46c44e25811e0a02568c12b15a12d86712812f02622d82712cb6f025a2e8a378c6f103c9388e0108017020d388605d80af033d387e22987008df30bcc2da83250cbe1be23b3c1f516051d8e3b38707031e1d8a70cc453089e38643a58e1f088a1d0c381805f0042005c3a6810701fe2e645cfc395173d387e3a5805f00b2009400b8b1916420e34589844506d92e3e07f8ace8e8f0b043a387030042005c097812d051a11140838b75065a2e3a70cc0170046073c57c4b6b80be01741ca81ff18412b9e0fe8ae696972d2c3804ac180ba01645ba8b6b03fe2b02707cbb719f137ae13a82bc97cb005c01181ca95f3017402c8deb15f22f940ff8aee95f3017402c81f9040a2be26f5c05d00b22c8461281f71825372e2c0859e9b2308846c6c01306f935662f0866b07260dd400380689a8f059c6c64d37846a08822e3c5c703bd348e0d48cb98486077a646c0431ab12fd61f7838697df06cc6464bed84aa34da5f4c0b5016616e42a14bdf8b1a16f25e1cca903d52f062358150977f05d41228d228dd705ac3754bbd80a605cc2f84bbb881a0d542b54bb9847607921b7c04b08460dba5dac171022d053e0b580ed0256053a06dc0db00ed2ea61f58355076d2e8634186bd0a3d2d3e409878901fe21ca5a5c71501fe1c9a5a4c6d30d52134a5a3c4c70992298a3b0c5370b1216ea3adc5770b2d1d3e2c9856a8d1f00fc03c441d86c21a3c20e85570ab6136404782828d1f1a2c34786ad0c82372a3a2c3610e83131c269473b8a9a153c70b47318b1a0c1c2df472d881611ec5b2843e8e570d7c28784d28e4705ec6f0471d890a124c237471b8036351a03ec57300f91c662c1859e8e27324c14046fd997201aa00cc0190e39191e2c48646875b0bb42de4019875a006439f45c98386136a00cc0190a4716142cf43c18d4612ea1d6c71b0e260eb45b6872d0e461cd42b685a709121b8435b8e190e750eb638983ad0e621cac39182730ada169c24786e10d6e1cec10881bb05da0bdc3a08e1b0e5a100463685230922149c2e043af8d1a10621d6c71b075a2db439684850ada169c6f543ad8e3615e42b685a70e56122c6cf42958da618e467c401980321c4a0eac6410db6166a048c4d5011f1ab431e408784da0a0a00cc71d052a006419683310e3101f663d8cf680330a5400c802903961d3c1e08e0f017200a40f5808d010e01f4045873b0e8a2fa45f78b4b17be2f0c5d482350e361bf43868723075a0ebc047809102ca03b40ea85c88e9f383c05c802903d6022c195874517da1c6a1e0ce0f017200a40f5808d010e022c0448b4917422ee45df8d91176a08a45dd832b177a2f0414683c10ec11c6600c8029039602e40f5808701161c6c386871903822d1c5f682d3169e08945fa47458e8a07040e3874e8e8b1d140e1875a9c3b131c26a4e1b811a022424f847e9c1f) (q (ReplayFast.packedGroup 6 0x358a584cb090b7d35b670c82e89abb168c2638d5b98fa13523acc26d0eb12c662d184c71741244e28a850912250406046803102022c626acc58b0ad535362b6856f1371351607e8282817f009405f4cf98afa0bcc2d940bf817e0ef264bc2f119fa325c6ae4ca599f2329467e4d2b8aea367438e4ceb82fe03c40ac4cdf8b361b4c31c86871749335e3ac859c99832acc54d85a118a12c062ba8b010d7532e6369859c96c71a942e886d319262d8c2cb4c7198b22012633c3eb17760ef2629cdc7083d3146635871c989f07ac27d4c4d81fe1e422c2c353005a161421f8bbb04ea049a625c4c917c913fe27f86d28e3b100438e4c498b1635c2622c40f0ad531062c08d70987f13ec27b82ad0aca10fa616c40f024636f2615c0ff0efd308e20780fa984314446a246ef8dde166a5f6c05319bd2f962d18db897bb168435286d319f92f6e6d0875a8e3f0e9c0a54017802e1c7a5eccbb7050d2f062b78b9e9773063c3bc4bb38366093c10e4bb18b0216fa5cfc5a3173d2e9620d855b05052e7e2638db8973716845ccc5751b3d2e4667f859c971f094c2a349758aea15e44ba497b8b4e168c4bd4b8b87d60eda065c50301952e0e0698d5896e703641314b6b80aa37fa5afc0d31a551b260b986c896ab08f46c94b5187c635fa5a4c16f17812b4e1f18e00842b08f410a46dd81ae1b7236bc0d50dad1b3e0ba86ce8e7306d45694733830a2fb238bc2571bc51c4617985b481b7062466b403d807a036a35fc18308e901fe38b807f01061ce438886bf0e652c6e1dc83b7080e2c661a38424962f007400f821f018a0eda58ac4e50b8d2c4e05980b51623087c01783b6961b15cc2d386829613158c171422d838e08b2580c6d50b2d2be60d781ea8d7f368c0e38da90d7d2b8613a82b495bf0c1c5ef4add8a0e070c0854ad9849207c256ac6a90c312b4e14e81ee95931984006837483c32b240f04acd8ace13f2565c0d10b8d218665d80688ed30cb46f445c79592171a3b1c3f1031216e4259474d835a2ee2384c4870e111d0e1b18dee8e13123c430470786c60d844734701835209040ee46ff880e11f237dc18301dd1a8e26680308c1300ec1cb84d106c917160788cf0897b12f42e287ed038a1fea2e2c1c10386204a25ec7cf0fc6071c3e84373803e04021a4c58f09ed067e0c2831c829f09240f64103846e036463840cb8aee13145a485968047139465c4017802e008c02d80590ed22b52011c0cb0045005e011801701970e3c1c98395029e313200bc103002e053c1a4812b019602ec057819f0e990da6243840108310d2600b8700833b16c462e859a832306a45d2414f87122e0a065c441169500d635184bc802f00d41c48025002e111c1b4404f8512375201ac0350e11011e299832b0dfd00d60118103009e051c094814f0196011c0678393006a03a457c8d5a808f02bc02340cb97ca0e541c9803501d201740c88c250196304a0c8c0cf072601745aa8b5f16a1053e1c9839517b9032e0d481f700fe032c68d85dd0bea333c2e28cd906e602940ef404f80b2013c3a18b08821311640ce404f80460e541c98c448047042402f802318820e7461f40238206042401181470322017c02e814f025a03a437d8349065a1d8c25f804f073a30846158c4f19d605cc633404f825a017c02e804f184631446168c53046a034c67581731ad90d260a7805f00ba0d246118c51185a312c11a80d303f633021a4c05f00ba0e745b58c211856312411a80d11981053e02f805b029d064619880bb015e051c0ce40238212008c02f8bdb073a2f620a7cbb1073a2eca011c109020604c40118191029d008e02d805f176201746108131019e005c01183491a36072c606434981d20d220c8c44d0e01053e0a7872e8213017c02c8103160e042456f8707163212d402c805f00b62b4c0b280e902563364670860901ae0642383c05900be016c5698103160e042456f816501d204ac66c8ce10c122c6406b8191029f12dc0a7410980be016402d8ad301d2042237fc5ad063904260a3805d00be016457b805b15a602ec05780211a9a067458d8331065a05cc5808b0d163208d406c828d07ae1b343248ad90dfe2dcc0ab41038212040c02f80590e0e2e3c58347078206042458b87068e9b017c02c8add15c20e2c56f470980be01643848b1116320e5c58e47098e122c541c58b208e130e44589470780b21d3456641098e120e6c084810300be1c1c02f8b1717352b062c7843e8e13017c0818109186a2c5c5c841418db21672084c10300be1c1c081838f072a04240a08b968213040c1c7839515822e5a081c1090042005c0818acb0e122e7c02c8acc95971c2402c839307222b3a384c05f15962e6408444238c820a1a084c05f00b204242118709158d042602c8b8b02122c241ca8c4482132e2c02c839302122b1a5c5c05f02122e2a70cc563087d37ae2cb8ca50505363e06881fb046a36163308cbf0bba000c0334d6f835a0882306c23b0c1934ce0fb8d6e998305c46994bd78dde33f25d7ccef03bd2e960fa8d3696e3121c5b841d583aa33e25ccc4230282388a081c4230282040a5c7cb0b071a2c125b9c5931bd52d8e2a78282959701645658b99073a2e6a5afc3491a352d763358ce918fe19a40048cd896270e3458947678ece2bea58bc14115812bfe1208d3289ff) (ReplayFast.packedGroup 6 0x297404989db0cee320c1d583b9077603141f5802f06a60d5452c857512c62934260818d0b361b4c36d86b90cbe366c193820f05da36744c94a4d94e629342448db894b329e4528848914b1297633b887294b7168c6cf4a0d85e63312504cdf10e81281e53c896314e5276e049867712da320c1d583b9077603141f5802f06aa276c5038a0f1412124c3a28a0d1492164427b4a498b1e26424edc9db149229dc5468a7d09261d141a48a889493168c5248a4b14b315cc2d186e10ba21adc36a8ca3038e38dc4aa4a4b891212145254a498ae629245378a790aea12346cf49db8b4629c45428a8314f615d42428da892db19dc40649639c56140c5ed495b86be38623a2ce2b196a16c238ec0930d810ebe1b08745075e1aba360c3010b822c241f5853f13b60ef233bc6770d2f024c62483b88d2731f43a046778126320c1dc83bb018a00bc10f867709820d4c01680c30d2637440cc8159024e35b2349c02d019919de049867707760ee464180c30b0919de0498a53075619dc53585a1150210045458a5d14b62a8233bc3ab012625b434985a314a615c434b8a6d12b61b044b1871d0cee297a4adca59162e256a536ca531c3d264e1718563132307ac28046978d2e294c6dc46938b46294c5368693133219dc4964693898e168c5298a9313221a4c33b89929527249c349892494db29b44dc458588a6161220dc0ff08352a062d08a810ae22e6454d4a6b95022a745578a6b0b4a100452d4a8b8ae234ac6604a81890e122c5484a5b86c6384a431c487091e296a37bc8990afe200a2d8c5290af616c2365c4011c251b062d18c6a8d2f2a4c24388628d2b09b43658db28d27100426385750b4615c438e84930d261a5434b86c10d7a1bdc1358d9b1ba6327a536c9a91a5626c24b6c3ab15162a04558896d162e29b2545ce57125d294e243848f0916294a4c8c99106c6386428888c6950f03fc39d4a818b461c2470049db805e087a4d1c02b043d258e4ad871d12c5218e2d1857115463144549457f838e3572296c5630ace13da066c1591ac60b9a049c0930a5a1d846ec80cd0afe1fd4406887310ea208c43c81c7098e38fa2bfc95313462a0454389db1516071c2bf8cf48a5b024c43b852d012621ec5cf8879075621cc3fa81c7098e217c589848d10e2117c427835f09b21a9c35886b70c8238ac28f8e3110ea149c4314b1390e615cc1d58b19162614a443a4b9f90e6131c3fa81c70aea337c6324b1390e61fd40e385a30ae60eac2e88b191926149c71888639ca6208a371c6290d7a08bc725851e8ceb1aec355810a8a5b2034049c0930ec20334296889510d222846f4889a8a5b024c066852d0cea0eac3718897162e21aa371cdd90ec20eac37184c7038e2c5c4338e3f10411b8e6ec87611c7519d640087fb0ec21fcc1b180cb0ff914b60668761075614b42d18e548a5b38e44964417960602342e08b0907d614fc58980c6819b16045d88c410b760edc5d4835308fa0b742b540938126228c44a88170ffe21a42d081c7091e1b8a049c3ab0b46024c066848f0cee2264066848f1cb6168c2b883ab0d06174435e8c931c56224c71788970b06167c20b8829079f09b41e6c4bd05010dc635a866c819b024c72d8865038e168c2b880cd06e221ac143841d0c8221342d5845f10c50dc61d5837110ca071c4368e2f10ca131c1d58e291c8e1aec410851f0a4e394a1b8c86510ce38d435d86ab15ba1f6a066c0ff0f060334229886a819b21940e3886d0b4615d41b840939cb61fec3f9880305a20eac1b1848f0b4615c458c8683173e14b435686750e860f3c1e681c91bb603340494e5f838a22ea72ec01d1a01396e3f685a3075639564098e5510152c5e24785a30ced11e62c8808d1c46374423c8b17037236740184e59899a340272bc5a3133626ec72ac48f0ced394e6bf84fb1ca62fbc6e84e538b2235fc27b84fb06aa07a41db8e51816a09a42a34da19b42147a727c4c50aee33ca651c5730b56197c32082810ab209ac5f2851f041e149c171854705da328a726c1c51161392e2938dc49c93197c6834e138ae2384a723c4c70b4615c4136857d1c6218f431b86ad0aba10546f74abb81fe1e0220bc813058612f40e68b4f15750dc6700859b0da61aa431c82870502105c1b847598eb23162638c5d10daa31c2722c48b10212aee14386410b562aec55c82c30209390e28988cc9c8316042dd4ba18a4e2e8271fc57f19e538f62bf856f0a06166271dc5a310ca224c414848f0afe36a271cc929124237a44954e378aea165c28888b09b8b096c2a346e386c615c437185d10d1a1aac6e284d89c6b21b471588669c67071c718c26d050138be2d18e008cef0d8c2b886e30ba22e7c33b86ab079e089c3a14423884616aa716c6830d7a38aa5d2c6e30d1a16ac3208ba49c571324294851e9c531b54649848f0fe6071c62b4dc99b9216aa711c27505fe0b92710c86310be12344384863891e122c4314cdf8a221f723adc5030eb51cee39d8cde9c3f15d42d185711b3d38662698c6319f938062b885ab0dc61a946cf86410d1a1b4c2a685750b3a315c20c84d1113137fe15684fa8827104c0aa847c9bd30d8c0654de38c7e190434685ab0aa6107a6ecc30f1b8f16342df4db98b4215d46d4c5731b3d367613a8dd89b2714443e84d7f869a0f9c1db4d6382b2)))) (q (q (ReplayFast.packedGroup 6 0x27667128e1c93af2b5410649c180be33924dfc0df00f526f62b78d5c8b67166c62e85b2936b149c2488e40936710346ac49ad8ada2e6a4cdc18f1c9216aa4c9c3e907712646206856a89730d741fb84b906d1258e2d285a314ad256e07f8e1516e11b2e18086ca929716842d18ab292670fa41db489f81fe2dc2447c3810691219e24885be9093294c4c9482f8b1616c2416c54d1c251fce50a848d144915fe2d1857e8dc71b8c32082810aaa153c6cf47eb891610823a5c27b05c51d161dc872b87d20fac720470f8ada2e42172c2e505ce022c13d427d8112022c173427b84f609f401846cb85ce0b9404585630d951bde2b98c9a8dc71b6c6d346cb8602325417386c184a616f233ac2e3191e15aa2d8c3010b7d11c6370869108e10ffe1ff855b0b6117560e082808b633514212457f8b42169454e450184ea0c3c17244ff838238c2249c5a50d9511e6246886888bb33f41aacc650da615643a542718a9e3892066c4ff0b39024e0e287e6804b024c22080cd004a205c012827111421d8444a87ff1136071c7274271804a228444688a310d216842ba848d1b5106665e4810197aa16bc5e840cd888a024a05fc48d090a2952012c093088a009201ac1c7038a22d2012c093004a02fc01a8459077600bc016801f06a6040201ac0250772312401283bb06aa0d4c01783b907d603140cc8c83075600d44d689b51382124c3a280cd137900d60128199077600b41dc80c302b20f3401780c5043e0d541f58c83011a0eac01a8dd1192a1404176845d0ae6168c35282710de6229444e84930b61117654c857f153d104e0e381c511710f3644784851109066601283b9189200941dd8353003e00b4017845d017e024c2098199077203141dd802f07d6087c6e88355005a030c641808d075611e40ac8c950a020bb42ea83cd0afe26cc4d584930bb50f3649789bf0a060f322eac9bb0afe26da2e5cbef05c514062cc85630a0226445f7825505cd166617482e50a13094410f447990221214407445d804a02fc049845d077600bc016801f06a606643608478833313040cc810088f30ee41f583bb005e031410f834706aa0d4c01680c319060eac0ac8e2305d209ac2b1899108f2168c21280fd0ada326a23cc96d0cea1c7222ec0250772312420944178ada367a209c02500690d6e0e388b282a715b42cc40cd9b3a292201ac3bb005e0ee4062821f005a030c0664025806a206401a8093080e00942d183ab0ae6200444b81c7098e11044e785d11782054c107826d1ba220b20a9cc930d560a144eb84d8806b024c203847d02a6009420b856d006a0d6c409881b1b262f721e6c56d1aba070c468435b804a00d4049835b0aea15b452d435b880e11f40a98417113215b437b81c98a221faa01ac093080e11f40a98417006a204c33b84c708aa0724404881b0a1e256a0e4c093080e11f40a980350cee115440984c7082e266c49089830aea143c2cb86d30d5213540e188c2806b024c203847d02a6105c581807f08260b441d5845d08aa00d423c835b0aea0f340e48db2879b20a4136859b0da618e41e6435b9132200c42e882f098e071c287857918c900d61d580350b961424263835b038e17543f88e2b1b9a1caa1adc4c70aea0eac1ad870f10ad142642a88930a122c0471545cb9132227c40184c70aee172a22ec093080e11f40a9841712da1c742ba8933091a1fe40e3845c8ceb1b8c24687f90cea222a371c8670fe619d60e3835a806b2d1c01a86750dc6298c4a581c7143a1c3e2878c648dc70eac71586bb0daa11544b18ca7143519d601a8b4714ce253c53485cb838e33ca20bc301082d11765258db286b7140c33a8e2a84e3168c5548e2d155500d62ba857714d10096049840708fa054c2098271006a00944e7403586b6131c0498407082611f40a98271103215cc2d183ab004a21ac44788491002071c2e886830d561b8c6f7835f0792216c22e8035031e1e3a1adc89704e327644ed8093080e11f42098153140d072626384070d5218e435c8a4b1b36147c0df81c7039208fc38787f11a12143c311874106b20d6c21285cb01fa09c41414a4b880e292a526c1c11215281e203802512da131c2218a4d091a1fe45038852949b1fcc4268a07838e281a525c6a90c7237bc4eb8286940f143c632854f19ad276e049840708fa054c20980250ced27664ec856d0b46174464986d513b61d6c6dc8c57038e17543b0880293b736e46d48c57113215dc3b085d493b3204c1d589db102a15b458c852713b1276e2d1856d0dc21adc7158e3d1036376440249d9812615b420385a302120edc6ce8c7082130314728402582120edc0178025003e11640804109816a042426049d786b203f421249cf90d61234447496d911212344324933898e30843ed471d9122123443646779022123440540938cee024c43b45858ae637222bfc5291c5632d46fd409381260ee42bf80c30776320c2c2469794f21224528457f8d2e1c7433b809319060eac1dc83bb018a0fac017802d06aa087c6e8880d0afe29dc5468a83149e12242b98b190a52313c544457f87d60eac0628dd1101a030c2d1815905d2158c4c8857f0af225b46d4848910bd15fe2b989d7139e275449989d90912140c2bf496d940e29c234bc69712d9264e525886e8baf175c2cb496d8cee210433b887912da) (q (ReplayFast.packedGroup 6 0x2aa26b3c3d5167d128e6b38b2b1aa604d40788b2902de05b45a08b37065a1da453d84a30341359e0b18b29027a2b526b1cb4303f22cb46b38b349abb01ec6acc1391669282e272833d07c60df24fbc5a313ed27d650582f113e9353621884290ad510ee21b843b1951351622882ce9a572f843e147778eee1fd407f87ec93ef16942d389f6972b37b45ca4b9d9a562e741e28b3e9a570f241df8b3c989b007c1c343f3804a0fca1fdc3bf07f5307e2d78a2097c7090c0ff8d3a9617114403b4af5997e2d74008837495d321d45ff8c1f03ee2c2a43ac87503fe07e4574487597c6081457a478b8f1621d407f881497c3313440d4af38eea1f840c787d695cb03dc0ab47678ece2bcc5f08ae495e71d9c101820503f22bca524c58714911dc6070814900f51db602180768ed7038403d4735803a00bc1b647218ada31ba386c7210e6a144438644858ee21db4242876a8ee3122424687709a4f09bc4ad4d17844e08945bd4b19860e35a239fc56f16311c8639f870d089e1cd4289872097c307fc103820517c12c7e2718b1e817302e405b801906312b362b18acc95cf2cb42688b3895cb2b9c5724d1399d20dda67fc40b090509fe017802d04fd33e641b848b106530762888c1c99eb122c4394cf3891a20da526c4ab1a2517662bc85d91c61257e46489b10386249a01ac035149a257a672c5590501337e67f875a99b706c45594cd7895e35c2662c87901fe206264dc0d919351afe2c882bc85c30b8435f86749987070c70e4cc184aa2f0a239c35308e60ef237dc6fb08f50eb629383ac9973071c1384cb5996a10b427d4cb584aa0a7c5e14c1d838a09c25cdcb9b00610c2e1f8830a97cf162c25885be8ecf2f9c3b38af097cf2f9c0fd81f717f52f9e5f38201183930a6068820718e130662158bc284bf3274100825e88bb15d422e491d927224740e288aa85af0bdc13982d697e709040f14b1587c62c524dcc253043924d649a8bff185207d460f4935926a080c0fc8c18926b2fcc0fe8be29173245446781c711711dce0e081c313711d763ae8973038224d23aec1c50386246a3aac7730eaa071c3ae4c9d806e3272658c20700dd329e01b8068994707c40f682a5195106e60dc821c84bf345c12f4c9d8402019a64ac01b19290b6613982d8993708e46588b72992b00b41b54c7d82562cd2638c23304c5073e02081ce820f06cc12781ea807f00fc0834c6b9b2e0ddc631c00d00260882562c205158922464258891031e1e4214bc05300aa0a5a23ec49f08f90d5612b81f084e30d542a5827086ab0d542cb46958ae61a5262ecc5d115d0fee1e983fa98bb31744a6851112913176457844f127a144c4a44c578ade38442a585491ab52ace0268ab2959708d45654c5180a2349a304c3bf0c11313e1ed834306e931260b9811690cf0bb44334c4781a201aa622c1c514b1310e2f080689883090417c4c39891a1a92619c40b095610fa571c12d02562b8a1ffc6390b4e09bc1ff855c9863164427e8567057930861298c018372087a5fec4f315152dce11c8b7296ab05b45aa49f98b4227e2501c5a114052fae2b98d4c97bb015471344698b4a11a2374c2450dd10fd602a83f497b7014c66d4b5d80a62d725c1c12f17060e4c63f81130022000c6c34bd581021d925e4c56f0d492f0624485d08d8316f412986c105ce03dc0ac4bb18a7a36aa185c24d1bed0c261858309018d2e9624f84c0973f010c03c4b9b84ee2a325ccc5691b752e462b0856301f5124e243849296c3159c2af82b6968f13c42b547f38fe6122c2478a1889fb164427e49918b2626421e3c3c70a492c5e46383b111852b6e108822a95a312746d64ac796c22b6c5688ac69407169c2d18a0293f316942d389f8962730c461c85af18792986549854694a3294453f848f14c12ace0468ab2960f02b405c82688e9f102c3a74ae1818a2b82581c21105ad2c060608cc295c302d41344ad582fe03c40934ab3868e00c2558c56d17b92abe66c8aab8012198231dc63b05012aa612c854295470bc41934aa197ea151a54fc1c119ed2a6e05980b1063529f653e8c4295330e441ce8b06951b164c622427784ee2a32549c0b3016a150a546c27900612a2e12b81ec8b6715d42d9419d8aea0672544c0551b1d2a062a6841894fb311c2d78c3294a3122c2468a50940f36fc230404b8096041a092c1251b791bd632286f4881b05ec18d4357881a0d5a431ca0719f11a5e4318696882310441db445d838e117253dc0b301620c7253cc2cf057129de5f58c010a3a2ff228fc4c70a3d29c6187864694df0c3c6b44a6d8b2213e2535c4a30ec129a6163859e94cf071c7264a63838e261a2e4c35f0a26172252ec36314b9297e188853f0b7929761b08a168d830c4436082e288e3168c244847084e309c426a46a389961a8a52dc5111221294e2b78a528ddf15d43774141828213523acc1c70eb129667128dee89b31aac6498287050203f42ac84d90849295e09482cc8dc7122c2b786e30d4a124c2688cb894ab03641fd4a53838e1b8a0a0c6ad02811a562bc86949497165c6318e1c8b9709d42e58ae08d5f071c525435b838a0d6a338c6710d5d292e72f892e94930b0c2cf4a2581fe2e9250ec48b01fe108a26cc35909b11c463888a07993a38c2290c4c70a411a4e2d186928f2b070c3ca49db838e) (ReplayFast.packedGroup 6 0x17e4593471f87aa2afc26e8d288cc7041c59845f981a609241c8812907aa0a2414f81ed166e13740b88d89167217e45968ca70bba332c2fa86c7002204422fcc04d039517be0b88e1e86cb2c9c06f8b2b1c7a0384124828903da13741b28ccd00ee04a41c48d210e3e0e9459c8b3f16760cf41ea83770a3319ac63f811487770524666436581be2cac71e8b43003e00cc020804315ce2cd40a48b3916862cfc1cb80df1656038403d83a516760f5419e8dd70cce19ac331869b06ca2e7449983bb1682118c2fc44d19a1608145968b35054632b21c6c0e30bdd050e06f8103166603840a180430eda1c7c666414396720cf41c640df89a22cd406f8b3b168631d45968519167d037e06f8b3502860e9403d4699965e1a645998b4303fa13465a180df028a01ec6988b3f074a2cb42688b3a8d332d0c06f814500f62cfc1d28699167513462688dee9ca70d441c34e5187120e6c1c383451671344638684e309c22cec6888b449c9f0b4c0a840d9968a0f6406c84dd046210cc593805302e23934597824f1662381c34e85330b5e38fa726c17100a60a3437886690c9233bc00781e48de3002400586f08ba713741c483811676015c2e94e49846209241258b2f166e06b414681e50bf61baa723cc9f168938fe2168b409c7b05940b38db3964e0ab459b4b5f810613cc59d80571686032405a80b1016602b45af8abf01be389459f8b2b16660f5411982230406339c0b48db316812d7e2798b3b1686032401b8395040a01ac2ee85e316be18cc59982618466088c1304b5f967e2d7c1ea83d9167613cc5a24b5f967e00dc26e8e3d16be2cea71ec0e316560324028808309e62d1411f86e50cc22c9c0b48a549c772cfc1ea83d714aa2cea0fbc0e1157e038c5958b3f019202cc0fb8b2f1c7a38ec0f64d0f9976343a71ec0c901c22afc59f80e3165607dc59780b31c7e2cec71e81ec9c7f038c59580e1157e2cfc0648b829c7b03240708abf167e038c59581f70c122cba71dc3d507ae2cec21d8b4083ef020c0978165047607dc69986e515fe0a241eb83d9166a2cdc5a08b451c730cac06d4e37825204bc642c127164d0d2e119822304be0d2c684413382e605bc0b48b2716522cac0998c85157d2a3612a802b01ee38dc2b58a8d0b1e07ca71bc02b04aa13ac1d181f29c6b332c1d18c5f18aa2cec26e8e2f86f638b61ca8b429c57096c0c683a501c9347e1eb8d1e9c532cd46698b2c9c4f13845a14aaf8cf619e46708aae9c4b016407080c69c3f020c11e86689bbb2cd41518b2e812f025c6ee4e19966a0a8c5934dd786ee375c26e84e3168a2cbc545801d1999385606c838b1c2936ce0b28db29c2b19ec1fd4e118ee22cd2700c38b1672010c1c48de99b3e01e26e4c4e3168532166f88b3301b2080401b806b0bba332c6428b2f1b3a37a2642cdf116660364100803700d6178c31985dd1996321426e8dc91bd32d141f58c4f16793726599820101b208e4706826104462cc2642cd2d167a0fac6e48b448d6b037c06e8abf1be2080401b8d0a8c1306dc0da8d4c8a2f0cc459a44d1867a37c41ea837509a200ec19e86670cc6182428b8b3c8a3308141018abf0d322cca28bc66f0bca19b435a8df11a162afc28b869907d62ccc64285189a17034c0354c8589be2d142718b2f04ae017433785e519d21c341ea805701b2362c6f48abf01be031c0b0817b0cd208dc59b437186e20dda34cc5450a2f1a6459c833d028a37c45a2810309be375c599866d190a1ad457385170b2a342c59a4dfb81b20ff26f8c39307162afc6f7c69916712c4612983eb162137a60418b3109c62fbc5974d4f8446353a6edc2a3166937261c983e306f50e3626f8b3915ce0e346eb837186e214626dfce5d00ed0e8e14f8b34867f0d0c19f8b3b16720e8c3b64d6f810635ba6decb311b7337545944db3885e2c9a6d5c1fd1685369e0818b429b1f363c33d4d9f82922cd26cec0d9048607ec1c98b149b2705f45a04d5f81aa05a45f146fd8e1a2d0a35bc6b71662183430b86590a5e147459e847719051ade1f6818900b2378406f8b2b02ca1ada04dc09b09c207f430686170cb2357c28e86fd1679357e6af8c9f87b22cfa5f1c4e103fa14245b9c08301022cc459482df03a1142611a8221034e06b42848b3096a313843798be28dfb07f459f81031676320c5a886fd166d2d460ba816d168211dc59446fd967e040c59d82350dfa2ca40b5816f156f2c9c52ac43d16811bf627080a708ee2d040b98b2701e237f4598860d0c2e1a0432c83fd092a14ca379c00100161bf2370c08507a634ea35bc43d164d0bd62518b3482070f5402b83911b260bd45b9820703fa080c55f8b35165e2cb463a8cd316562cdc0b386b71bae0cec006834302062cf425b893316811ade6c982f516e6080c5968207157e2cd463a8b2b03fa2cbc6698b3702ce036411c83d500ae33a433480830a372fbc59842f585ea081c0fe8203157e2cd45978b2d18ea334c5958323166d0bd626f8391047203641ea8057156a2adc6ce83770cda33a435a869d0cf6146428d8b510a6629541fe848d17921b8437986b71b4619a417a8495193d367611c80d909be0e441ea8057001a0dec3368ce90d6a1a7433d86690a3614cc52a83fd05ea125424685da9b27137c1c883d50c62363e674837a9b0f04f459a4d6d8b72))) (q (ReplayFast.packedGroup 6 0x35406880bb9656037c55f40b782c206140c08473164d02760bd818503022cac12f8b2680db01b404e8abf1bb6046a04ec06d018202740f18b45166a0a8c0f884f11831027605b806d02f22cac0678051030e2d040c28b37013a05840338ced0176041c5988e1f07ae2cfa05dcddb00d902de03680c1017602dc01b8039165a2ce40d781ed03d616441558121012d01b6076806d168a02740588b43036a2cec26f8371022906d608d806d018218240f683650b2213b45998b35168a08e406f8b2b051202740b0829f053a2cdc2b583230dae18b432882fb0b5e10dc5a041159686046c14480df165601b45a28b27022a0d9459980d50876050e1d18b36822b01b45a2809d016200740d78ccd0292050c59f40ed80da2d145938abf03c603b40da406d964e027405880c1022a07b40f5806d17fa13741448b3b06e22afc0978b2b166a05dc0be817b1652377c5a08b37036e31221b8cb430252333403d804100860e2459c8ae7067a2cfc1ea8370822b02c400e8115157e0eec59583791b250eee0768b2686f306bc596803703662cc4041809d02c22cac0bd8b37047a2d0c59f839d01a60f5c62841b78bee17fc66e866f036e069c0d781b3165a2cc410a82231c062cca0dbc1ed17fa137459d8b4307c20e541bd41b5965605ec59b817d168205dc594809d018206d40f681eb00da13741448b4519a217f434e86e8836b2cac0bd8b3702ee2ca404e81b5036606dc59840ed957e0274067812f07762d1403681af165a00dc03385dd0bea03b40b0837888e7377c66c43bb957e04bc0678161193e11cc1dd8001000600dc5ed8b2d047208fc0768b33092a2cc21ddc12f013a11cc06781610776019c0048e088777078c028809d02c2033c2398cbd012a2ca41228181166d06de17582d30fa9046e06081eb016200745858ccc813b02c4060811b164e06dc04e83bb03d6007428ccd5919990eee08d8e18836f046c59380b1018204a40db8abf199a00746ed81ea836f046c59380c1166a1bb41518af8823703040db828902362afc04e81e3025e01945a28b2b0dda05dc0be81af1c0a377c5a08bfd09ba2cec62483e10bd906de05880c103d600740d781b7025233343768abe836f03040f581b5036e353406081eb003a02c404e80770712037c59581071662020c0f884dd02c22cec59f80d707aa0dec57a866b047a31fc59b837999b206046ef411b823602c40f3810d16860d945998203166a2cb402083ba823702c406081ed003a04566cf8ccc813b2d0c55f80c1040a081c5968b3516662be4151829f164e02747018b2a80db03040f68b4317fa2cec0f5828909ba0584058806d022a2afc1ca811b16820f846ed8b270a320dea08dc187031205f4593809d165504565a18ccd191a0104573879a80db03040f5811b164e2d0c14481ed09ba058408a85ff18fe19bc2f08d9f157e0e54036800706f11bb65968205168517b62ff866f06f5078e5a18b35193e149c06081e3165e17b459382a303d607c40db84330691078e27081ff048605840f18b2702f22cac0678b51072a17e62198b3a83c7090c0978b2b02fa05ec5a08b37051a078c30b86590dd117b60978b2b00a617b40698b3e8bdb05ec59b824502fa2d042d783e502ee2ca40408161018202ac2f986550cb214cc26e81f11c1a0a245aa8b3088e70a2406081eb036e07c42938609069110ee0b0824507c62d745f6808303170034598837d09ba3832076cb43013b2afc06780c1013a2d140768473040a2cb457c88f108760a2426e8b3b072a062c5a0818316521bb42ff8c7f0cde178403480070d8e2cfa239c0ed013a2d1455f80cf166e058406180c100a217b41448cad165a00dc1aa81eb020e019c26e84f109e62cc46768ca91676387c21a83e1167a11cc5a045ed957e033c0b085ed165a00dc68780668bdb02745a28abf019e10ec59d8395031601bc5a085dd030617d412fc6ed165103b655f80cf166e05840608b33046e0c8c10380ed051231a467140ed957e2cdc1918237019e2be4596825f04462cc40d9821e813b2afc0678b3702c2030404e80ed1652060c5a085af0bf22ccc10385ed0dae0a243188af919da327459645f9957e033c0768b2903062d041f2809d02c2030405d80b700a217e41028b2d166a06bc57c818b11e20a24152829d167613b42b580f9012e2ce468a8e0b155617722fccb4107ca17e41448cad165a1b9438fc10701062cc22fccb37168216bc1f28527019e0584671869d0dd213746cc88f10ea61b9459645ed819e0c8c1038cb305f510ee06084f31c09062e06783e117062cfa076c09d02c22afc040818b1676137c1f183950b9a03b410281af1659062e0c6810d029a062c21d809d157e327c076c0ed0102058406085ec813b030c05880c101762afc04e823f048a08e45988b37166606cc391818503022cac5938b29025e12545968037040a32f42f7c28903d51256656830d1be9026e02f870d018e378412a824b16622cbc5998083035a34440688d3701360e7459f41f7848607fc1e883ed07ce14cc5a08b3f167a0e7406986e1092a0ff209ec23f168a08cc5998b5f03ed0186144806100ae0f5406985f90bba33b46658ccf0e3e04f459381e1165e0a7c7068b370bde2cc20f0c39503fe138c0f045f98726034c0948cb100de329c59981ff165a2cbc0d78cad0546) (q (ReplayFast.packedGroup 6 0xde41dd80f11652075c59780f501e6009c015828b09ba13a459d8b43051e06dc0b6810d01ce00b41698d6f092f05441ed849588c611a61de8b3c851f007c0fe81ff1666389455f428b87ea18140788b2902da039c016802b092a0a2c59e821f18f22cc42318e4e85170de424a80f1165205b40eb8b2f01e603d41fa86550c0a039c0158ab5043e150c59885ad0b6e0b4c5aa856b02a20a3c14584c308d112560788b29005a0fd430280e700562d041db8473967a2d2416981b68877359c59d43f5877603c4594816d03ae2cbc02a8081021a38ec055437986f20eee04e8b3e86f32d140788b2902da075c5978055010204341b8866919d204642198b3b14162b4c59c8389173e38b455f437181e603c41f283e31682321c59d41d79bb6075a1a7c4ed09ea15aa17ac2d104390ac60fb8b4507c613740408b43072a0bd42e6425f805607b20ebc02b03d504360eb8231005607ac0eb810d168a09140a1423d8562045a086c1d70462039c015825f07de0fc41f58b3f16762d0459e823d03e60a24191810d164e3124158cc81189d043601581d7046208f40f980f505620ab459b8c2102190c8e1c98e01157d08f612f83ef16760fac59e834307e22d0459f81d70152039c016801b0042009c26e8b4307220ddc3338601047a0b4413d8b4903ee03e4594423d84be150426e83eb167a0fc45a083ef1676075c11880e70056007c10e8b31047a2cdc18f873305120bee3648b2684bf075c1188021004e00ac00f80c704be0874598823d166e07b45af8e2884bf009c118802103ae00b400d802b04f6103c0f681f789d62d1a0edcbef05d5075e118802b165e08ec0dbc21f1661067e11883d70922007c2e282a119e22ca4073843316760e4c0cf8b3d08d6313c333866b0c021a6c5a4849b05a216b418f419f99e200b41508231036e2ccc195819f1716390416641b784722e2c5a241b582ea128c1508b368323138412181ff03be185c340865903ed043611e8b30802305c46768053013a387c59885dd1996043400480110cc2090411b8b2f1666064455f8e0d09ba13cc3638b3a832306cc1b28106830b05c409781771a1e05fe04e817981a601a20bbc17100a602740008007000600dc0888b2d0bfe3384478866f09ba1b1c59d84f3168a05861ec82450cd104860fd8c46823b2cec08e84df1685047659d833d07aa0e2408dc37719d219ec36e408d96722cec19e83d500ae02341c4809d003e0fa408d8b45023a2cac1d4805901c2389469a8d3d04962cbc5988b3709ca059c6898e1e823b2cec1ea8b39013a007c06f80e3157e34d425f8b2f09ca362409485170345046e1f4801f049a38941d440d787de007c12686fd1c4902de11a80d502ca06a40ef8613196e1a6c2168b4107ae2ef425b8085167a320c231849680db096402c801f01c20cac37e831d0a7a031a021c01f046208e47128b32803f02dc08d8abf003e0e2459f80b100da04a403a804316720e5c5a1406d82362afc00f8389016201b46ae8b2680db2cfc1eb811b157e037c595801f071202740bc8b3b00da2cbc08e8181166e090414680d709ba2d9459e808517d9047608d8abf003e0e240368b2f023a08d47088b32823b2ca459f83d7013a2f5208dc01f167e034e1ce8b42803f2cfc00f83d7016f2d040bc80a3885a2cea00fcb3f013a058400f80d3165602dc55f811b166e06140c08189164e377c5a080a319b217fc34086dc8147028c59f809d02f22cec0368b2f02c202c40948c7d074a37cc3b88b2d03222cca08dcb3f013a007c05180d3165601b4597805502c2090406b8b27030e347c5a040d780da2cbc59f809d04823932051cb3f013a01b4597808101462ca40bf8181164e393459b40b781a62cac59f809d00da2cbc05b808100020024594817f03022c9c59b812f10c235ea05bcb3f013a007c0368b2f02c22d0c0ff80b71a75034e59f809d003e01b459781610d3205dc0bd8abf16522cdc04082411a7602ee0ff8b42813b034c06b80ba803f13740bc8b3b013a2afc1d280df165605e459d8b3f00da2cbc06180b1070e2d9400f8345069e2cf403a80851bda04a408e8b2707ea2cdc0c081891652120c5a0846b142d027626e817916762cfc0368b2f00aa0584061809d036a0e1c5b28345167a02146f685e8813b01b4597824103b6075c59b811b024202720dac4dd02f22cec0368b2f02c2030c06083a116862ce40ff811500722d146288081165206045f3854282f301b459781b5164e061459b824102c205fc5948081167e05e459580d7030e2d0402a81b7157e0e4c68f41b7836a2c9c12f813b036d097e59f81b5164e05fc594808102c201b4597805502f22cac06b8185166e09040c38b410712347a0f1c389074e2d0c6978b38836f02c403d41b5967e06dc59580d707aa01b4597805502c202c45c18abf03c62cdc0c08b290102097c17d8bd50cd233a41bd838903690bee12f8b3f036e2cac0f18b3703122d0425b83d501ae01b4597823516660bec1c4866506f50bee59f81b716560f5406b8b831c222afa12fc06d1b922cba0f1cb3f036e2cac1ea80d700da2cbc1208dc91c9906de59f83d500da2cbc34c817702f62afc5948b3701a61b320dac12900f502de1208b37023602dc090ccbb00dd046e0bd8185165604bc593411583fe090c5a840ed843a0ef41688d6481a3) (ReplayFast.packedGroup 6 0x17840bc40638106008c593810d01ce009c015801f02e2018c59980cf165e09240768d351c4a038c55f8b2b025e05445ed8215993e2d1427981ec82a3092407ac02b0bdd03b60318b33019e2cbc1248023164e05c40418053021a00ac1e883ed07ce0fbc05585f116822cf45a286550d3a14745df85af051214d426e81f2819f008c59381710106014c086828d019e0f441f683ef01562d045a28655177d033e0118b27051a06b40318b3302e2020c029810d01ce0084013801f0576188c329866904360bf42958b45049a035c0638abf01c62cac5a1812f051e1852031c023164e05c40418053021a039c0678b3d00c62cbc14682bb0cd20f4c59f406380c62ca407c80f700462c9c0b8805300560d3c07680c507a20fb41f781f31c0e2d045a282890cae2efa076c063165203dc07c834f019e2cf4041802d00560e1c10a838907be03b45a282890e2d033e0318b2901f203dc041802d00560f9c0678b2f069e0e1c10a838902da03b60118b2702e204340738bb50bee17f463f8cdd0cae178417c82fd1a8e2cac06f8abf01da086c10c800504ba01aa076c5ad0a5637045a240cf80462c9c0b8810d01ce06b414682bb0c46194c68482f904ba34fc3098c7f1769018e0118b2702e2039c031815108c603b40738023164e05c40318151021a020c23180cf165e0a340d686490dd60ecc67d40cf810604340118b2702e2014c0a680f5015631fc703869d0056033c5a2821509ba320c59e851d0a5d08560118b2702e2075e08680e7005619240b6c28903dd033e12b84f3019d03d6011802b01ea1c5c09ac279184503d65a283df01db320c59e406380462c9c0b8808300a60434301860519c202ac0318b2f01da095c72340f3957e03c66c58b4281db008c593802b019e13cc72340cf83e60a2437540638c0e195c312860319de06b4146821503ba09746ab4023821a039c01680f116520204076816d00462d14126825904a6095c5998b3716622cbc06882d300aa018c59d843d16822e2c59e8b4907ba331a031c0ed00462d1412b8b2f00c6094c59881ad021a006c059824d1666033c6e481de819f07ec28c8abe80c703b40118b4504ae2cbc02a80f11652096459b825316620b4c1268b3301a205b40628081021a039c016860f19de180424b8668804703b407a8b33048e09245988b2f03ae183c01184dd0c1a358c05d8abe8047075c30780ed01ea2ccc1248b2f00aa03c4594824b166e091c59882d3035a03cc175816d010204341b885eb05622cec27280231ac62cd455f80cf00c62cac09a87aa856303b407a8b3304922cbc0788b2904962cdc1238b3105a603cc1758527190e36645a08b430b5e138450041d781e22ca407680f51666092c59b824716620b4c1248b2f035a05b4062810d01ce00b466e86010436054428e849481eb03d4079802b03ae2cbc1588b3b069e048c0f742b183ae2cbc068838d157e0f6459a80f1165203cc07a810d00560a8c15881ee87b3081c5a1438d81da02cc00d851883af36ac068842f16820f940eb42f59b4e2cfa0ebc16d00aa03c45948081021a19a467485f1196e10cc59d84e5036f36340114115822a2d0a0b6c0f1165205bc14540ed81e22ca41ed8b3b01da05bc52a40ed804e008400f82f5018e03b459580dd09d22d141c68b3307b2120c064816d166e075c59780f116520204251850881db13a45a2837101e22ca40b184a3036e2cf424180270042007c17a80c70192075c597805501020434073802d005602ac3028d6f01da2cc2251c4e9168a075c7138b2e87b713a45a28483004e008400f82f5018e03240eb8b2f01e22ca4040810d09ca0f8c2518b2b02c6365c6c841b789d22d1424180270042007c17a80c70192075c597805501e22ca4040810d01ce00ac1ef83db167613942518b2b02c602ac2178d6f0c0a2d040db8b308947032406f80dd1be22c5455f43db87b616b42748b4507be009c010801f05ea031c06481d7165e01540788b29010203cc0868c87168205bc25143db89d22d141ef80270042007c17a80c7019205b459b81d7165e01540788b29010203cc08680e707b62cec0918c87063e2d04168816f198e2d221edc4e9168a075c59784e507b513a627a82f502da2cdc07a80f3005a2aa426e84e916760f6c1db8b3c87b7120c0138021003e0bd406380c902da2cdc0eb8b2f01e22ca408680e707b60a2c02a808102de1b9c05582890c0a0c7c1688b4889eb009c010801f05ea031c064816d166e075c597805501e22ca4040810d005a16b42dc8b4102de0edc59e83dd094711ac055869b0935120e01382f503ae11ce59783f5851e2d0a1bcc2a116690bd60b68b3703ae2cbc05a82f51b562ccc59a832b04d10bd61dd82f5166203c459480f506f22cec1f683e707de2d042418b3d168a11ac28e890686f32cfc0eb8b2f07760bd459883d100aa03c45948081021a0de45a283f107d62d0459e816f0646350a1bcc1ad07a203c4594810d0036008c27286171ade19bc0b7837916820d0c1f48b3c85eb05b459b82f5166a0a8425142f585ea0fa4015802504390de61e880b506ee1b1c1c48abf027601d217ac0f11652020408683d103ae2cbc02a80ab0c0a039c0158b3d043a0b445a4828b885e2d020dbc2f5169105b60788b2901ce00ac1bc83f50c0a05b41f883eb08e62d020b6c3f50c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x3384073801b197e044c0948abf0ba601e2015c01304922ccc0688023164e095459b8171049e2cc404181d68027004c59480f901ee008c593810d01ce00ac1dd80ab168a07dc03a81f3051219240b88a8d166d02ae59f80631676008c59380e7005602ac55f839304be13741bd866b18fe07ac1448bb5028502ae0318b3b004600ac0f58b4306ca040c599406d805601b459780ab04aa17bc0368b2f0156008c593817300262ca408680e7077619240418b3105be2eca076c4dd03d902ae59b80631676039c0118b27015631242ff866f19c201b4597817300a604341dd86491c3e062a055c06d165e0a2401180630922004c59480f900562b040f7406d80462c9c036828d01562cda036c063167601b45a284e500462c9c0b9810d01ce0eec3788648815702ac5998063167601b45a284e501da12440098b2900462c9c08680e7003e0a2459a832b1baa0c745988e4101060eec0b98a57197d03b60118b2701ce091c1258b31166e0a340768c4880db02ac5998023164e05cc08680e7003e09341dd8075197e19240368129051a2cac59b832f1ae901d60098b29005a00ac0418085166201d459e406d81562ccc1dd8023164e05cc08680e7197e19240978c7d05120a3455f806d166d02ae0118b2702e6018c59d8053021a039c00d80d101562afc06f8b2b029a2d1409a8cbf0be604a4337814f83c601e209ac02b01062cc409a89b8829b03440118b2702e6018c59d810d09ca36ac023413580262ca40118b2701ce0b4416f8b37051a31246a58d46815703440118b2702e6018c59d810d03f6027e6e4804680eb0fac10e81550779011e6cb8c6306f9004e0318b3b00462c9c029810d010205ac03a8b2f02da2ccc05580d109ba011c5a083e10eca17cc094866f06f60df41c48013067a088459c81fb173e2afa023c0631676359c0238b45029e2cdc2dc802702da2ccc09a8021003e008c0a6802d0036027c144831f04f6308a04fc08100462c9c0b5816d1666034404f414f82da053c599416d808e2d140118b270102018c59d810d0042009c00f824d077605b40638e2501c62afc5958b3f025e0f543b2416d808e2d140118b2702d602040318b3b00a604341e883eb0be62cf459f866f036d02ae0238b4500462c9c0b5808100c62cec029810d166603440b685f30cde02ac1f58b3d167e06de1a1832306e902ae0118b27003e011c5a28b33026a02ac03a8b2f051a2cdc6b68b41004e008406380d102d60434040805302da17cc34f802d152616b424d846308d611a20b6c023164e01d459780ab051a2cdc5998135008e2d140318b3b0042009c00f83d107c2031c5f48b408157018c59d8d6716660344055414f81a201d45978023164e1b34031843a826b03440238b4500ea2cbc0118b2700c62cec12c8b37051a359c055404780c62cec02380f585ea2cca023c04700c62cec03a8b2f09ca008c59382471c922cc2023c3bb00c62cec1f18075165e13940118b2702d60204029810d0be217cc65b866f008e2ccc6d581b6808f008c5938075165e03d459a828d166e018c59d83e302d6043404080530be21a7409a84e5003e011a07ac06301ea2cea09ac06316760f8c0118b2702d6020408680e705120eec3244075805601d409a80d1029e2cca09ac14d00ea04d4015816d015504d60318b3b004600ac1f18b4504ae04d40f940fb874607aa07ac3e30157008c593808102d6027e073810d0c9101d60318b3b1ace008c031814d00ea095c1dd8b2702d60204029810d015631fc07a86ea80eb2e4429684f70aca03ea031c023164e05440318b2f05622afc05d802d004e008400d8023164e027c1468b37021a01d426e821905622afc1288289003e2cd415d8b3306560c6413d8b3f013a35bc5988dd518450aee08680d1043201d426e82b1157e07ec6b78b3100462c9c04f828d166e0a2428482bb01020c846dc42bb81a21424131800b175e18c2128c24b04a22ccc59880d103f635ba031c2b1157e086404f828900462c9c029802b1a02041c0f58b4316662cc412a80d1040e2cdc0b880631c0e0bbc3198c70856301d41c0801b1bd1086621680cf967e0f5c5a04075967e38fc04e802d00ea0e1c0118b2702e60f5c06783a5157d033e0168075070e0e240118b27021a039c0678cd9197e31fc0008c42819f027c1448023164e04bc59a8b2b019e2cbc1468de5166d045e16f8b30819f00ac0f74075813e0a240118b27021a039c00d802b018a02d41e883ed07ce0fbc0f98b41167a2cfc5a28b2f02e6021404e828d166e2cd465f8129019e01d43b48abf022b04bc59540cf87120e9408a8abe813f008c593810d01ce027c1e883ed07ce2d0459e8b3f02e6021404e8648813f2cfc71f809d005a027c1c384dd081e008c593810d01ce05cc1eb864901021bc45948b2f01ee0d3a04fc11718fe17841d28abf013e2cbc0678b33074208560788b38819f00ac06782490429027e1d28abf022e31fc2f085fd196e0e24086812104322ccc04f80ce84330e2408680bb02f305e4035412183f604840bcc00503b9045e0118b27022e05460b98e3e822f008c59380e7022d033e0118b2700a6043407380cf0496091c59b8b3102e2020c15d83bb0cd103b62fd874c819f008c593810d01ce0084013801f018e389406480e3167e2afc595812f02ca04445ed8c7f0002) (q (ReplayFast.packedGroup 6 0x1de0218b3b16861c3406f8b2b00ee2cbc271808d016602d406480e1051e2ccc59f814d046a0f541c880a7826a1d7c635408d80862cec5a18077165e138c0108b450e1a037c5958059003e011c599824d02862cfc0638b3d07aa0e441f8834302362d02023cb2f00862d0c3868059003e07f404680c7008e2cfa046cb4303fa010c59d84e300422d1406f8b2b04a609645988b37011a183203bc021168a2d0c38680df1656016400f825706aa38345458e051c7a2cc400e8b2d014e031c666807702520e2406f8b2b00422d1459f83f1168212dc04e83d10106010c59d805707fa347c33e82330c162ccc0c9832115c1029e04180431676015c5a180c901c22ccc59f82330446080c1ea8ce6808700845a280a700862cbc3048a8a80872d0c0108b4501ae2ccc0218139165a080c06f8b2b023a19fc31986d7166e19ec67780a7016603441f7801f046a06a46a7826303ba2cc419082891c56323c53d8319070e0b6c4d94139814e2d0c0108b4501ae2ccc0218b3f0166034406f8b2b008238145978055046a07f408e867f0c66053c5938165074a2d9403c8b3d02520f4c557411d814e2d0c0108b4501ae2ccc59f80d107de02dc1d28386814f2d0c0108b4501ae2ccc59f80d10e1a016400984dd09e62cbc11a81fd014e18c431a8cef0d02077c0d381a9165a010401880b7868a0d3459c8b3d072e0fea053c0a7166200845a280d716662d0c2798b2f03fa137459f80df1656053c593811d016e2cb208ec0411a19029e0108b4501ae2ccc5a184f3165e07f411a84dd01a2037c595860d19de18c40a78b2702ca08646b7404380422d141f78b430e1a016400f8043018d023667786310dad010e06f8b2b00422d1412c8b3702ce094c598808301ae2ccc5a18257165e07f402a823101a22cfc36b86310c5a33bc3308d3f07ae0a3455b40219686008426f8b3b09c22cbc26e80430166039a021cb430042137426f8b3b09c22cbc1d280771b9e3132010cb3f00422cec5a18103166638440108b3b1686040c5998391013a037c59583a7167204cc08e8ce9168219ec04683fb167900865a18021016a0f9c59f8b3d1c962ccc021837f18e61db459c8ded15ce0e5c50d404380422cfc06f8b2b07da2d0425b84c1111500865a1802100862ccc0fe8203165e2cb40d781ce808700845a1870d0086037c5958059003e038469e8e251a6a2cc41258b2f010606b46b18b3700aa2c9c0b3828d167e079404e8cef02c100865a1870d003e00845978e4b1666038469a402196861c3402180df165600845a08169014e2cdc0aa8b3301a204e436b415580422d040538b370b5e0f945a1870d0086016400f80e11a7a2cc430686170cb214ca053c3e516861c3406f8b2b003e357c599824b1c4900865a1870d0086037c5958021014e059c0b18b370d6e2ca2010cb430e1a010c06f8b2b00422ccc06881390dae2cdc64f8be2827301545a1870d00b2004c318862d19de36540ef8d23167a069c596834d008200c2010cb430e1a010c02c801f01c234f47128b310496183459b86130caa1a6c0aa828d166a2c9c09c802082ab183430986550c1e19cc0708013003e057c0b686df02aa0bf20b6c60d0c1e33740d682f1043614ac1dd8d6e82bf004c00f861105f2055659482d102be118c23b8b3d07be0cfc1da407580ea055a0a7c0df1656004c36b8b37166a04e4678414d846a0f541c884e31bf619ec6748cef1ac1050e1f5824d1c4904d606f8b2b096e0a2a099c3d507163492089c0df16560f541f88b411c0212dc6fd404796762cbc11a8057013a0f446d38b4507d60fc459e8b41010a0d0c1918cc90026007c0b4817316562c9c06f8abf189e19b43378cb70bca01bc0bc8129008d04360b48b2a81f7096c5a283eb167a0fc45a083230686021402b809d07a206bc0d98b2d166208cc66480f5026503e659980d107de0f9c5a28b3d03da06bc0d98b2d1662080c10b40f582e605d46d940e78852328c59a40ab803e018c69a407585a2351a036c12f1c31018e56c80e316562cfc029cb3505120a8c14f8b27030a2cda023c289024d00ae6fe8b288043004c00f8127087a0a245a085af177e1b3c36f82d108c60082013c24901f5008e6658c4e8043057c594401380c62cec6b38b3f0026008c595401380c62cec0098b2f1be2009c0108047168a01b45a0830b166600ac06f8abf1b922b2a015c047168a004c597806d1682008401380231656037c1858abf03f62cca011c02b008e2d1403a83bb00262cbc0318b3b00462c9c029810d01ce006c0b28b83197e19a455f812919d2053a023c06d168200ac1dd80631676008c593810d01ce006c013801f008e2ccc59f80ab165605945c18abf1c4a03841f48ccd167a04a40428cbe815700ac0368b410042011c5998023164e004c59783bb021a018c59d84e51c9a2cdc0138df7065e2b82023c0631676004c59784e50776008c593810d1b56011c0b28b2b01be2afc6ce8b3e8057004c59780631676008c593810d077600ac5a284e51c9a2cdc12580f48057004c5978023164e0434073825904a62cdc5988171051a3502009c0ab1656037c55f802b09ba008c59380530026092459980d1021a093c598808304aa2cdc0b8866919d2018c7178b3a8157004c015824f1662020c0868249166603440118b2700a6095459b81710cd2) (ReplayFast.packedGroup 6 0x332c0118007167e02cc0108abf00c613745e18439167638ec69440398046001c0108abf00722cbc031858f085632a46808ddd007317740108abf01760036011800701c62cac59f80c900422afc219842f16762d041c983d502d201bc02c812904822cd40cf8b36800f17e400385dd166600e459782351b9210bc0068b40800f004c00f80071b0e049a003cb3300722cbc144828b046a008455f81fb00460f8402c8169165603746f880470242001c6b9861680b3008c064809e8073008c0108013166a1b0c072400d87c2332c01180c900422afc028837b06fa0e4c00680dd021a1982011c05d167600e401183ed00b22d02011c08b166e00e403b805d1676017c0108abf0046016c59781fb003e026c593816b02e62ca45a0808918ee02345a2409b80ba17e2045c03900ba026c59d4039967e01dc02e8b3b00be008c02d8b2f046a008455f81fb01a2004c00f80bd1662022c59c80390732029c62886f30bba021400584dd199e2cf45b281dd07ce0a246f08b37051a2c9c2288126811702f4598808b167e01dc02e8b3b00be008c02d8b2f046a008455f80d100a2007c1a280ab0cd2021459e83e71bc2031c59b8253168a036402d8b2f1c4e1cda055c0bd1662022c59f805d1676017c011801f015603141c38de1018e2cdc12980d8818b017459d80c5017a2cc42148431180102f659f807700ba2cec011805b165e08d40108abf03f60344028801f010606b46b78e070cd21374312869d19da029c59c834501562d945fa8387167a2d14062851d1936086c298832105e2352459b40ab80422afc011805b165e07ec59f8ced014e2ce402e83a11675029e01c83991a1502760b28b2a813705c40ba8ab6811b026c5a14077819e017405140618512004c00f8129021e321202ecb3f0046016c597823500422afc0fd80d107260f546e485c680b7016c12b8dc50045016e02d8b3e80b3016459a405b80ba008c12d8021157e007c5a1870d040e0e74063805b01f22cec0818b4501f60fc41f581f316822cf414480f51c3208f462780030cde1794023405b9686008c12d805b167613cc2a3405b89ba0f440108abf073a008c068801f02062d141f883eb16822cf4696866d19d219bc319867b0bca37ec36e8cb1096a2cac09481a3064230a428d40239666008c5a14059836a05cc593405780a62caa023c3931a15010e71b8b2a8047008455f870d008613740238057165e02ac47883bb165a00dc02c8b3b09be0e545a2806b07d617740118b3c80b30924073405780861c3400f84e109c62d1459d824d1381010e0108abf0086017459781ff0ea2008455f804300be017459781ff00b62b3402c85910572018402d8b2700422afc00f80570e0501862c8805f00ba2b3402d82b91676008455f8061167d016659a804300b2017c02e84fb017a007c71c832b0ec20c7202cc021157e017459781ff00be2cec1dd8b370482359c02c40438e1a008455f8013003e010c03b81ff040a011c5978b2d166a34d465681af054a334c1e8829d0776025c59c839b011a2cec6c4812900da34e4595408d96722cdc5a283ed07ce0dfc5a085c3173a307a03bc043168a1c3400f808d013a2cbc27d80771a7a031c59883bb0496020c3068b3719de10b464f8b6b1681027604680430e1a007c69a8385167614b459f8021157e0e543868013013a029c5968cad035e164404b8b39026600e433785e51a1502363868021157e023459780ab049223c459683bb014e039c59d40d7995207b2053c021157e0e5401b83d1053102360218b4500422afc00f824300ee34f459883bb0c1a333c2ee808d16760f8c02c408d80422afc7288021157e01ac01c8b39068a0e841c340778486008455f83d10776016459d83ed07ce2cfc5a08b3d073a1b840c8816f02ea06b45948b3716620b7c6fa81a9165901661ca85c680871c340108abf003e093459f80c7013a0f441f783eb07e22cec59e8b411a5a02143368ce9196e010c0238435006e2cb44788b2f16d6183459b8b311bea0b7c16d8c88808f008455f81ff040a2cbc4788b2c8087007c3868b3f00422afc1f58b3d07de2cec696866f0bca19b465b8ce9010a0fc45a083d1073a0274126854100862cbc278804709a201a45938129166a015e69c8114808f008455f8013000600e401b8b39165a32b40d7809705120aac17d404380422afc009801f03fe2dac0f0806f166e0a2471b831d065e2caa010c01f00b22d0c3868021168a01dc02b80431666093429c80c680872cfc02b807709ba010c59d8021168a2d0c3868059003e0f541c8804704ae031c1f58113167a19ec1a18d1280af01dc26e8043167600845a28b430e1a016400980b301c22ccc59f83d50722023459784f100ae080c5968b3500822be40d7829d006207dc04b833b06a62ce41bb8b3d19d2385202bc077168603845998b3f00862cec1c883d509ba015c5938135014d015e5a180e116662cfc0218b3b07220f5403b84dd00ae029e6c78dfa80af01dc0108b45011a2cbc2758b3f01c22ccc06484dd00862cec5a180df165612d425b8b4100ae08cc11b8b31166e041c3b182a70e9d015e0b2839107aa015c0538ccb0cc200341bb40a782ca0e441ea862d04c6063c5ae837a811b010c59d8b43167e0e441ea80e11666032405a80b300ee137438680df16560a3c11a80a70299))) (q (ReplayFast.packedGroup 6 0x38c59980091676000411b8b37046a2cbc35a8e288013000411b8b3704662cc411c8b45046a2cbc1d18c5e80070394011400180022cfc6b38b3b07ae38fa000c00900022cbc00180058746008455f8caf0dd9000e0008b2f0012001c5938021157e000c094812f166a2cac14f8d1c8007001c5938003013a000c03185e30c6617746658007164e05ac594800900022cbc5b980391666004c00282a7055e01a459d800b165a013c01180c904c1002e01180dd016602bc0568013035e015c59c80ed02650016011800300c6177430f8007164e05ac594800900022cbc5b98039166603240598021157e004c00f8dfd166238a40d5834a800700240008b2f16e6001c59380230192008455f8051012a000c01b8bdb165a0a2402e40018012001c5938023019202cc0108abf0026007c0068001165a06a400285dd0c3e333c0ee8289166a002c0218b3306962cc4023832d16561b94040802a808f008455f801f00022cb40d48023019202cc004800d000a177466781dd0512002c30f804316660d2c59881df000e2c9c02d8dd517ba05ac594400b800e2c9c0008b2d0352003400285dd199e077459a8009004603240108abf00a204bc0308b2b0cc20cb4005400580022cb40108abf006e00340038b2700460324033806b025e2cac06980dc800300340038b27004602bc0108abf002600040978b2b01ba017c2ee80a71672001430b8cb70cde011c04180851662336c59e404780422afc0118007164e04bc59580dd01922ef45a0842d16760e4c2f38046800b00340118007164e008455f8001025e2cac06e805f0bba029c59c804d000a19e40718b33001203240ef81dd09ba018402c8b4316762f8c05b83a117ea2d12002c021157e029c59c8023015e02b400981a7000a00c402383451675017e0048021157e001c5938001166a04bc595832d001a008c06480510026333c005866100c205ac69f8b29009f37f4598400b810602040058b311652013c0ee4001801a008c0648043166601b419085df001a008c0648021157e019c031800100bd01b60218b33001a00240038b27004602cc0108abf003e016c02f816b02e605945948b411656037403185dd199e01a459d8d9d168a036c2dc8289063634fc08b4069800e054459340638046001c5938165165603740b98b410192008455f806f1be2028a02fc0431666001c593802115122afa02dc007164e008c0648021157e020c04080a116622ca40278614808700340048007164e008c0648021157e038c59581650c2a2cd4144832b0072020c0408dbc8073001c593802301c62cac0b280c900422afc0288d84801b008c05a80b3015a0fd2004c007164e008c0648021157e2cdc0b8800d1666038c595812f00122cbc05d8afe801300345998009166e003e0108abf195a2cb401b8023000e2c9c0718b2b025e2cfc0b880c900a2041c5988e1f19da05fa006c00900422afc006820103f6010c59681af165d003601180c900422afc0288007164e2cdc0b8800d0cd233bc6708039165e0a3402d800f176900e60048021157e00e401b8b2d00bb06bc01180b303d500e60048007164e2cdc0b88021157e014401180c9001a19842ee80b30026007c04a8e371656037457c805f165900360048b37000e2c9c01180b3015e004c04180850002002c5988b3d001a2cb40d88ab31672010c01c85dd199e016c57c8b2e80b70a340ee4043804602cc0108abf03f607ac5974039804603240108abf0026007c053806701ba010a006c009000e2c9c59b8021157e08040068b2f051a1d22006c71f00132cdc0068b2f00b6017459c8b3f0026020c59881b3010a2cf401180af15662cb400480010512001c59380391666017c2ee85f51769017e0108abf0402008c06480d300d5017602d800900020a240038b2702e2008c0648021157e017459980e3167e2cac1cc812f1c1201a202ec05b01022ca40048289000e2c9c0b8802300422afc009801f00ba0374595812f022217f432b807480bb096c1448007164e008c0648021157e0e64072805d0bea0444094805f0bc6179431986811686081c6fd8263096a0c840d0405f804203ca02ec021157e1774078405b800e2c9c0b880230192008455f80510cc2177459f803900b60854599405b800e2c9c0b88021157e008c06480af015a004c01c8b33166a0a741528057165a00dc10080d318a1015e0d780968073008c0108abf01c6015a006c023000e2c9c0e98b370192004c00f85930d9a0af4594827502ad001e01180c900422afc0288013003e001c0718b3f165600e46658e3b001a38dc0368b35165e0a842198b371676059c12083931591003602e8b2f00422afc05d805d165e016c08f82890072333c3288023000e038c5958b3f0192008455f8051001a1c14676805f0642018c1688379166e059c5f9824102c20bf426e8b450b5a2a4a031c05d165e00e4667805b051234fc59881a50046001c0718b2b167e03240108abf1bea2cb469987011c7602941218b37168a2a6c2dc85ad168212dc24c405f80ba2cbc01c8ccf00b60a2469f8b31023e164c01180b30f2e017c21581b880bf0174597805b051200e43288023000e038c59582d105fe2cdc0b38c4080bb376c02dc0070046008455f805d165e018c2c7805a80bb17e401c8ccb167e008455f839307aa37241bd405b8072) (q (ReplayFast.packedGroup 6 0x26e0b980e9047901b613380678176019a031c49f02e90176427811b0fe6017404d817910aa1744355806309561d8406987d880c705e4031818b00da114c0d387b48317260c4c3818b102d034e42b8add0fe1018e0698a18802f005c0314155802e0552003c017000d06de00b86a280cf005c03341b5802e1d2a0d9c017061106c600b8bb0835f005c18541ad802e09da0d5c01705c906a600b8df682e3005c64840c7802e031a018c0170061017642d811b00ba026c3f9885502f2174436a8c590eb6207c53888568237112c226878100ba046c42d8a871011046e08d849f0ec237640b841a78f76062c3db40d39476062c516405d81a601720d2c49f08fa104423f41a386c62132069c4ab0ec2162c069419f891e21320c9c4ef08fd06460c787b8830b1c2c0478adc81b3121c20080ff01b2106a08dc48710a10176426884f00ba026c247811b06c606140c88a33032628c432382ed1282067c20c855b0375067e34586ad14c61d0a0c9c19114660d8c24788eb0a0e1a4a0c2c9e9031627ba08dca2f0802046c3b0849118da290208dca2f0802123c51f8a410992061408d8e40830b0ec40bc8ba080bb213404d8179030a28bc5118a3514ba123c2e886d50d1201720c2c193013612240cf818514520ec42638be5042224fa0c2c1790309057e1d8815e833f12240c9809b02f2289c521840114820ec42388c6d09221d8451f857709920b54625419393d627a44f3819186c6124a0c5c3b109120d8c20083690d161a1435e86910a3e26d4237418588020d8c2478e1282ff15dc0a941798b4621620bbc49f0b7505d62d88561060217045848b1108f505c62c58dad15aa1cb20b6c1e714d9005e0b6844f002d05be07f81d482db005c221844908a21cbc39e8b4b0e4e122c39d871482d7127439641678b4a2f02031c30104fa018a0b2c1970671058e0b18165155a144c52341658a1a141c521416391de2454282891882c3279428789f0815f02bc14185550ab6314a033c067061235f20afc741028b373428f40bd829202f2070ccf5111102f62798547017a038412484ed028a057c19a826882bf0a9c6a64035806a257a0aecbef1ba209a20aac9911735054624687e0829f0564175414d83020b745724143804a36ba09ec13d0fd2140c3f2413d8a0e144444e4139838607144974135891e213a099c879091e21aa094cd17000104862b1856709f104762c6849f0b7d046e2488c6c822f15bc34941158b160d140628386822715b45b1411188860412083c2f1020d0436350865b031e0434650410f90ae142c3ec410d90ce12ea083c3271a0a33f2081c83d0a1e211207dc85d01f3143c44c40f59c1e2dc2079ccc50f1d03c617682b681db34ac5b740e785de0b62071c45314d1037e5ba8ae3174d0376420848b1085036e5d4847a81b32edc14240d3819e1cb2068cad1093a35dc26040cf885e36046d640c5895e379a030c061090102762bd809c8087163c02140bd81c236fa05dc58b19ad02de18886c0816b169437140af8ae2378a056c48b097102ae2878912815301241a3836a814f09540f840a5954634146da40a38a6e2b7a050c6a90986134a003cd69000e32aa04fc3eb19550276264852909cd026e2b78571144d025e13f8350812b111449f408d84aa07ca045c5711b6d02262bc815280c70c0403185b0810b18641054083838a01de2b986830b561ab432080768103071c354863900ef339426a40758ae62872037c48b1b5101b62458573144901ae1648453058d01a607f884080cf0c245f38bb080c70cd4199830b0b7901860ab815d030611ea02fc05f11ea23a402f835d11d9017e38388e880bb2a042cd405b8ba2154426940598df63462023c1c5008e0a1a020c04100f1015e0c4864680a726a4463892515ba26aa028c3631889013e2a88c648073009c4808027134e009c60e8a8e804f00e40138caa808f023c26b404389960e0c27b4027804e00e62ba8a9d0aea26bc54a85751212153c2888037838a2762019c433057100ae5f786be804f15dc29b8880804700b41b9402181fe204200fc0ff101d000e0018b5916a6088c5ab4013880e15d421283591411004663d84fe801f0354673400d84220b5a005c2ed0b65002652d8aa4800f09646fc40058252041456340038006309c1138bfa800708a41128bf080030014144800d165e001c59380010046000c6568b2d027a198a001c0210016000a002c007164e008455f800b165604bc00080230192004c0028b33046608dc0048b31166e2cec5a18395196237f42ee8621165100160068b2f0002001c5938023001e2cdc0028b31027a2cb40d78026800b003c59b800d165e00140038b2700422afc0058b2b025e008c0648013036637f45948cbd006600dc0e58b2c801f008c59f800d165e00140038b2700422afc0058b2b025e000405480a5019209140bb8b4500ce177400883f8801b2cd40038b2700422afc0058b2b025e008c064800d165a346c2f28681000208ec5988241166e090c5a28b3f046a2ccc0548b43191e0e7436e83fd168212d471c876305361d3a006c00104762cc401180b31b49001601180b5016602b4239800b165600040548021157e001459b823716662cfc029800e8017000401180e3166608dc59b8233166208e45a28235165e02a40108abf001638d42ee400b8046) (ReplayFast.packedGroup 6 0xcc13a82ff008612740154043804a35e40304033806600140518a030012112407d8575009100ce0048d79093a35fc61680d08013010c00280a30012018442480710a2201bc3ee83630fb500c66c08cfe8013001402180a30b2a1c34230838108160134248842f095212b40b885470066149c17f8a03033a00c40048be11b610136205804d004a11ea026c5950086102c2c884610702013204dc35b118d01c65a789ad00622a544ff80f5137501be2bf80710a9a01ba038c9ad039205ba037c5751c2600c2019cc3106660a74019404d819e10fa021c0431b860132030c27505fe00aa021c043009b110c00280a301f615d42d08049882e05d428a850f0fc5010e0028443014603ec2c8840700861244216819d0a4e151c27d84f704ce0994265815d192a24cc03040438dfe050c02184c1192a35da021cdaf068e02a42038b9f0b22010c6bf83b7087e14e46ff40439b5e101c00281cd014603ec2c88143076e35fc29c843f09f60a8c2ba85a11b6a1b4c31c8a7d1532105c0698043091a0f2c01a8b4c808705844738a9f18b900ae7118dd119d600aa005c4070ad500160028443001500ce0fb8546800b002c2288004806323fc2888a84800b010c04d81e900621244037800b0e1a0e04002827504f20aac14e82a70a5a191c2938a03033a01240d78b010e1a389401987a90f8e1ebc3e187cb0d5e122c03e40498922149c0ce804902fa073444884bd17890126293870d018e09d4248819d0ace1c3402481ad009a0d5c1d58a5111321cfc451404d94060d64528804d0a9a384c4d2895514a62a12024ca030ada01c41d4835900920394528804d031a15341e08e1314fd00160058381013600c40378591000a13dc21785910b2a0b3c15b8763081607da002c0310e1a026c0f484eb0a8e06a412d800b085e132c1c0849100de16442ca82cf056e0bb40c486ef1c4a0ea40028a4d061e21244fb836f158e1c843bf4005831238940d48105000a2244076409b80621644005859507022b342178a78809b29445018416806300c4021c539021100c600583810b2201340188569055610fa018c04d001601bc05280310a4e165416781e907021d841c48591051207dc205842b18ce36ec176840d0b6604144488bd1179a2e8c5e7809b16dd00c602681e703d2002c03780a5070230b43b0856d0e1a010c1a480310aca049450180c700e2151c1d4825b06b2388420b86a5135a153432d88911c260ca4507404d801601bc1c08c2d0ec22b3402640a58702029429c83f2814b09d41c08c2d0ec2165438682cf009a07a40f380a50a4e13ac05682ed055a0c342d980c702aa01c40d080050f2102b613a8dbb085607da052c3810b220d240f182ad0b9501362ca82cf0b221c3427d84fd056a0ae4293853b036e0bb46b585b300e20ea402688751222234447f81b90f3901be224800a80670ea40258ac68017002c20285910066149c29b80fb033a124403784f303de10fa037c00b0066149c29b80fb0b2a111c16785b305da16440f240338016040c2c885950ada1104223803301f6191c0d38a4d061e145428789f712161e6c05f811a806736d436d865f00161104019852d085a1654167810303420294080832680671654167859100661244377842f01e100ce0058441006610142c8806f087e0ab40d080a5033101be2768d4c801701bc248800b0a4e14dc0ce80fa801701bc248800b0b2a02f407d81a7149a1454287890b11fa23d40568902817b15d42d0800b1c42105a05ac565086e13da052c10315e6144428a8191147101be3b080fb0b42002c05280b50a4e09d408185750b660bc40f081dd00de237428889fa816b02943b0800b0b2a02f42798a07081602d46da86d30afe15b442486a4816b073c0e981cb01f228dc05a8a44817b02942938761001616442ca80bd03660af205ec11f08c102963b0800b0b221654230811f0192078c27b8429017a0d3c1358275053a03ec6da86d30c72168408180a5031a052c07e828303aa36c40eb40a5935a029467c40c980161654230811f0ec2040c2c88121057a0bb42a3825b064a197436a8db501f5002e22680c90a4e29ac0058491093a06740ef81d2801711342ca82cf0192149c2c881ed09e6080421f8b99001606ea100c0c9089a165416781ed085607be15581f683db149c2c881bb0b660bb40f2c2b3056a10cc56641bb94d603ea0d9c2ed0b6603ea0b3c16710dd03261b3844d14d6165438682cf006607a40f2805f187a06cc25084a5085a10bc25f80c7186a2eb45e58547186e03241f18e2517062c120d9c0330b2206ec15682a70366078e2b284ed087d06ee1b381e500be2c4c46881bb0396078c47c40338b2213ec090803283cb144428a87b91436289c0f1898a83bf077c0dd41e3891e2a1a0f0c9f50a1e279a0efc1cb0d2e2a1a0eec9770a1e25e20edc37f09f5075e4c4850f136107564c2850f133d074e4c7850f1375073e552850f1479072e515850f150906ee3e5850f0f7905be4dd8a850f9605bc4ff41b989162a1a0cfc5a313f905d60ba8850826b067c09a8a14836735341a441879476123450f418384ea061c0c181db0579017602e8445034f216c42a8809183a1f620c5c2110a4105d6244884c82e7214c246884c81730c1c05c81b281d303a4460411b8d4a0432074c1c71159034e4c4848d1305)))) (q (q (ReplayFast.packedGroup 6 0x1b4c2d08bc8809f226401a804f000a33f436985a10ada11040db404f800a072201ac0ad010215b40cc80350376168467e86d3034a168445a88af02a222a201ac081033200d409c804f1972206a027c04f01b601dc4974035810200d40cc8cfd0da611740a0c5a10cee2f2201ac081033200d460e8920806b02040cc85750b42050401a8271124d06660cc81b9037506660cc8cfd0da618e40d781b5129106be67e86d30c7215d42d08141006a26c471889dc810302040d781ba811f023c26d41cb80b22ac2040c1cb03a2200c0e780811035073e36981ce83a3072c0ccc9bb13be06644b541cf8b2e32e44ba41cb888233f436985a1039206fc5e441c9818e2ac20dfcc1d01f5069622e81a5119106ee45d8917197223420dcc90b11ea123455841b792da1a920dac99509fe27420d7ccfd0da606bc3e780810fa106ce60e87ec835f33f4369863910520f3c40941ad84fe2eea004c10500122ffc5c68c3b169e1ddc0e1805e82d71d3c205816a8153123c1ae80a8835316944ae40a98ada02a436985970a9220b2054c687015105ae154843e819f164c067816a803f10841b4801f0f0d055e2b6859d02ae1c3c2d285a31105069661c88c281d703ac40b41a3895620ba0cfc0e7102d02fe2cb86d30c7213fc2ea80bf0aaa054a015cab11035008e011802a833b05e40b9870e833307042ec40a981521a920caccf3106106462a081da831f16640608c5a825f2f1c5d5812f15e102362b78cd4811307cc0468088831b11b40e885bc82af1c2436a8156830304a45bc4167800a1c3a007c3e5001d0306060821f05c6060417440df81be059c5674189909e068c42a418383062a0c1ae836114c9060e1af8361149d05f62b78d5a82ef30bc61281f5182504c61c78c0c81bf037c098812f16cd05d65ce8b95172505be016836c82db0ee44c98d7082cf2b8c56b416582ca2bdc26f8afc82cb138458f4163956223fa0b0caed15de0e2c5754145828a38720aec48d091221f20abc16710bd04764188489106900fe01f858d01c2127c0bb819307d60edc0d2802d02ad0386187811c810f01744c74015810e005441540dd8b4e1742044c2570b79021e00a80ad010d005600a88170af202b42cb86d30c721ffc27f87e680b7165c36986d50d52016a039c5a7011100ee2ab841e802b037401d844d0af202b42d1844702a601cc00a80e081bb00ec0568447089a03740734141891a054a08fcb6d0909043e4058489101d02ae055856a81d7168c0a9403b807620ac01d80ad0af2165c369863901d6205c71881c10ffd03ae01d87e6819b0714718403b80761dec05680eb00761f4c3f788050b3a1b6c32f86d90c36097468381c1041a04c40664087900a20a404387d281d700ec40e4087898e07140a04069985601a43d8403b8af2165416680ad0b2e1b4c31c803b01d62d3c043881281d711040d0811f17a500ee05685790b2e1b4c35484bd1c3900562bc85970da61aa470e87410d721b44321864b0c72168c6d48e3300760052073c5a30e1d00ee62c86d10b4615e4136810f1b51005601d8da3098e168c2bc826d010e06fc34a8297068203ac00a85cf0c4a100c23284670a3e366c073823f1a11055655d880882a31234044414d861a060a05ac58f016902e618080b8801300240b1404f8a92013a055c5630155052e266816c818b162c06241438ae60ffa09ec57319bd04de16f82e080b715bc02d40b7818202da092c5a700f9048613e81b4823f21143c4818f111103be5dc8810809709b44ed402b80960edc06180ef005502ae2b480ab08f904461ac8740821f15b42638a09082a1572084c883091221a2081c48f0f05040607e8dc281f72034247880a81f321dc247886881e3169c2d188e081db0c4c5f340db929e12344b240d783fa2b6a069c87b091e21b2068c841091e20fa064c1510fb5031e439848f10c902fe410848d104d02f623c888c80b301643ee40ad817a02fc28880c718b21b4c31c80ac818f001441440bf817e1f8c3ac87d0817f00143e940bd8f9e14443fd40ad89fe204a052c55f014902ae24f814d0b7d02a62a98418814b159424f80db02ed01ce722880c80e301845d48a4c80df0c5429f8bde80c312ac6c14059891e1f6a026c21f048e2e3a024c249194500fe2c68317094e16fa002c005007e1f8c28588928087169c0cf403f8b2a04f2019cb9901ad00ae37f83e900950026055810e800b0024226800500120afc01f8303060a00cc1c28005007e00ac00482bf06060c1401985391c420bb4051804301f6176c2488591187d00fe0028009057e0ccc13382650e1a00fc06381950669010e2288008807f001400482bf066a164409b8b61008500ce386817102ca031a015c447001300ac0828008805711040048105000a00ac6e882ff04ea16440308bef028610bc15e402b801200140518a0301fa15b401580fb0aea00cc2cd86d30daa1a1c01f85150a1e017c48587eb11f900ce01580050066028c07d85750186280c004802300920edc025c40700b100ae004803300e60e0422183a90e3600aa019c00900660412021c539070a13da019c405000a002401980a301f615d450180ef0046010c499804b090212ca025c4a90091010e00480ef000a00cc05180fb0aea280c37f8048807f1fcc2e8403382220022015c04b007e0ea2004c0050012) (q (ReplayFast.packedGroup 6 0x2ac3e2408591f6254453a80a113e500160e6800480d307642868069038a021200dcafb163a1394592400b82b6056400d800a823b114c3bc400b8242002c1734017802e05841cc813081df03bc4034031895600c461941138a6e151a00ac015169e1ddc0e180ea822307e4562410f8a0e1e2a047c08f1c65043662a8739014e0b8a084c77b104603fc402410781fe2f62081cb17102d04065fc8c1b03f205da062c0c51ca502b6136871105e61be40fa80ac81f703fc05740f986be0232078c4451c4103b639583b6808f07140e68c0e807707141438047007618fa075c7dd01fe1f42049c13b012503a608f8e2081b7164c0b540cf8ad2063a010c02110e1030e18782750cea11d4280409f83160eb458140698c720332003c49f0ec22e9424f80071bb211240674007995635a40bd8007093e096418c80251af1018e0348806800f386c0318ba50336001a031c0c3093e018c04f8192802b005406d40e781622ffa070c30f04ea053a008c5730021036e3d187a703821e6a009c0770025034e0f88589178503462558760819716bc60a40c982aa213a05fc147034102be2b880ae80771a3401d40bd81fe107201fc56f007d00060008180816322e40588773082624b2058c9150ee625a2056c57d05261bd42da40ab891603fc08686390d0e0a0c2ad841a8153097405040a59ba63182050c1c115b6354454f409b8ade15cc4c54093889e01ec03c80b10036049a019c03301d102062b9842280eb07643fe405b803605ba027c0a706aa3262021c279099d00fe2b88573133d00e60e38074806707140e1891e805b07144de402b8126205a013c09b06b6070c49240238b0e00cc1594001800204a41148b88802b00543c981c50f3d005e6028c090726058200ac1c70f29004e4de8816801700b40ac4009815a002400281bd04e1002605688050af200140de8a4b102d00160058865000a1104005896d015a039c44a4005802602b400480150016031c0118017000a2d3a011c0ad033d004e056800b018e204c00b844d169d0016005800510e602a4228819c8017004c00580bf0046009c60e80c9000a016c00b835901fa370c4b1870e804f002c40540238882004e00580bf000a004c71080e710d1004e05f80050046004c069803f02ad004e011800b017e004c537886c802702fc00580050025008e04080be802703c4418400f80ba2882005c013001e02fc005830f004612340138677183a1f82013c489091a163400280a5004e2f7c08480390b2e149c26383c31b41008e2ca80bf000a016c1af81a70886004e00780bf0016004c244848f1c4203844374013802603ec00780bf00160c3c002805b102e168c0a985770c8e04e2005c0bf001e09d40028023091a12240158043009e032c01c80f9001500e608480391411002e00288a3113633f42c886d30142002a027c0bf000a32e4246835f0ff211543f84043800a206c33b810f19fa1b4c35480430196134c40a84c30b22002a021c35f034900ae0df8058804702fc0028023005602fc002805b06b2005c07e8dc319722ac40d4870e804702fc002804f000a2ac460e805b06c623fa007c0bf000a008c007858d01a203ac24480ab01b6057405e859d052a1b4c07e86a90085036e002803f004e04242cb8a09098e036a075c0d1004602fc002801700b603f41ac8dc313ee1c3a068c00f017e0344244848f1c4200fc43740d18046004e05f8005183a016c1b187dc801f008c05f80050012003c075801301da034407cca090aea110438e40d1888202f2009c83b023a06540098838801f00140688c1d01d632e424780f901a620cc39287290aea325c178810704262f5c36285d702d2003a068c0d11562212a011c0bf000a25ec01181670cee00fc0874023902e013c0158677021e206c009c01308b2008a055c11d032a029620380a5015503c62d3870e81db0d64220871d02ba040465240eb983a001402d801706b203f40758dc313f21c3a075c00500b60d8c0b1404f81f62ac4027805a817f002400a405b8ada016c2a585490ead01ce2d3817c808704446e1403582061e1200bc1130a9215546f54009815a00d40218009002e028c0768073019203c405f8cb9027a22da05fc17f119901ce0518c1d0cee25ec0a0817f1255005e01a8b19001300240218035002e01cc60e80c901d501ce01a8009002e19dc05f88bf00e622f205fc009006a19dc0218017017e05060e18c56817f246c2bc80be81d732e44558073115102fe0a98c570b4e070c48e4043806a050c05f80ed01461f8c4b680eb008615b40a985ab0a9e15dc32085d512cd03ae0758577136d03b63988adf0b1a374409b8e22817f050c4b68035002e02fc46f807311a902fe4b680ed017e15e43ae8125138502fe4b680ed12da054c05f814081db25cc0398978802f1654180827d0b1602ec03380ed002e05c41658197066d050e01a8b19001300d453584410b2a113422482cb06ce00220a0c5a71271036e36986d106b2050a027c363134900d601a804f01b605040028cb9183a22ea0a0c81b01b7013c01a8141000a117406d87ce828300d40278151000a33f40a086d282a300d40278151033200144058cfd0da61aa43e885c9034b115440441998366229a0a8c0350102013a09cc99706c62682040c0050102072a06dc45d036502060df800519fa) (ReplayFast.packedGroup 6 0xf400c836700ae013c2cf82c50096000400187cf0eee01145c3405f803201cc04380570b02013c0e683670b3e1d9c162805f00ce041425e8b7c803300640364001839a0004033810f169d0006000817518b900c6039844f00e6022c2c08057006102166548088806329340428030811716040d680ec810f113c0394085812e2fd2041c1c719ee18f431b86bd0c5e09bc04f40778a0e026a039c057019e01cc0508077014a028c27f863d0d5a2b7400240738162001402b80cf17d6001c039863d19261ab40858507010e020c24680dc80e7001402b80cf098a001c042881100ba022c246850700e502160028091019a0212048c00500ae033c262809109aa1ab4003808701061234586409180ae033c2838cf70105021667b808480af044c02b844f00ae191c29b8091060e099c05c888f1cb20642048c05700de14dc3238761049603444478993099a087c0e680b11a8a29da02bc537149a02f4004825b0c8e0bb402b80070022169405d8171012201bc05880b5000a2fac26380f9013902f600380e90e1a02440378005017a26f204ac487075d001e22580950896001c008806f0762112c0378005089229ac65580090196033c29385050289032e0378009000e32ac53584410022149c06785050196057c05081c70145034e1fb8008813b31bc04e4005800a225a006c005001901a60028068819f001444e40b1800a02c2065c005030503260028132818b001407940bd800a1d5205bc005129502d600283cc814f00144e740a5800a274a051c005129902860028998813b0014502409b800a1fa204ac00510d502360028800811700144be4087800a243a042c0051389020e00288e280ff00144524077800a23da03ac0051031017600288ce80ab0d740044051985e304c1148b5a809704fc347404580ea1fba019c56f1335008e13682f30c75007e0e0825d0ae602946374011800a0044442401786c20022008c44b101e008c078887f0fbe071400888870b42020400b878700461f7c43f8011110e168400f845b0012144c02987f6804f113c00440118022008a00bc87f004629240118017110e16842b980270c8203c42d54027904a03343ef4023800a221200fc0ff10dd004600b887e801f196434e801f00460154148400d8b0a235a004c80910aa213403b87d900660734004857302f21a0c2e88083010204943148c930a0e03f406682810ab202341ac8363001e00345708545002208bc1e483c518222c6c0c44011926224fc4a18937029613646e180ce801f0d8c00487d9034e111449f825d108100365fc83bf0792151c5fb822f07d62c6c49f40098fb200244a2800d001201fc0d381791396112c0c38010801b205c004c07f00120b4402e885500661f64263800f131e247c4b780270afa0034139864d0c9e1aac322862909aa035c149400f90aa131c04d817904de296438986270c9a1aec0078931138e084411683c70ba1003e42a84c7008a0844006822d0a4a0f14007404584de069c49e80510129002600487d9008a012c4a1807f1392263427f8c930ae605e403b85d08097141c42a404590aa073401981a70e320b142228367019204140c48b7c801301fc0d3885500961f640e68033010a160c38c82c50f02021c4df833115e21d9c5f78045170204b45d580091aa5011602280030fe1021e16281cd178e022c19b80870d1e024c5c0812b1755021e097876708563302042c1a710aa00cc0e68bff058a01fc3ec81cd10aa00cc5ff8e1d0d4e1acc025805d0f020214043808b86561dc42a28c03025e305c21780ca810f0cdc053876714c201ea042c7d9137e0cc45788bfb0ece07ec086809d13d9012e42a805d010e2734025894680ff1d1c0d34077834e04d422b817280df00144504069839a039a033c0eb0ee9006e0b2801a80b73884029c1c700ed011e2b9811a80871bdc2ad808a8017162c41786cb0602068c05b84b102b2268c0054027931e0bdc4bb400990aa048c00481190192111442d402380fe2ef200fc07f0be5005e0e68091004e011c48280471166007c0118b0716022b8408f80690142096c1c48581098a019c08588d30d6201bc31586411c4a08ac1408cf7041e09ac46d80bd01c2005c02d84090085011e011811f00d202840428dcb0712014c02340858046007c08f80690142096c1c48115017a372c0358445181609d41b080848143008c12d811f1356141408586b10c3a231c1048971041a019452487788047007c08f80a30a0a008c4bf8925039a009c05a88c68047009c08f80a30a0a024401186b10c820a042ad8581003e047c222844b08a6388405083af10dd02f62c080c4814702444d580a3003e28444ab81c7039a241405ac25d17f5028e08f80690123372c2c087610c8e14dc05a8cb480cf071c0488e3080af015c3b0405398261dc41c98af0803f114c00f40239c3a2a5c4ac8add120d007e2d6844b023e019c0348027088a008c7108361003e1a2c35680531c3a136c4ac40678b5a019c38c40698a2614144824067823e0b14443844500460d8401381cd07120d9c3a28c0b180e144c08180bd0f31008e443811f0f7e1dbc47d806700ca02cc03482c10e620c1c051842f004501a647d8887133a047c4ea806914e61d8429b842d084e034c27d411f800a047a050c0a1102d047e428844f110902865488a1314ea))) (q (ReplayFast.packedGroup 5 0x2b0c0158af080670014225803b11ea0014013802f058a019c01e8033007623ca019c005005e0b143ba801d004e019c01980390f9d00f60138e210002007447f8a670b42020201dc0050076007401782c50eea03fc019848f008500ee01387dc806716a42aa85531c2e0072018c01700750076002844b1022113c00e80d3101500763e88005023a113c00c8031003a1d1c0498b20803b001408e8453089e00744df80310fa200645904031800a113c018401d800a04740178453004e0414227801d01be00c63e8800d1025007600282c108a6009c082844f1aaa1dac020807900f6007405981eb0fda1f44028810103fa00ac5c2402f8a460012001c111000500ae0068b4e800f113c002c075000a001c0588081000202da002c075000e009c04680c50136000403f85a1000a014c228800c805300045304027888a01d45f5808d0002001c0028405038e136405b85d0804b1134220844b018900261cf80088033019400440118a1a0022006c5130011002e1cb8008800f032422080a680030034008800b0002163402b8007004a00643a3859f0586009c0148873005600c407f802f01ea20da018c77d0eea1e8c05487b2805f256c055826f13c100ae4fe8d270f9100a671085a5005200ac0178775121a011c472402f9c421694018802f1276278c01987ac805f09bc67b863d0d5a00bc4a9895b0f4900be56e802f0f9900c641b8aa7030a2582014ce2100520714018883710e209bc04180d90f4100c62d2802f00fa1df2017c5a5008e2104083889e805338842d28775005209bc041895b116100a641b804711b1009e00580010b1a001c3a3859f058600fc710800d0022169402b8811102e1de40178029004d00be465892913362602014c5a50052100404a85051c8500a6420892300662312012c445003300140068057000e01bc05880b5004a26f2006c4ab001600046e3806100e235fc06d400b8b16015c01880190ad20214003800b0052038c0064029808a167c0348025819e01dc002400d839a01bc05882c9014e168c574800c803300a402b85990182006401285451499009601480c100ae166400c804d05c6151c2dc802500c100a6014801d005e16ec2d885bf062606c400381cd0062015c52f81f10a8a026401e80450b3e24d404d404582920b1a01ec1cd01ca1d9c04d80bf0b3d00be0e6803100ae297c0f88029005e0c4c18085b90a8e2b84712806b0b3e2ba404d402f8b7a00bc00e82e3026e06aa018c58d061e37645ef814d01850036006805c8033056462d80f7099d0006039858101c601cc222800080072b0c0ff8b76800301cc2c08031010e017c0b6818d039a) (q (ReplayFast.packedGroup 4 0x14a4003800500321f240088817004e002c71087c11a0600c2002c527003e012c003801109ba00540108013003610b459185af161e00141a88aa1009e0e1a009c52700262c3c2d78b23084e00742a3402180f61dac014401f80a200ba00ec049005d0056026802e80270a7c0174005853600ba001c00b00060414710801d0026014c25e80048027073425e8b68800b073455c80808007000c01780670066340c2d180150ef202a43be8275000a388400f4005969e001401587790382340c2d180350025005668185a300ce097401f8021000a2d3c00a80190056275c66140219c42266c01040038006018a029c00301dd0146001806a809f000c570400588be0012026c2c30009012e2c38004808f000c421404580062102021c003107d010600187d6807b000c422403b80061dfa01cc003108d00ce00182c6804b114c002401d80060682005c44b0009000e002844f097a0014001802f039a0b14013810500660074015800b16fd0076002802f039a0b140138105003a2af45c08025169e016c3bb4003800a00bc0e682c5004e0414160801d097a00ec646873500062e040848b4f011e1dda001c005007200bc1628027020a00cc160802b0006081c6808b7a8077001401782c5004e04140198b7d0056302a01cc005005e0b1401381050066) (ReplayFast.packedGroup 3 0x7004a009c00283670012000c01381050022003400580010ee900360138017002203fc5cb800d00b203ea002c027002221cc0638025169e219402a80ae8003009c7108001001a003c016878d11460054002882a8013001c0058009008e034c0214009807a009c0228039004a00ec004804080231f4440980070016009c710800d102e045c00b880c8013003400b80190e8219c40044003804e000c3fa400f801a00c2002c1c510c60bcc002826d019a07140568637004628341f2864302d208e406a8c8b001e07f401b852e800b14a43f3801f002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22908 : (runProg 6 (evenMask 217) (s22908,get4 s22908 0) p22908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h78 h84 h90 h104 h107 h108 h116 h118 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have good : Claims4 f s22908 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4935 u14 14) u78 78) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,Z5580,Z982,Z982⟩,⟨(R u57 Z2089 57),(R Z7530 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3443⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5031 u14 14) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5775 u114 114) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R (R Z2346 u110 110) u125 125),Z3696⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5165 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1583,Z6832,Z1583,Z1583⟩,Z2665,(R (R Z3974 u14 14) u78 78)⟩,⟨⟨(R u71 Z745 71),(R (R Z5346 u90 90) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1799 107),(R Z7093 u116 116),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u121 Z3045 121),(R (R Z4739 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4955 u14 14) u78 78) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1073 u86 86) u117 117),(R Z5662 u102 102),(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨(R Z2162 u44 44),(R Z7613 u104 104),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3519⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5052 u14 14) u78 78) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1373,(R (R Z5839 u114 114) u117 117),Z1373,Z1373⟩,(R u107 Z2432 107),Z3759⟩,⟨⟨Z531,(R (R (R Z5197 u86 86) u90 90) u102 102),Z531,Z531⟩,⟨Z1606,(R (R Z6876 u104 104) u116 116),Z1606,Z1606⟩,(R Z2741 u54 54),(R (R Z4076 u14 14) u78 78)⟩,⟨⟨(R Z807 u78 78),(R Z5377 u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u108 Z1846 108),Z7176,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4777 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4981 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1146 7),(R (R Z5694 u114 114) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z7752 u28 28) u116 116),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3570⟩,⟨⟨(R u71 Z330 71),(R (R Z5076 u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1427,Z6733,Z1427,Z1427⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z3823⟩,⟨⟨(R u108 Z588 108),(R Z5250 u86 86),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u1 Z1668 1),Z6898,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2868,(R (R Z4120 u14 14) u78 78)⟩,⟨⟨Z875,(R Z5417 u90 90),Z875,Z875⟩,⟨Z1928,(R Z7338 u104 104),Z1928,Z1928⟩,(R (R Z3261 u125 125) u128 128),(R Z4864 u117 117)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5004 u14 14) u78 78) u102 102),Z141,Z141⟩,⟨(R Z1205 u56 56),(R Z5737 u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u108 Z2294 108),Z3620⟩,⟨⟨(R u71 Z366 71),(R (R Z5111 u84 84) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1490,(R Z6788 u104 104),Z1490,Z1490⟩,Z2620,Z3873⟩,⟨⟨Z705,(R (R Z5294 u86 86) u117 117),Z705,Z705⟩,⟨Z1726,(R Z7043 u28 28),Z1726,Z1726⟩,(R u121 Z2956 121),(R Z4328 u102 102)⟩,⟨⟨Z941,(R Z5515 u114 114),Z941,Z941⟩,⟨(R u7 Z1995 7),Z7490,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3355,(R (R (R Z4914 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z992 u28 28),Z5610,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u121 Z2119 121),(R Z7541 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3471⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5036 u14 14) u78 78) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1341,Z5781,Z1341,Z1341⟩,(R u62 Z2356 62),Z3710⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5171 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1588,(R (R Z6843 u28 28) u104 104),Z1588,Z1588⟩,Z2674,(R Z4006 u102 102)⟩,⟨⟨(R u71 Z751 71),(R Z5356 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,Z7107,Z1818,Z1818⟩,(R u121 Z3055 121),(R (R (R Z4745 u14 14) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4960 u14 14) u78 78) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R Z5668 u117 117),Z1088,Z1088⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R Z7695 u28 28) u116 116),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3531⟩,⟨⟨(R u7 Z316 7),(R (R Z5058 u84 84) u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1379,Z5845,Z1379,Z1379⟩,(R u107 Z2438 107),Z3776⟩,⟨⟨Z546,(R (R (R Z5202 u86 86) u90 90) u114 114),Z546,Z546⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6885,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2836,(R (R Z4083 u14 14) u78 78)⟩,⟨⟨(R u1 Z814 1),(R (R Z5391 u90 90) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1867 u104 104) u116 116),Z7203,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u62 Z3182 62),(R Z4798 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4989 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),(R Z5709 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z7777 u104 104),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3589⟩,⟨⟨Z334,(R (R Z5081 u84 84) u90 90),Z334,Z334⟩,⟨(R (R Z1442 u84 84) u90 90),Z6740,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u57 Z2518 57),Z3833⟩,⟨⟨(R u108 Z592 108),(R (R (R Z5262 u86 86) u102 102) u114 114),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u65 Z1694 65),Z6920,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2938 57),(R Z4131 u84 84)⟩,⟨⟨Z884,Z5449,Z884,Z884⟩,⟨Z1937,(R Z7444 u28 28),Z1937,Z1937⟩,Z3319,(R (R Z4890 u114 114) u117 117)⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z5008 u14 14) u78 78) u102 102) u117 117),Z163,Z163⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5746 u102 102),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,Z2304,Z3645⟩,⟨⟨(R u1 Z389 1),(R Z5128 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6796 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2651,Z3877⟩,⟨⟨(R u7 Z714 7),(R (R Z5301 u86 86) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1760 u102 102),Z7068,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u121 Z2963 121),(R Z4490 u114 114)⟩,⟨⟨Z961,Z5524,Z961,Z961⟩,⟨(R u71 Z2018 71),Z7501,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3382,(R (R (R Z4919 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,Z5627,Z1032,Z1032⟩,⟨(R u121 Z2126 121),(R Z7552 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3501⟩,⟨⟨Z266,(R (R Z5041 u14 14) u78 78),Z266,Z266⟩,⟨(R Z1362 u28 28),(R Z5819 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2401,Z3733⟩,⟨⟨Z514,(R Z5177 u84 84),Z514,Z514⟩,⟨Z1594,Z6856,Z1594,Z1594⟩,Z2681,(R (R (R Z4055 u14 14) u78 78) u86 86)⟩,⟨⟨(R Z780 u14 14),(R (R Z5365 u90 90) u102 102),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1824,Z7145,Z1824,Z1824⟩,(R u121 Z3059 121),(R (R Z4750 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4968 u14 14) u78 78) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,Z5682,Z1129,Z1129⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7733 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3547⟩,⟨⟨(R u71 Z320 71),(R (R Z5063 u84 84) u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1387,(R Z5862 u114 114),Z1387,Z1387⟩,(R u107 Z2446 107),Z3783⟩,⟨⟨Z557,(R Z5210 u86 86),Z557,Z557⟩,⟨Z1649,Z6889,Z1649,Z1649⟩,(R Z2849 u56 56),(R (R Z4096 u14 14) u78 78)⟩,⟨⟨(R u65 Z843 65),(R (R Z5397 u90 90) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R Z7273 u104 104),Z1879,Z1879⟩,(R Z3232 u64 64),Z4828⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4994 u14 14) u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5716 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R (R Z7825 u104 104) u116 116),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3606⟩,⟨⟨(R u7 Z340 7),(R (R Z5087 u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1447,(R Z6754 u28 28),Z1447,Z1447⟩,Z2576,Z3858⟩,⟨⟨Z625,(R Z5269 u86 86),Z625,Z625⟩,⟨(R u65 Z1701 65),(R Z6954 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2942 57),(R Z4170 u84 84)⟩,⟨⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R Z5458 u102 102) u114 114),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,⟨Z1977,(R Z7450 u28 28),Z1977,Z1977⟩,Z3325,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90)⟩⟩,⟨⟨⟨Z180,(R (R Z5014 u14 14) u78 78),Z180,Z180⟩,⟨(R u57 Z1245 57),(R Z5762 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2320,Z3658⟩,⟨⟨(R u65 Z424 65),(R (R Z5138 u84 84) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1557,(R Z6804 u116 116),Z1557,Z1557⟩,Z2657,Z3881⟩,⟨⟨(R u7 Z722 7),(R Z5319 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1764 u102 102) u114 114),Z7073,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,(R u62 (R u57 Z2971 57) 62),Z4624⟩,⟨⟨(R Z968 u84 84),(R (R Z5536 u102 102) u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2023 71),(R Z7510 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3388,(R (R (R Z4925 u14 14) u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1047,(R Z5656 u102 102),Z1047,Z1047⟩,⟨(R Z2157 u44 44),(R Z7578 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3509⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z5046 u14 14) u78 78) u114 114),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R Z1366 u28 28),Z5830,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R Z2426 u43 43),Z3750⟩,⟨⟨(R u107 Z523 107),(R Z5185 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1600,(R Z6864 u104 104),Z1600,Z1600⟩,(R Z2689 u56 56),(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨Z803,(R (R Z5371 u90 90) u102 102),Z803,Z803⟩,⟨Z1831,(R Z7153 u104 104),Z1831,Z1831⟩,(R (R Z3093 u28 28) u64 64),(R Z4760 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4975 u14 14) u78 78) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),(R Z5687 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2230 107),(R Z7745 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3564⟩,⟨⟨(R u71 Z325 71),(R (R Z5071 u84 84) u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1391,Z6115,Z1391,Z1391⟩,(R (R Z2475 u44 44) u64 64),Z3803⟩,⟨⟨Z580,(R (R Z5229 u86 86) u114 114),Z580,Z580⟩,⟨(R (R Z1658 u94 94) u128 128),Z6893,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u120 Z2857 120),(R (R (R Z4107 u14 14) u78 78) u117 117)⟩,⟨⟨(R u65 Z854 65),(R (R Z5406 u90 90) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1921 u102 102) u117 117),Z7320,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,Z3257,(R Z4843 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4998 u14 14) u78 78) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5730 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u108 Z2281 108),Z3613⟩,⟨⟨(R u7 Z344 7),(R Z5102 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1470 u30 30),Z6772,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2585 u54 54),Z3862⟩,⟨⟨(R Z647 u78 78),(R (R Z5288 u86 86) u117 117),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1712,(R Z6990 u116 116),Z1712,Z1712⟩,(R u57 Z2946 57),(R Z4266 u90 90)⟩,⟨⟨Z926,Z5468,Z926,Z926⟩,⟨(R u7 Z1987 7),(R Z7469 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3339,(R (R (R Z4909 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5019 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u121 Z1277 121),Z5767,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2339,Z3689⟩,⟨⟨(R u65 Z431 65),(R (R Z5147 u84 84) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1574,(R Z6813 u104 104),Z1574,Z1574⟩,(R Z2661 u116 116),Z3886⟩,⟨⟨(R u71 Z736 71),(R (R Z5334 u90 90) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1789 u43 43),Z7083,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u57 Z3022 57),(R (R (R Z4735 u14 14) u78 78) u90 90)⟩,⟨⟨Z974,Z5565,Z974,Z974⟩,⟨Z2048,(R Z7517 u104 104),Z2048,Z2048⟩,Z3425,(R (R (R Z4930 u14 14) u78 78) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4936 u14 14) u78 78) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z983,(R Z5583 u117 117),Z983,Z983⟩,⟨(R Z2105 u43 43),(R Z7537 u116 116),(R Z2105 u43 43),(R Z2105 u43 43)⟩,Z3445⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5032 u14 14) u78 78) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5777 u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R Z2347 u125 125),Z3703⟩,⟨⟨(R Z488 u78 78),(R (R Z5166 u84 84) u114 114),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1584,(R Z6837 u116 116),Z1584,Z1584⟩,Z2668,(R Z3978 u84 84)⟩,⟨⟨(R u71 Z746 71),(R (R Z5352 u90 90) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1805 107),Z7096,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u121 Z3046 121),(R (R (R Z4740 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4956 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,Z5664,Z1077,Z1077⟩,⟨(R u108 Z2177 108),(R Z7616 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3521⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5053 u14 14) u78 78) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1375,(R Z5841 u114 114),Z1375,Z1375⟩,(R u107 Z2433 107),Z3762⟩,⟨⟨(R u107 Z535 107),(R (R Z5198 u86 86) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1614,(R Z6881 u116 116),Z1614,Z1614⟩,(R Z2743 u54 54),(R (R (R Z4080 u14 14) u78 78) u102 102)⟩,⟨⟨Z809,(R (R Z5378 u90 90) u117 117),Z809,Z809⟩,⟨Z1848,(R Z7192 u28 28),Z1848,Z1848⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4778 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4984 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),(R Z5696 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z7760 u28 28) u104 104),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3572⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1430,Z6734,Z1430,Z1430⟩,Z2507,Z3824⟩,⟨⟨Z589,(R Z5253 u86 86),Z589,Z589⟩,⟨(R u1 Z1672 1),(R Z6899 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2877 u117 117),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z877,(R Z5425 u114 114),Z877,Z877⟩,⟨Z1929,Z7399,Z1929,Z1929⟩,(R Z3263 u125 125),Z4867⟩⟩,⟨⟨⟨Z158,(R (R (R Z5005 u14 14) u78 78) u102 102),Z158,Z158⟩,⟨(R Z1207 u56 56),(R (R Z5738 u102 102) u114 114),(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2295,Z3633⟩,⟨⟨(R u71 Z368 71),(R Z5113 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6791 u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2623,Z3874⟩,⟨⟨(R u7 Z707 7),(R Z5296 u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,Z7046,Z1729,Z1729⟩,(R u121 Z2957 121),Z4422⟩,⟨⟨Z942,(R Z5517 u117 117),Z942,Z942⟩,⟨(R u7 Z1996 7),(R Z7491 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3357,(R (R (R (R Z4915 u14 14) u78 78) u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R (R Z4941 u14 14) u78 78) u90 90) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z994 u28 28),(R Z5611 u114 114),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7544 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3472⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5037 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1352,(R Z5784 u117 117),Z1352,Z1352⟩,(R u62 Z2360 62),Z3712⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5172 u84 84) u114 114),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1589,(R (R Z6846 u28 28) u116 116),Z1589,Z1589⟩,Z2675,Z4022⟩,⟨⟨Z754,(R (R Z5357 u90 90) u114 114),Z754,Z754⟩,⟨Z1819,(R Z7130 u28 28),Z1819,Z1819⟩,(R u121 (R u107 Z3056 107) 121),(R (R Z4746 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4962 u14 14) u78 78) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5671,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z7713 u104 104),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3534⟩,⟨⟨(R u7 Z317 7),(R (R Z5059 u84 84) u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1381,Z5852,Z1381,Z1381⟩,(R u107 Z2439 107),Z3778⟩,⟨⟨Z547,(R (R Z5203 u86 86) u90 90),Z547,Z547⟩,⟨Z1637,Z6886,Z1637,Z1637⟩,Z2839,(R (R Z4084 u14 14) u78 78)⟩,⟨⟨(R u1 Z817 1),(R Z5392 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R Z7213 u116 116),Z1871,Z1871⟩,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),Z4821⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4990 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),(R Z5710 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z7780 u116 116),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3591⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6741,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u121 Z2547 121),Z3835⟩,⟨⟨Z593,(R (R Z5263 u86 86) u102 102),Z593,Z593⟩,⟨(R u65 Z1695 65),Z6947,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2939 57),(R Z4142 u84 84)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5450 u117 117),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1939,(R Z7445 u28 28),Z1939,Z1939⟩,Z3321,(R Z4893 u114 114)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5010 u14 14) u78 78) u102 102),Z164,Z164⟩,⟨Z1235,(R (R Z5749 u102 102) u117 117),Z1235,Z1235⟩,Z2310,Z3647⟩,⟨⟨(R u1 Z396 1),(R Z5130 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1499 u125 125),Z6798,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2652,Z3878⟩,⟨⟨(R u7 Z716 7),(R (R Z5302 u86 86) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1761 u102 102) u114 114),Z7069,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4524 u102 102)⟩,⟨⟨(R Z964 u84 84),(R Z5526 u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),(R Z7502 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3384,(R (R (R Z4920 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z4946 u14 14) u78 78) u90 90) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1038,(R Z5628 u117 117),Z1038,Z1038⟩,⟨(R u121 Z2128 121),(R (R Z7559 u104 104) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3503⟩,⟨⟨(R Z268 u14 14),(R (R (R Z5042 u14 14) u78 78) u114 114),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1363 u28 28),(R Z5826 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2404,Z3737⟩,⟨⟨(R Z515 u43 43),(R (R Z5178 u84 84) u114 114),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1595,(R Z6858 u104 104),Z1595,Z1595⟩,Z2682,(R (R (R Z4056 u14 14) u78 78) u86 86)⟩,⟨⟨Z783,(R (R Z5366 u90 90) u102 102),Z783,Z783⟩,⟨Z1825,Z7146,Z1825,Z1825⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z4751 u84 84) u86 86)⟩⟩,⟨⟨⟨Z35,(R (R Z4969 u14 14) u78 78),Z35,Z35⟩,⟨(R u7 Z1132 7),(R Z5683 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R Z7736 u28 28) u104 104),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3550⟩,⟨⟨(R u71 Z321 71),(R (R Z5065 u84 84) u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1388,(R Z5871 u117 117),Z1388,Z1388⟩,Z2451,Z3784⟩,⟨⟨Z577,(R Z5212 u86 86),Z577,Z577⟩,⟨(R (R Z1654 u94 94) u128 128),Z6890,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R Z2850 u56 56),(R (R (R Z4099 u14 14) u78 78) u114 114)⟩,⟨⟨(R u65 Z849 65),(R Z5398 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,(R Z7276 u116 116),Z1885,Z1885⟩,(R Z3233 u64 64),(R Z4832 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4995 u14 14) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5725 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z7830 u116 116),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3609⟩,⟨⟨(R u7 Z341 7),(R Z5094 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1461,Z6757,Z1461,Z1461⟩,(R Z2581 u54 54),Z3859⟩,⟨⟨Z641,(R (R Z5273 u86 86) u117 117),Z641,Z641⟩,⟨(R u65 Z1703 65),(R Z6957 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2943 57),(R Z4187 u84 84)⟩,⟨⟨Z917,(R Z5462 u102 102),Z917,Z917⟩,⟨(R u7 Z1981 7),(R (R Z7451 u28 28) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3326,(R (R (R Z4906 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z5015 u14 14) u78 78) u114 114),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u57 Z1248 57),Z5763,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2332,Z3663⟩,⟨⟨(R u65 Z427 65),(R (R Z5141 u84 84) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1560,Z6807,Z1560,Z1560⟩,Z2658,Z3882⟩,⟨⟨(R u7 Z723 7),(R (R Z5321 u90 90) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1768,Z7075,Z1768,Z1768⟩,(R u62 (R u57 Z2972 57) 62),(R Z4688 u114 114)⟩,⟨⟨Z969,Z5543,Z969,Z969⟩,⟨(R Z2024 u104 104),(R Z7512 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3390,(R (R (R (R Z4926 u14 14) u78 78) u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1049,(R (R Z5657 u102 102) u114 114),Z1049,Z1049⟩,⟨(R Z2159 u44 44),(R Z7583 u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3512⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5047 u14 14) u78 78) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1368,(R Z5833 u117 117),Z1368,Z1368⟩,(R Z2427 u43 43),Z3754⟩,⟨⟨Z525,(R (R Z5193 u86 86) u90 90),Z525,Z525⟩,⟨Z1603,Z6866,Z1603,Z1603⟩,(R Z2691 u56 56),(R (R Z4064 u14 14) u78 78)⟩,⟨⟨Z804,(R (R Z5372 u90 90) u102 102),Z804,Z804⟩,⟨Z1834,(R Z7156 u116 116),Z1834,Z1834⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4762 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4978 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),(R Z5689 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2232 107),(R (R Z7746 u28 28) u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3566⟩,⟨⟨(R u71 Z327 71),(R (R Z5072 u84 84) u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1392,(R Z6363 u28 28),Z1392,Z1392⟩,(R (R Z2477 u44 44) u64 64),Z3805⟩,⟨⟨(R u108 Z581 108),(R (R Z5231 u86 86) u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1659,Z6894,Z1659,Z1659⟩,(R u120 Z2858 120),(R (R (R Z4108 u14 14) u78 78) u117 117)⟩,⟨⟨(R u65 Z856 65),(R (R Z5407 u90 90) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1922 u102 102) u117 117),Z7332,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,(R (R Z3258 u125 125) u128 128),(R Z4845 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5000 u14 14) u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,(R Z5731 u102 102),Z1182,Z1182⟩,(R u108 Z2282 108),Z3615⟩,⟨⟨(R u71 Z361 71),(R Z5107 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1484,(R Z6783 u28 28),Z1484,Z1484⟩,(R Z2586 u54 54),Z3864⟩,⟨⟨(R Z649 u78 78),(R Z5290 u86 86),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1715,(R (R Z7029 u104 104) u116 116),Z1715,Z1715⟩,(R u57 Z2947 57),(R (R Z4292 u90 90) u114 114)⟩,⟨⟨Z935,(R Z5469 u117 117),Z935,Z935⟩,⟨(R u7 Z1990 7),(R Z7472 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3341,(R (R (R (R Z4910 u14 14) u78 78) u84 84) u102 102)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z5020 u14 14) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u121 Z1279 121),(R Z5768 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2342 u110 110) u125 125),Z3691⟩,⟨⟨Z436,(R Z5149 u84 84),Z436,Z436⟩,⟨Z1578,(R Z6816 u116 116),Z1578,Z1578⟩,(R Z2662 u116 116),Z3895⟩,⟨⟨(R u71 Z739 71),(R (R Z5336 u90 90) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1790 u43 43),Z7084,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u57 Z3029 57),(R (R Z4736 u14 14) u78 78)⟩,⟨⟨Z976,(R Z5566 u114 114),Z976,Z976⟩,⟨(R Z2053 u56 56),(R Z7520 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3427,(R (R (R (R Z4931 u14 14) u78 78) u86 86) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4937 u14 14) u78 78) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z986,(R Z5606 u102 102),Z986,Z986⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7539,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3446⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5034 u14 14) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1312 u28 28),(R Z5778 u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u62 Z2351 62),Z3707⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5167 u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1585,(R Z6840 u28 28),Z1585,Z1585⟩,Z2669,(R Z3979 u84 84)⟩,⟨⟨(R u71 Z748 71),(R Z5353 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1808 107),(R Z7102 u104 104),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u121 (R u107 Z3047 107) 121),(R (R Z4741 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4958 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,Z5665,Z1079,Z1079⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z7625 u104 104) u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3524⟩,⟨⟨(R u7 Z314 7),(R (R Z5056 u14 14) u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1376,(R Z5842 u114 114),Z1376,Z1376⟩,(R u107 Z2434 107),Z3763⟩,⟨⟨(R u107 Z538 107),(R (R Z5200 u86 86) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6883 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2744 u54 54),(R (R Z4081 u14 14) u78 78)⟩,⟨⟨(R Z810 u78 78),(R Z5381 u90 90),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u108 Z1853 108),Z7195,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4780 u86 86) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4985 u14 14) u78 78) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),(R Z5697 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3575⟩,⟨⟨(R u71 Z332 71),(R (R Z5078 u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1439,Z6735,Z1439,Z1439⟩,(R u57 Z2509 57),Z3825⟩,⟨⟨(R u108 Z590 108),(R (R Z5254 u86 86) u117 117),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u65 Z1689 65),Z6900,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 (R u118 Z2908 118) 120),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z879,Z5429,Z879,Z879⟩,⟨Z1931,(R Z7401 u28 28),Z1931,Z1931⟩,Z3317,(R Z4879 u117 117)⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z5006 u14 14) u78 78) u102 102) u114 114),Z161,Z161⟩,⟨(R u120 Z1217 120),(R (R Z5741 u102 102) u114 114),(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2300,Z3642⟩,⟨⟨(R Z386 u104 104),(R (R Z5123 u84 84) u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6793,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2632,Z3875⟩,⟨⟨(R u7 Z710 7),(R Z5297 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,Z7050,Z1735,Z1735⟩,(R u121 Z2961 121),Z4474⟩,⟨⟨Z943,(R Z5521 u102 102),Z943,Z943⟩,⟨(R u7 Z1997 7),(R Z7496 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3359,(R (R (R Z4916 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z996 u28 28),Z5612,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7547 u104 104),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3498⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1358,Z5788,Z1358,Z1358⟩,(R u62 Z2362 62),Z3713⟩,⟨⟨Z493,(R (R Z5174 u84 84) u117 117),Z493,Z493⟩,⟨Z1591,Z6849,Z1591,Z1591⟩,Z2676,(R (R (R Z4052 u14 14) u78 78) u84 84)⟩,⟨⟨Z758,(R Z5358 u90 90),Z758,Z758⟩,⟨Z1821,(R (R Z7135 u28 28) u116 116),Z1821,Z1821⟩,(R u121 Z3057 121),(R (R (R Z4747 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4964 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5680,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7716 u116 116),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3545⟩,⟨⟨(R u71 Z318 71),(R (R Z5061 u84 84) u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1384,(R Z5855 u114 114),Z1384,Z1384⟩,(R u107 Z2440 107),Z3780⟩,⟨⟨Z548,(R (R Z5206 u86 86) u90 90),Z548,Z548⟩,⟨Z1638,Z6887,Z1638,Z1638⟩,Z2840,(R (R Z4092 u14 14) u78 78)⟩,⟨⟨(R u1 Z823 1),(R Z5395 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1874,(R Z7249 u28 28),Z1874,Z1874⟩,Z3211,(R Z4822 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4991 u14 14) u78 78) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),(R Z5712 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R (R Z7810 u104 104) u116 116),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3593⟩,⟨⟨(R u7 Z338 7),(R (R Z5083 u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1445 u84 84),(R Z6743 u104 104),(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u121 Z2548 121),Z3837⟩,⟨⟨Z599,(R (R Z5266 u86 86) u102 102),Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z6949 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2940 57),(R Z4150 u84 84)⟩,⟨⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),Z5453,(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R Z1945 u54 54),(R Z7446 u28 28),(R Z1945 u54 54),(R Z1945 u54 54)⟩,Z3322,(R Z4894 u117 117)⟩⟩,⟨⟨⟨Z165,(R (R (R Z5011 u14 14) u78 78) u102 102),Z165,Z165⟩,⟨(R u57 Z1239 57),(R Z5752 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2313,Z3649⟩,⟨⟨(R u1 Z398 1),(R (R Z5132 u84 84) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,Z6799,Z1553,Z1553⟩,Z2655,Z3879⟩,⟨⟨(R u7 Z719 7),(R Z5312 u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1762 u114 114),Z7071,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4528 u102 102)⟩,⟨⟨(R Z966 u84 84),Z5527,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),Z7503,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3385,(R (R (R (R Z4921 u14 14) u78 78) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R Z5653 u102 102),Z1044,Z1044⟩,⟨Z2141,(R Z7564 u116 116),Z2141,Z2141⟩,Z3505⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R (R Z5043 u14 14) u78 78) u114 114) u117 117),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1364 u28 28),(R Z5827 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2411,Z3738⟩,⟨⟨(R Z518 u43 43),(R (R Z5181 u84 84) u114 114),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1597,(R Z6861 u116 116),Z1597,Z1597⟩,Z2686,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩,⟨⟨Z790,(R (R (R Z5367 u90 90) u102 102) u114 114),Z790,Z790⟩,⟨Z1828,(R Z7147 u104 104),Z1828,Z1828⟩,Z3071,(R (R Z4752 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4971 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),Z5685,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7741 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3551⟩,⟨⟨(R u71 Z322 71),(R (R Z5066 u84 84) u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1389,Z6029,Z1389,Z1389⟩,Z2454,Z3799⟩,⟨⟨Z578,(R (R Z5216 u86 86) u114 114),Z578,Z578⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6891 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2851,(R (R (R Z4100 u14 14) u78 78) u114 114)⟩,⟨⟨(R u65 Z851 65),(R Z5401 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z7308,Z1897,Z1897⟩,(R Z3234 u64 64),(R Z4838 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4996 u14 14) u78 78) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5726 u102 102) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u108 Z2279 108),Z3610⟩,⟨⟨(R u7 Z342 7),(R (R Z5096 u84 84) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1464,(R Z6759 u104 104),Z1464,Z1464⟩,(R Z2582 u54 54),Z3860⟩,⟨⟨Z644,(R Z5276 u86 86),Z644,Z644⟩,⟨(R u65 Z1704 65),(R Z6966 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2944 57),(R Z4248 u86 86)⟩,⟨⟨Z919,Z5465,Z919,Z919⟩,⟨(R u7 Z1984 7),(R Z7452 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3328,(R (R (R Z4907 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z189,(R (R Z5016 u14 14) u78 78),Z189,Z189⟩,⟨(R u121 Z1274 121),(R Z5764 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2334,Z3675⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5142 u84 84) u102 102) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1563,(R Z6808 u28 28),Z1563,Z1563⟩,Z2659,Z3883⟩,⟨⟨(R u7 Z725 7),(R Z5326 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1787 u43 43),(R Z7080 u116 116),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u57 Z3019 57),(R (R (R Z4733 u14 14) u78 78) u84 84)⟩,⟨⟨Z971,(R Z5545 u114 114),Z971,Z971⟩,⟨Z2035,Z7513,Z2035,Z2035⟩,Z3422,(R (R (R Z4927 u14 14) u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4953 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u86 86),(R Z5658 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2160 u44 44),(R Z7586 u116 116),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3515⟩,⟨⟨(R u7 Z305 7),(R (R Z5049 u14 14) u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1369,(R Z5834 u117 117),Z1369,Z1369⟩,(R u107 Z2428 107),Z3756⟩,⟨⟨(R u107 Z526 107),(R (R Z5194 u86 86) u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1604,(R Z6867 u116 116),Z1604,Z1604⟩,Z2735,(R (R Z4068 u14 14) u78 78)⟩,⟨⟨(R Z805 u78 78),(R Z5374 u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1837,(R Z7158 u104 104),Z1837,Z1837⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z4767 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4979 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),Z5692,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2233 107),(R Z7747 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3568⟩,⟨⟨(R u71 Z328 71),(R (R Z5073 u84 84) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1393,(R Z6395 u116 116),Z1393,Z1393⟩,(R (R Z2480 u44 44) u64 64),Z3806⟩,⟨⟨(R u108 Z582 108),(R (R Z5247 u86 86) u102 102),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u1 Z1663 1),Z6895,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 Z2859 120),(R (R Z4114 u14 14) u78 78)⟩,⟨⟨Z864,(R Z5410 u90 90),Z864,Z864⟩,⟨(R Z1923 u117 117),Z7334,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R Z3259 u125 125) u128 128),Z4848⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5001 u14 14) u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1193,(R (R Z5734 u102 102) u117 117),Z1193,Z1193⟩,(R u108 Z2283 108),Z3616⟩,⟨⟨(R u71 Z362 71),(R Z5108 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1485,Z6785,Z1485,Z1485⟩,Z2613,Z3866⟩,⟨⟨(R Z650 u78 78),(R Z5291 u86 86),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1723,Z7038,Z1723,Z1723⟩,(R u57 Z2948 57),(R Z4308 u90 90)⟩,⟨⟨Z938,(R Z5488 u114 114),Z938,Z938⟩,⟨(R u7 Z1992 7),(R (R Z7481 u104 104) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3351,(R (R (R Z4911 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z194,(R (R Z5029 u14 14) u78 78),Z194,Z194⟩,⟨(R u121 Z1280 121),Z5772,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2344 u110 110) u125 125),Z3692⟩,⟨⟨Z440,(R (R Z5151 u84 84) u114 114),Z440,Z440⟩,⟨Z1579,Z6817,Z1579,Z1579⟩,(R Z2663 u116 116),(R (R Z3898 u14 14) u78 78)⟩,⟨⟨(R u71 Z740 71),(R Z5338 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1791 u43 43),Z7087,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z3031 57),(R (R Z4737 u14 14) u78 78)⟩,⟨⟨Z977,(R (R Z5573 u114 114) u117 117),Z977,Z977⟩,⟨(R Z2055 u56 56),(R Z7525 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3428,(R (R (R Z4932 u14 14) u78 78) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z989,Z5609,Z989,Z989⟩,⟨(R u121 Z2115 121),Z7540,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3447⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5035 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5779 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u62 Z2354 62),Z3708⟩,⟨⟨(R Z490 u90 90),(R (R Z5168 u84 84) u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1586,(R Z6841 u28 28),Z1586,Z1586⟩,Z2670,Z4002⟩,⟨⟨(R u71 Z749 71),(R Z5355 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1814,(R Z7105 u116 116),Z1814,Z1814⟩,(R u121 Z3048 121),(R (R Z4743 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4959 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R Z5666 u114 114),Z1082,Z1082⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z7641 u116 116),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3530⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5057 u84 84) u86 86) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1378,(R Z5843 u117 117),Z1378,Z1378⟩,Z2437,Z3775⟩,⟨⟨Z540,(R (R Z5201 u86 86) u90 90),Z540,Z540⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6884,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2825,(R (R Z4082 u14 14) u78 78)⟩,⟨⟨Z811,(R Z5390 u90 90),Z811,Z811⟩,⟨(R u108 Z1859 108),(R Z7200 u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4793 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4987 u14 14) u78 78) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),Z5700,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R (R Z7762 u28 28) u104 104),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3579⟩,⟨⟨(R u71 Z333 71),(R (R Z5080 u84 84) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z6738 u28 28),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u57 Z2512 57),Z3830⟩,⟨⟨(R u108 Z591 108),(R Z5257 u86 86),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u65 Z1692 65),Z6918,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z4130 u84 84)⟩,⟨⟨Z882,(R Z5443 u102 102),Z882,Z882⟩,⟨Z1933,(R Z7409 u116 116),Z1933,Z1933⟩,Z3318,Z4888⟩⟩,⟨⟨⟨Z162,(R (R (R Z5007 u14 14) u78 78) u102 102),Z162,Z162⟩,⟨(R u120 Z1228 120),(R (R Z5742 u102 102) u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2302,Z3644⟩,⟨⟨Z387,(R (R Z5127 u84 84) u102 102),Z387,Z387⟩,⟨(R (R Z1497 u94 94) u125 125),Z6795,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2635,Z3876⟩,⟨⟨(R u7 Z713 7),(R (R Z5298 u86 86) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z7051 u116 116),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,(R u121 Z2962 121),Z4486⟩,⟨⟨Z958,Z5522,Z958,Z958⟩,⟨(R u71 Z2016 71),(R Z7499 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3378,(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,Z5616,Z1023,Z1023⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7550 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3500⟩,⟨⟨Z263,(R (R Z5040 u14 14) u78 78),Z263,Z263⟩,⟨Z1359,(R Z5817 u114 114),Z1359,Z1359⟩,(R u62 Z2365 62),Z3715⟩,⟨⟨Z499,(R Z5176 u84 84),Z499,Z499⟩,⟨Z1592,(R Z6854 u116 116),Z1592,Z1592⟩,Z2680,(R (R (R Z4053 u14 14) u78 78) u86 86)⟩,⟨⟨Z777,(R Z5362 u90 90),Z777,Z777⟩,⟨Z1822,(R Z7143 u116 116),Z1822,Z1822⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z4749 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4965 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5681 u114 114),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z7725 u104 104) u116 116),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3546⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5062 u84 84) u86 86) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1385,(R (R Z5859 u114 114) u117 117),Z1385,Z1385⟩,(R u107 Z2444 107),Z3782⟩,⟨⟨Z551,(R (R Z5207 u86 86) u90 90),Z551,Z551⟩,⟨Z1640,Z6888,Z1640,Z1640⟩,(R Z2848 u56 56),(R (R Z4094 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),(R Z5396 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1877,Z7265,Z1877,Z1877⟩,Z3231,Z4825⟩⟩,⟨⟨⟨Z88,(R (R Z4992 u14 14) u78 78),Z88,Z88⟩,⟨(R u71 Z1167 71),(R Z5715 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z7824 u104 104),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3594⟩,⟨⟨(R u7 Z339 7),(R (R Z5086 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6746 u116 116),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R (R Z2556 u114 114) u117 117),Z3854⟩,⟨⟨(R Z621 u14 14),(R (R Z5267 u86 86) u102 102),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1700 65),Z6950,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2941 57),(R (R Z4168 u84 84) u114 114)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5454 u102 102),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1949 u54 54),(R Z7447 u28 28),(R Z1949 u54 54),(R Z1949 u54 54)⟩,Z3323,(R (R (R (R Z4904 u14 14) u78 78) u84 84) u86 86)⟩⟩,⟨⟨⟨Z166,(R (R Z5013 u14 14) u78 78),Z166,Z166⟩,⟨(R u57 Z1242 57),Z5761,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2316,Z3651⟩,⟨⟨(R u65 Z418 65),(R Z5136 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,(R Z6801 u104 104),Z1554,Z1554⟩,Z2656,Z3880⟩,⟨⟨(R u7 Z720 7),(R Z5315 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z7072 u28 28),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R u62 (R u57 Z2970 57) 62),Z4560⟩,⟨⟨(R Z967 u84 84),(R Z5528 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),Z7506,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3386,(R (R (R Z4922 u14 14) u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,(R Z5655 u102 102),Z1046,Z1046⟩,⟨Z2154,(R Z7566 u116 116),Z2154,Z2154⟩,Z3506⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R (R Z5045 u14 14) u78 78) u114 114),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1365 u28 28),(R Z5828 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2423 u43 43),Z3739⟩,⟨⟨(R Z519 u43 43),(R (R Z5182 u84 84) u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1598,Z6863,Z1598,Z1598⟩,(R Z2687 u56 56),(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨Z801,(R (R Z5368 u90 90) u102 102),Z801,Z801⟩,⟨Z1830,(R Z7150 u116 116),Z1830,Z1830⟩,(R (R Z3092 u44 44) u64 64),(R Z4755 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4972 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1137 7),Z5686,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2226 107),(R (R Z7743 u28 28) u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3563⟩,⟨⟨(R u71 Z324 71),(R (R Z5068 u84 84) u86 86),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1390,Z6031,Z1390,Z1390⟩,Z2463,Z3801⟩,⟨⟨(R u108 Z579 108),(R Z5223 u86 86),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6892,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u120 Z2856 120),(R (R Z4103 u14 14) u78 78)⟩,⟨⟨(R u65 Z853 65),(R (R Z5403 u90 90) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1920 u102 102) u117 117),Z7309,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,Z3254,Z4841⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4997 u14 14) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5728 u102 102) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u108 Z2280 108),Z3611⟩,⟨⟨(R u7 Z343 7),(R Z5100 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1469 u30 30),(R Z6762 u116 116),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2584,Z3861⟩,⟨⟨(R Z646 u78 78),(R Z5287 u86 86),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1706,(R Z6980 u116 116),Z1706,Z1706⟩,(R u57 Z2945 57),(R Z4256 u90 90)⟩,⟨⟨Z924,(R Z5467 u114 114),Z924,Z924⟩,⟨(R u7 Z1986 7),Z7461,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3333,(R (R (R Z4908 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5017 u14 14) u78 78) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 Z1276 121),Z5766,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2336,Z3677⟩,⟨⟨(R u65 Z430 65),(R (R Z5146 u84 84) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1566,Z6811,Z1566,Z1566⟩,(R Z2660 u116 116),Z3885⟩,⟨⟨(R u71 Z733 71),(R Z5328 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,Z7082,Z1788,Z1788⟩,(R u57 Z3020 57),(R (R (R Z4734 u14 14) u78 78) u86 86)⟩,⟨⟨Z973,(R Z5562 u117 117),Z973,Z973⟩,⟨Z2041,Z7516,Z2041,Z2041⟩,Z3424,(R (R (R Z4929 u14 14) u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4954 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R Z5659 u102 102) u117 117),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z2161,(R (R Z7595 u28 28) u116 116),Z2161,Z2161⟩,Z3517⟩,⟨⟨(R u7 Z306 7),(R (R Z5050 u14 14) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1372,Z5837,Z1372,Z1372⟩,Z2430,Z3757⟩,⟨⟨(R u107 Z529 107),(R (R Z5196 u86 86) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1605,Z6868,Z1605,Z1605⟩,(R Z2740 u54 54),(R (R Z4074 u14 14) u78 78)⟩,⟨⟨(R Z806 u78 78),(R (R Z5376 u90 90) u114 114),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1844 u44 44),(R (R Z7165 u104 104) u116 116),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z4768 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4980 u14 14) u78 78) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1145 7),(R Z5693 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2241 107),(R (R Z7749 u28 28) u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3569⟩,⟨⟨(R u71 Z329 71),(R (R Z5074 u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1426,Z6713,Z1426,Z1426⟩,(R u108 Z2487 108),Z3809⟩,⟨⟨Z586,(R Z5248 u86 86),Z586,Z586⟩,⟨(R u1 Z1666 1),(R Z6896 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u120 Z2860 120),(R (R Z4116 u14 14) u78 78)⟩,⟨⟨Z873,(R Z5411 u90 90),Z873,Z873⟩,⟨Z1925,Z7337,Z1925,Z1925⟩,(R (R Z3260 u125 125) u128 128),Z4860⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5002 u14 14) u78 78) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1203,(R Z5736 u102 102),Z1203,Z1203⟩,(R u108 Z2285 108),Z3619⟩,⟨⟨(R u71 Z365 71),(R (R Z5109 u84 84) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1487,Z6786,Z1487,Z1487⟩,Z2619,Z3868⟩,⟨⟨Z651,(R (R Z5292 u86 86) u114 114),Z651,Z651⟩,⟨Z1724,Z7040,Z1724,Z1724⟩,(R u121 Z2955 121),Z4322⟩,⟨⟨Z940,(R Z5498 u114 114),Z940,Z940⟩,⟨(R u7 Z1993 7),Z7489,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3353,(R (R (R Z4913 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5030 u14 14) u78 78) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1282 u90 90),Z5773,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R (R Z2345 u110 110) u125 125),Z3694⟩,⟨⟨Z456,(R Z5156 u84 84),Z456,Z456⟩,⟨Z1580,Z6822,Z1580,Z1580⟩,(R Z2664 u116 116),Z3915⟩,⟨⟨(R u71 Z742 71),(R Z5344 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1797,(R Z7090 u104 104),Z1797,Z1797⟩,(R u57 Z3033 57),(R (R Z4738 u14 14) u78 78)⟩,⟨⟨Z980,(R Z5576 u114 114),Z980,Z980⟩,⟨Z2083,(R (R Z7529 u28 28) u116 116),Z2083,Z2083⟩,Z3430,(R (R (R (R Z4933 u14 14) u78 78) u86 86) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22908 ok22908)
