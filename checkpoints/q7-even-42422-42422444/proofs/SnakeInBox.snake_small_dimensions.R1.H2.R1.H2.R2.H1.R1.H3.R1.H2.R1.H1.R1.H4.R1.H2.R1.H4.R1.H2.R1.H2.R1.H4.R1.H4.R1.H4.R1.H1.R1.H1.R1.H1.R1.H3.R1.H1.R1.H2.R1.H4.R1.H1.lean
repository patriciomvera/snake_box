import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s24035 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3892641799) (lf 90117) (lf 90117)) (node (lf 864779649745649808) (lf 819749694074175532) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1477229061188648968) (lf 7969660049559096819724) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 1941677)) (node (node (lf 9664798854) (lf 94561892663320) (lf 9664798854) (lf 9664798854)) (node (lf 97318390292621) (lf 1117009263874179124) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 5903651740395191353366) (lf 14430134419) (lf 14430134419)) (lf 25233924214)) (node (node (lf 1204243) (lf 1144040757645852696) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 1117012562409111610) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332377) (lf 7305793448880598712356) (lf 53332287332377) (lf 53332287332377)) (lf 3178785)) (node (node (lf 85232590831888008332066826) (lf 94562832187432) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288670369) (lf 7969660047360073564168) (lf 106115288670369) (lf 106115288670369)) (lf 1585320401457315872) (lf 3359063))) (node (node (node (lf 1204363) (lf 116557561364532) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 1026915279752134700) (lf 15235113123) (lf 15235113123)) (node (lf 182524098199564) (lf 7305631306099873546252) (lf 182524098199564) (lf 182524098199564)) (lf 140203773452463)) (node (node (lf 95117487743109) (lf 100059450884120) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719399) (lf 139646433230900) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 828755799991205910) (lf 119311307415701) (lf 119311307415701)) (lf 140204310388927)) (node (node (lf 29139004497941) (lf 85766739230748) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 1144031961552699464) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 7969876236634862157862) (lf 52232909840411) (lf 52232909840411)) (lf 3195179)) (node (node (lf 2214830093) (lf 918834384642424872) (lf 2214830093) (lf 2214830093)) (node (lf 13624729795) (lf 6125039683181291503624) (lf 13624729795) (lf 13624729795)) (lf 195719848542276) (lf 3490145))) (node (node (node (lf 9463472261) (lf 117653516009483) (lf 9463472261) (lf 9463472261)) (node (lf 125355869642884) (lf 119852807700532) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 7305604288900155785236) (lf 5302214727) (lf 5302214727)) (lf 2023635)) (node (node (lf 81605370723245044590002182) (lf 7516667928) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 954863184077553718) (lf 12819226791) (lf 12819226791)) (node (lf 119311441748119) (lf 6125039693076896153626) (lf 119311441748119) (lf 119311441748119)) (lf 3227913)) (node (node (lf 47830836387863) (lf 864776894657544220) (lf 47830836387863) (lf 47830836387863)) (node (lf 483357) (lf 1026938369496318038) (lf 483357) (lf 483357)) (node (lf 14832853149) (lf 1071965575314260038) (lf 14832853149) (lf 14832853149)) (lf 3506487)) (node (node (lf 6375612447) (lf 116553870278696) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 7305658325498614562824) (lf 125908377247941) (lf 125908377247941)) (lf 16577847527) (lf 3482023))) (node (node (node (lf 1237127) (lf 85766739034136) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 125351037042740) (lf 26940786647049) (lf 26940786647049)) (node (lf 1687756) (lf 7010510426915794632724) (lf 1687756) (lf 1687756)) (lf 8523800631)) (node (node (lf 1140957193) (lf 1026937269984591896) (lf 1140957193) (lf 1140957193)) (node (lf 105564995960976) (lf 6443040826) (lf 105564995960976) (lf 105564995960976)) (node (lf 9076770979996205891734) (lf 972878685319921696) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195157)) (node (node (lf 13745439023113) (lf 7896161312436369653788) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691372703) (lf 5903588682303826657288) (lf 106115691372703) (lf 106115691372703)) (lf 105785658223678075989245982) (lf 3408201)) (node (node (lf 14966841503) (lf 125351037239336) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821732469624815622) (lf 7969849198544423469064) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16644882660) (lf 3359103)))) (node (node (node (node (lf 155659) (lf 94561892663307) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 9371765739143089799212) (lf 2617548835) (lf 2617548835)) (node (lf 12175256455500821782538) (lf 6272568601973985820684) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1957999)) (node (node (lf 221195) (lf 3892740120) (lf 221195) (lf 221195)) (node (lf 130303739125901) (lf 1035945568885194804) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 828750302432985110) (lf 1744981) (lf 1744981)) (lf 16711884985)) (node (node (lf 3422773267) (lf 85765799608348) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957927) (lf 7516979258) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 828755801064947750) (lf 66526963769417) (lf 66526963769417)) (lf 3195173)) (node (node (lf 120407060603027) (lf 3892740136) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624206496) (lf 6124994647185017716744) (lf 106115624206496) (lf 106115624206496)) (lf 6913040483) (lf 3178841))) (node (node (node (lf 1597587) (lf 125351036878859) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 100060390408244) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906480331) (lf 7969759128750899150860) (lf 15906480331) (lf 15906480331)) (lf 202317723713584)) (node (node (lf 112710479093893) (lf 1035927976698888216) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243499) (lf 100060390441014) (lf 4228243499) (lf 4228243499)) (node (lf 9002984002601856041108) (lf 7969786155846221561878) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140204243271870)) (node (node (lf 46732801187861) (lf 85768349843484) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 136347495694408) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558295504352788506) (lf 972878686393663536) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178801)) (node (node (lf 88521223348365) (lf 1144014369366392872) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 7969714090555602108424) (lf 15235375299) (lf 15235375299)) (lf 15369789637) (lf 3457381))) (node (node (node (lf 10000375941) (lf 125351036928011) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 7516667956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731143) (lf 828750302298767380) (lf 7449731143) (lf 7449731143)) (lf 1728691)) (node (node (lf 1433745) (lf 116553870278680) (lf 1433745) (lf 1433745)) (node (lf 35737416622121) (lf 9371909859828724056118) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311441649815) (lf 7969714100451206758426) (lf 119311441649815) (lf 119311441649815)) (lf 3178765)) (node (node (lf 84023517546404981246148614) (lf 981870486714007580) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 434221) (lf 9371972927815693402198) (lf 434221) (lf 434221)) (node (lf 1826911) (lf 7969885260326791331908) (lf 1826911) (lf 1826911)) (lf 3309887)) (node (node (lf 4228112407) (lf 954875276826345512) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276964839618) (lf 828759097586614280) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16577781927) (lf 3391859))) (node (node (node (lf 22541666164741) (lf 85768349646872) (lf 22541666164741) (lf 22541666164741)) (node (lf 10994520702000933650442) (lf 139646433034292) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1687696) (lf 8191102047635353419796) (lf 1687696) (lf 1687696)) (lf 17114800375)) (node (node (lf 3288473609) (lf 981902372551442456) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 136347495497786) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 828753601907441700) (lf 53332287348821) (lf 53332287348821)) (lf 3227927)) (node (node (lf 48929945346057) (lf 954848890426392604) (lf 48929945346057) (lf 48929945346057)) (node (lf 140200551833759) (lf 6493884492663606050824) (lf 140200551833759) (lf 140200551833759)) (lf 140202699612367) (lf 3195211)) (node (node (lf 53328528777241) (lf 819749693805723692) (lf 53328528777241) (lf 53328528777241)) (node (lf 127008023044291) (lf 5534689831825006821388) (lf 127008023044291) (lf 127008023044291)) (lf 16040960171) (lf 3506559)))) (node (node (node (node (lf 548883) (lf 100064886702132) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 963864884029112364) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 6051225687487578062860) (lf 120410282221763) (lf 120410282221763)) (lf 69826572574767)) (node (node (lf 1269899) (lf 117653515960344) (lf 1269899) (lf 1269899)) (node (lf 130303739076749) (lf 1026940568519524404) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522515988) (lf 6272631657866327261206) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1941725)) (node (node (lf 14161191059) (lf 1144000075715117084) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 1144019866924875840) (lf 101717107859607) (lf 101717107859607)) (node (lf 103971162662587912732344344) (lf 855785095410728998) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3227943)) (node (node (lf 981870491076804746) (lf 117653515960360) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033730115) (lf 7231799291609604079624) (lf 5033730115) (lf 5033730115)) (lf 15369789603) (lf 3162463))) (node (node (node (lf 872488965) (lf 136347495333899) (lf 872488965) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 1026920777309929524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906480325) (lf 6124994653782087483412) (lf 15906480325) (lf 15906480325)) (lf 811091)) (node (node (lf 7527046280383705464964) (lf 4832313368) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 954863182198407222) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 972878684648833046) (lf 52232775721031) (lf 52232775721031)) (lf 3318163)) (node (node (lf 117108525670533) (lf 1116978477548339228) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261814) (lf 112157703012428) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 8191246178216592326704) (lf 122610245001371) (lf 122610245001371)) (lf 3309873)) (node (node (lf 990879889489084564) (lf 117653516009512) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55530505183301) (lf 828752500516749320) (lf 55530505183301) (lf 55530505183301)) (lf 9003074083391570215076) (lf 3457383))) (node (node (node (lf 13221666949) (lf 136347495383051) (lf 13221666949) (lf 13221666949)) (node (lf 819750800901554310) (lf 963875879145439284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1827023) (lf 6125057704176870785044) (lf 1827023) (lf 1827023)) (lf 2007253)) (node (node (lf 1695883) (lf 136347495497752) (lf 1695883) (lf 1695883)) (node (lf 62126769446953) (lf 963875879145439290) (lf 62126769446953) (lf 62126769446953)) (node (lf 118211661586583) (lf 7969732114849716273178) (lf 118211661586583) (lf 118211661586583)) (lf 3293453)) (node (node (lf 118209782145171) (lf 918820090991411228) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356244535) (lf 9371972930014716657754) (lf 35738356244535) (lf 35738356244535)) (lf 69825498701903) (lf 3227973)) (node (node (lf 10805829783) (lf 981901273039798312) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172895966150788) (lf 855785093397463048) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 135805726941383) (lf 3408249))) (node (node (node (lf 79790579942186610048679940) (lf 1144000075715018776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 112157702848564) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 855785094202769428) (lf 6107603027) (lf 6107603027)) (lf 17114783975)) (node (node (lf 11879456909) (lf 1117010363385823256) (lf 11879456909) (lf 11879456909)) (node (lf 100067571941522) (lf 963886874261880890) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287348809) (lf 7010528450110397169700) (lf 53332287348809) (lf 53332287348809)) (lf 3408153)) (node (node (lf 48930482233353) (lf 8486484144393913319452) (lf 48930482233353) (lf 48930482233353)) (node (lf 9371810785588483047582) (lf 6051198663690790535176) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1144036915530088654) (lf 3391821)) (node (node (lf 87045020344130017658339344) (lf 954857684640104492) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035945575395639430) (lf 6124985642184786214924) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15235375275) (lf 85765396856843)))) (node (node (node (node (lf 1204357) (lf 4832264203) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 1035922479140782124) (lf 11476983971) (lf 11476983971)) (node (lf 8043708269824413548682) (lf 7969687071156861091852) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040911055)) (node (node (lf 80999653353768227677749252) (lf 126450682724376) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 1144034160575987764) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330785989) (lf 6494001593950499291158) (lf 121510330785989) (lf 121510330785989)) (lf 1720444884563640414)) (node (node (lf 12013756563) (lf 8412490002516081475612) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 1117009263874179144) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354006221012) (lf 972878685722574886) (lf 136354006221012) (lf 136354006221012)) (lf 3408169)) (node (node (lf 18143888236557) (lf 126450682724392) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 6125012661583527231496) (lf 13356277955) (lf 13356277955)) (lf 1859779) (lf 3342687))) (node (node (node (lf 1409392645) (lf 100064886734902) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642914) (lf 105557411708980) (lf 125355869642914) (lf 125355869642914)) (node (lf 121509793800333) (lf 7969669061156398088212) (lf 121509793800333) (lf 121509793800333)) (lf 2023669)) (node (node (lf 647185) (lf 119852807700504) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 7896125297933001785398) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 7969876227838769135638) (lf 52232641372183) (lf 52232641372183)) (lf 3514795)) (node (node (lf 116558232961156) (lf 819740900531290140) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576050203) (lf 1117009263874277460) (lf 34638576050203) (lf 34638576050203)) (node (lf 990912328639266970) (lf 972885284000301124) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522869)) (node (node (lf 1302559) (lf 139646432919592) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 7969732104954111623176) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13208400238163494748198) (lf 3375473))) (node (node (node (lf 188423) (lf 774704900767711256) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 116553870278708) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 7969732111551181389844) (lf 16040714443) (lf 16040714443)) (lf 8121147479)) (node (node (lf 1695903) (lf 1144026463994478616) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 112155286896698) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804116066455) (lf 7969732118148251156512) (lf 135804116066455) (lf 135804116066455)) (lf 3244303)) (node (node (lf 963870385950048390) (lf 1026906483658915868) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96111964126363120197550110) (lf 1103463281961631756) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 69825364418639) (lf 3227975)) (node (node (lf 12819095707) (lf 1144030862041055272) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 972878683709308936) (lf 56630687899719) (lf 56630687899719)) (lf 16711999717) (lf 3506553))) (node (node (node (lf 79791760605869320014209030) (lf 4832165912) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055082509) (lf 116554675683380) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 7969849205141493235732) (lf 14295916739) (lf 14295916739)) (lf 16577781943)) (node (node (lf 1187977) (lf 126450683084824) (lf 1187977) (lf 1187977)) (node (lf 34638307680295) (lf 1035945568885194810) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106505241) (lf 7305703376888051138596) (lf 48934106505241) (lf 48934106505241)) (lf 3244315)) (node (node (lf 1269787) (lf 9371972895929856196636) (lf 1269787) (lf 1269787)) (node (lf 4362477601) (lf 7010429355525432049672) (lf 4362477601) (lf 4362477601)) (lf 1144036915261587614) (lf 3424597)) (node (node (lf 106113677910173) (lf 1026915279751774252) (lf 106113677910173) (lf 106113677910173)) (node (lf 40136939708425) (lf 7010429357724455305228) (lf 40136939708425) (lf 40136939708425)) (lf 129757540335786) (lf 3489988615))))) (node (node (node (node (node (lf 155653) (lf 3892641803) (lf 155653) (lf 155653)) (node (lf 105563922088080) (lf 7822239236948668891180) (lf 105563922088080) (lf 105563922088080)) (node (lf 1663051) (lf 8191020978444014092300) (lf 1663051) (lf 1663051)) (lf 15906676941)) (node (node (lf 9664798852) (lf 954857684640038936) (lf 9664798852) (lf 9664798852)) (node (lf 130304007577771) (lf 1144030862041055284) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698569923) (lf 7010456384819777716246) (lf 14698569923) (lf 14698569923)) (lf 206716307161176)) (node (node (lf 1543675923) (lf 774704900767809564) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 1144034160575987770) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426865737) (lf 7969876235535350530084) (lf 66526426865737) (lf 66526426865737)) (lf 3211553)) (node (node (lf 85232590957989897477251082) (lf 94564442800168) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 869299194036617376) (lf 8191020976244990836744) (lf 869299194036617376) (lf 869299194036617376)) (lf 1585320401457315872) (lf 3424599))) (node (node (node (lf 1335435) (lf 117653515960331) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 1035922479141093420) (lf 1351717) (lf 1351717)) (node (lf 182524098150412) (lf 7969714092754625363980) (lf 182524098150412) (lf 182524098150412)) (lf 1144045712428351662)) (node (node (lf 95118293082253) (lf 954863182198259736) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 1144039658134208564) (lf 4228259887) (lf 4228259887)) (node (lf 121510330671253) (lf 7969759134248457289750) (lf 121510330671253) (lf 121510330671253)) (lf 140204310257855)) (node (node (lf 46731190542357) (lf 954848888547082268) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 119853210615880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275530) (lf 7969885243834116915238) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309867)) (node (node (lf 88521223397525) (lf 954863182198259752) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 6493974564656153624584) (lf 14161600707) (lf 14161600707)) (lf 195719848542244) (lf 3514795))) (node (node (node (lf 10000343173) (lf 119852807700487) (lf 10000343173) (lf 10000343173)) (node (lf 56627600613411) (lf 6442926132) (lf 56627600613411) (lf 56627600613411)) (node (lf 6375989323) (lf 7969687075554907602964) (lf 6375989323) (lf 6375989323)) (lf 2023603)) (node (node (lf 1187979) (lf 136347495383064) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 9371900852629469298742) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881991) (lf 7010483408616565243930) (lf 122610110881991) (lf 122610110881991)) (lf 3260681)) (node (node (lf 47832447000599) (lf 85766739279900) (lf 47832447000599) (lf 47832447000599)) (node (lf 532533) (lf 1035945568885276758) (lf 532533) (lf 532533)) (node (lf 14832804045) (lf 999917876880851032) (lf 14832804045) (lf 14832804045)) (lf 3211583)) (node (node (lf 2080595991) (lf 6443040808) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 7969741112153366380552) (lf 117111747289221) (lf 117111747289221)) (lf 16040911047) (lf 3506545))) (node (node (node (lf 1368199) (lf 954848888546885656) (lf 1368199) (lf 1368199)) (node (lf 1333088032240467976) (lf 126450682888244) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13826097296) (lf 7231871355800711905300) (lf 13826097296) (lf 13826097296)) (lf 7986798679)) (node (node (lf 2214731789) (lf 1035944469373550616) (lf 2214731789) (lf 2214731789)) (node (lf 105564995944592) (lf 125351037042746) (lf 105564995944592) (lf 105564995944592)) (node (lf 9076798002144061472918) (lf 7969885240535582031904) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227925)) (node (node (lf 48929945346069) (lf 8043735265026314502172) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200686117047) (lf 6051162634893771505672) (lf 140200686117047) (lf 140200686117047)) (lf 122610245099727) (lf 3457353)) (node (node (lf 1318945) (lf 126450683084840) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 7969876220142187741192) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2031846) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 94567328596012) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 864785690750566444) (lf 2885984291) (lf 2885984291)) (node (lf 12175256455500754599946) (lf 6493929530858903093260) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 69826572574823)) (node (node (lf 352267) (lf 4832264216) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 117655261069364) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734814781461) (lf 7010483406417541988374) (lf 46734814781461) (lf 46734814781461)) (lf 1121531563521802424)) (node (node (lf 10134659219) (lf 954848888546983964) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 136347495694394) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287234073) (lf 828759099599880230) (lf 53332287234073) (lf 53332287234073)) (lf 3227941)) (node (node (lf 711654513434574986) (lf 4832264232) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115221553312) (lf 6493929528659879837704) (lf 106115221553312) (lf 106115221553312)) (lf 15504023779) (lf 3359067))) (node (node (node (lf 1597603) (lf 125353654517812) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 954863182198259764) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758980237) (lf 7969786150348663422988) (lf 13758980237) (lf 13758980237)) (lf 24696987696)) (node (node (lf 112711552966797) (lf 100063074762776) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 100062001053750) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 8191147084731138834454) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204243140798)) (node (node (lf 83417800140907063963435012) (lf 1026906483658752028) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 139646433230920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 7305793455477668479024) (lf 121510733373595) (lf 121510733373595)) (lf 3211569)) (node (node (lf 121506840682645) (lf 4832313384) (lf 121506840682645) (lf 121506840682645)) (node (lf 8338874188302428700867) (lf 6125057697579801018376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15369789605) (lf 3506533))) (node (node (node (lf 11074117765) (lf 126450682773515) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 136347495383092) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449862223) (lf 7231844334202947633172) (lf 7449862223) (lf 7449862223)) (lf 1108019663920054450)) (node (node (lf 1695889) (lf 117653516124184) (lf 1695889) (lf 1695889)) (node (lf 62125695688745) (lf 1144014369366736950) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804250415255) (lf 6125057707475405668378) (lf 135804250415255) (lf 135804250415255)) (lf 3195149)) (node (node (lf 84023517546408279848181766) (lf 85768349892636) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 434205) (lf 9371981935014948159574) (lf 434205) (lf 434205)) (node (lf 53332690034775) (lf 8191327254005001420868) (lf 53332690034775) (lf 53332690034775)) (lf 3350935)) (node (node (lf 6375596055) (lf 1026932871938015272) (lf 6375596055) (lf 6375596055)) (node (lf 954875284410613892) (lf 7010555456314998652936) (lf 954875284410613892) (lf 954875284410613892)) (lf 15503777959) (lf 3506547))) (node (node (node (lf 22541666230281) (lf 1026906483658555416) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745468587) (lf 954875276826345524) (lf 11745468587) (lf 11745468587)) (node (lf 1671312) (lf 6494019607249497178132) (lf 1671312) (lf 1671312)) (lf 16712130791)) (node (node (lf 3288604689) (lf 117654187327512) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 139646433034298) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603593) (lf 7010510435711887654948) (lf 48934106603593) (lf 48934106603593)) (lf 3277079)) (node (node (lf 18143619751945) (lf 8043744272225569259548) (lf 18143619751945) (lf 18143619751945)) (node (lf 864796144030826654) (lf 5534689829625983565832) (lf 864796144030826654) (lf 864796144030826654)) (lf 140202699612319) (lf 3244363)) (node (node (lf 53328528777233) (lf 94561892728876) (lf 53328528777233) (lf 53328528777233)) (node (lf 127008023109831) (lf 5682263784414951669772) (lf 127008023109831) (lf 127008023109831)) (lf 16040878283) (lf 3892510727)))) (node (node (node (node (lf 548899) (lf 3892740107) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 981879282807029804) (lf 11476967587) (lf 11476967587)) (node (lf 13758980291) (lf 6125012663782550487052) (lf 13758980291) (lf 13758980291)) (lf 110621361578709332299202606)) (node (node (lf 1400971) (lf 119852807651352) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 1035947767908483124) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531270608053633044) (lf 6493992586751244533782) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16376496348)) (node (node (lf 10403111059) (lf 774704901304713244) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 963886874261880904) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043093) (lf 882806693175001126) (lf 136903762043093) (lf 136903762043093)) (lf 3260711)) (node (node (lf 981871590588432522) (lf 119852807651368) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033746499) (lf 7969669054559328321544) (lf 5033746499) (lf 5033746499)) (lf 1892579) (lf 3211615))) (node (node (node (lf 1409359877) (lf 139646432870411) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 1035927976698888244) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758931085) (lf 6493929535256949604372) (lf 13758931085) (lf 13758931085)) (lf 811059)) (node (node (lf 7527046286980775231620) (lf 112155286781976) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 963870381587365942) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 999900282413105174) (lf 52232775720983) (lf 52232775720983)) (lf 3350935)) (node (node (lf 85771907383428) (lf 819740898920677404) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644513974) (lf 963886874932985940) (lf 16644513974) (lf 16644513974)) (node (lf 999920078253867210) (lf 8191327243009885143088) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391797)) (node (node (lf 990879889489084556) (lf 119852807700520) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 42336097181701) (lf 7010501413119470108680) (lf 42336097181701) (lf 42336097181701)) (lf 1892455) (lf 3260783))) (node (node (node (lf 13221798021) (lf 139646432919563) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 981890277923356724) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1958095) (lf 6272631656766815633428) (lf 1958095) (lf 1958095)) (lf 2023543)) (node (node (lf 1433735) (lf 954875276826345496) (lf 1433735) (lf 1433735)) (node (lf 62125695639569) (lf 981890277923356730) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804653068487) (lf 828753601236353050) (lf 135804653068487) (lf 135804653068487)) (lf 3326221)) (node (node (lf 118209782210711) (lf 954848888547246108) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823350956091) (lf 9371981937213971415130) (lf 69823350956091) (lf 69823350956091)) (lf 69825498701855) (lf 3342661)) (node (node (lf 12819112095) (lf 116554675683368) (lf 12819112095) (lf 12819112095)) (node (lf 1026937276964839556) (lf 882806691161735176) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 131407143297191) (lf 3424633))) (node (node (node (lf 79791760533807327459983364) (lf 94560953106456) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 1144026463994478644) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 891813891221798932) (lf 6107619411) (lf 6107619411)) (lf 17114783959)) (node (node (lf 1187981) (lf 1144031961552699416) (lf 1187981) (lf 1187981)) (node (lf 3557072917) (lf 116554675683386) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769431) (lf 7969759141945038684196) (lf 66526963769431) (lf 66526963769431)) (lf 3522841)) (node (node (lf 10330573015638421454868) (lf 1026906483659112476) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1144019320927797406) (lf 6124985639985762959368) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1004422578034032798) (lf 3457357)) (node (node (lf 87046200935750735069642768) (lf 963864884029063212) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1035945575865442438) (lf 6272559594774731063308) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 130857723248842) (lf 85771235524636)))) (node (node (node (node (lf 1335429) (lf 9328721972) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 1116987273641410604) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 6051252709085342334988) (lf 1679437) (lf 1679437)) (lf 16040911023)) (node (node (lf 81000833945388945089052676) (lf 7516618776) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 125351037239348) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 117112149942421) (lf 828753600967917590) (lf 117112149942421) (lf 117112149942421)) (lf 1720444884563640382)) (node (node (lf 14161240211) (lf 819740897712701468) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 981902372551442504) (lf 105015642742935) (lf 105015642742935)) (node (lf 16644776150) (lf 999900283486847014) (lf 16644776150) (lf 16644776150)) (lf 3457321)) (node (node (lf 15944730714125) (lf 7516618792) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 6493947543058389352456) (lf 13624713411) (lf 13624713411)) (lf 1859747) (lf 3375457))) (node (node (node (lf 2483134469) (lf 105557411708939) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284114751620) (lf 4832313396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886822541) (lf 6051225691885624573972) (lf 130305886822541) (lf 130305886822541)) (lf 2007267)) (node (node (lf 253963) (lf 6442926104) (lf 253963) (lf 253963)) (node (lf 11745452199) (lf 9371864823832450269238) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 7969885235038023893014) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3383707)) (node (node (lf 954848892909928580) (lf 8486322014807327686684) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532539) (lf 9371981933915436531796) (lf 532539) (lf 532539)) (node (lf 999919527894007962) (lf 999906881764573252) (lf 999919527894007962) (lf 999919527894007962)) (lf 3408183)) (node (node (lf 2214846491) (lf 963875879145439272) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115941660810297348) (lf 828753600028393480) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040911075) (lf 3408241))) (node (node (node (lf 319495) (lf 85765396856856) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 117653516124212) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972615) (lf 8191093040436098662420) (lf 14966972615) (lf 14966972615)) (lf 8121147447)) (node (node (lf 1695919) (lf 963886874261880856) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 116553870278714) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076798002144061571270) (lf 6494001599448057430048) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260687)) (node (node (lf 963870386419851398) (lf 1144000075715379228) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 96114251527134608588390430) (lf 134702523793446) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 105784551419033653416149022) (lf 3260743)) (node (node (lf 14966579355) (lf 981902372551442472) (lf 14966579355) (lf 14966579355)) (node (lf 56630687883331) (lf 999900281473581064) (lf 56630687883331) (lf 56630687883331)) (lf 16644882660) (lf 3187075))) (node (node (node (lf 79174032212100) (lf 116553870016536) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288702989) (lf 1026937269984591924) (lf 3288702989) (lf 3288702989)) (node (lf 14295916691) (lf 7969876226739257507860) (lf 14295916691) (lf 14295916691)) (lf 16577650871)) (node (node (lf 11879587985) (lf 136347495694360) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 119853210615866) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 7969786163542802956324) (lf 66526426882073) (lf 66526426882073)) (lf 3277083)) (node (node (lf 50029859676187) (lf 94561490010152) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115691389105) (lf 7231790284410349322248) (lf 106115691389105) (lf 106115691389105)) (lf 9371950412022486253726) (lf 3473749)) (node (node (lf 106113677893777) (lf 1035922479140732972) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933166964745) (lf 7231790286609372577804) (lf 48933166964745) (lf 48933166964745)) (lf 130857051963562) (lf 3489988619))))) (node (node (node (node (node (lf 286725) (lf 94561490010123) (lf 286725) (lf 286725)) (node (lf 105563922071696) (lf 7896026213243641315372) (lf 105563922071696) (lf 105563922071696)) (node (lf 99739700883462732043010058) (lf 8781316788803793485836) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906676909)) (node (node (lf 1138699) (lf 1026915279751708696) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 981902372551442484) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 7969687076654419230742) (lf 14698569875) (lf 14698569875)) (lf 25233924184)) (node (node (lf 1812111379) (lf 85765396955164) (lf 1812111379) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 125351037239354) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48933972287513) (lf 7969885242734605287460) (lf 48933972287513) (lf 48933972287513)) (lf 3244321)) (node (node (lf 85232590957989897410068490) (lf 1144008871808172072) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115624272048) (lf 5903633718300100444168) (lf 106115624272048) (lf 106115624272048)) (lf 193520556769312) (lf 3490135))) (node (node (node (lf 1597579) (lf 117657073008692) (lf 1597579) (lf 1597579)) (node (lf 29139809902627) (lf 9371972904725949218860) (lf 29139809902627) (lf 29139809902627)) (node (lf 13758980293) (lf 7969732107153134878732) (lf 13758980293) (lf 13758980293)) (lf 24696987758)) (node (node (lf 112710479126669) (lf 963870381587218456) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 1144040757645852724) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406084) (lf 828759098526138390) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140203773386943)) (node (node (lf 29138736029701) (lf 963856087936040988) (lf 29138736029701) (lf 29138736029701)) (node (lf 9076653869361651925142) (lf 1144034160575987784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275482) (lf 8191327237512327004198) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391789)) (node (node (lf 88521223397517) (lf 1026920777309929512) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 828750301493461000) (lf 15235342531) (lf 15235342531)) (lf 1603336999258325028) (lf 3391845))) (node (node (node (lf 11074084997) (lf 119852807700491) (lf 11074084997) (lf 11074084997)) (node (lf 56628540153895) (lf 125351036928052) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731147) (lf 6051252713483388846100) (lf 7449731147) (lf 7449731147)) (lf 1859795)) (node (node (lf 1187975) (lf 139646432919576) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 8043744286519220420662) (lf 16040583343) (lf 16040583343)) (node (lf 122610110881943) (lf 7231844337501482516506) (lf 122610110881943) (lf 122610110881943)) (lf 3293449)) (node (node (lf 84022336846697872777953286) (lf 954848888547131420) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 532525) (lf 1117010363385905238) (lf 532525) (lf 532525)) (node (lf 14832803997) (lf 1071975470918910040) (lf 14832803997) (lf 14832803997)) (lf 3244351)) (node (node (lf 4228112411) (lf 125351037042728) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 6494019600652427411464) (lf 125907840311429) (lf 125907840311429)) (lf 16040911015) (lf 3539313))) (node (node (node (lf 1630343) (lf 963856087935844376) (lf 1630343) (lf 1630343)) (node (lf 1333091880732491784) (lf 7516782644) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13826097296) (lf 7305658332095684329492) (lf 13826097296) (lf 13826097296)) (lf 7986798647)) (node (node (lf 3288473613) (lf 116555749425176) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 126450682888250) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 8191327234213792120864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162391)) (node (node (lf 18143619768329) (lf 8412670146501176623132) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200686117039) (lf 6124949611188743929864) (lf 140200686117039) (lf 140200686117039)) (lf 140202699612375) (lf 3490121)) (node (node (lf 35736342749213) (lf 1144039658134208552) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217821735768159698950) (lf 7969885227341442498568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2031844) (lf 3408255)))) (node (node (node (node (lf 548875) (lf 1026915279751708683) (lf 548875) (lf 548875)) (node (lf 6644080675) (lf 94562832302124) (lf 6644080675) (lf 6644080675)) (node (lf 120410416455883) (lf 828744804203675660) (lf 120410416455883) (lf 120410416455883)) (lf 62129856897071)) (node (node (lf 614411) (lf 112155286732824) (lf 614411) (lf 614411)) (node (lf 130304007577765) (lf 1144031961552699444) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933972254741) (lf 7969714098252183502870) (lf 48933972254741) (lf 48933972254741)) (lf 2007277)) (node (node (lf 10403094675) (lf 85768349745180) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 139646433230906) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769369) (lf 7305703377987562766374) (lf 66526963769369) (lf 66526963769369)) (lf 3162407)) (node (node (lf 8043492070650799079562) (lf 112155286732840) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1597507) (lf 828744803935240200) (lf 1597507) (lf 1597507)) (lf 1876195) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 126450682724363) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 963870381587218484) (lf 55528894341157) (lf 55528894341157)) (node (lf 130305886871749) (lf 8191327223218675843084) (lf 130305886871749) (lf 130305886871749)) (lf 974947)) (node (node (lf 6346382602072256233604) (lf 1144014369366392856) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 100063074795574) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834291348) (lf 855785094336987158) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3187075)) (node (node (lf 83418980732527781374738436) (lf 1035913683047710748) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136902151184567) (lf 1144040757645852744) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066955) (lf 7969876242132420296752) (lf 122610245066955) (lf 122610245066955)) (lf 3244337)) (node (node (lf 121506840682637) (lf 112155286781992) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 6272631650169745866760) (lf 1613893) (lf 1613893)) (lf 15906676901) (lf 3408231))) (node (node (node (lf 13221601413) (lf 7516667915) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 139646432919604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695947) (lf 7305631310497920057364) (lf 1695947) (lf 1695947)) (lf 2040053)) (node (node (lf 1302667) (lf 6443040792) (lf 1302667) (lf 1302667)) (node (lf 35737416605737) (lf 9371972910223507357750) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976631495) (lf 6272631660065350516762) (lf 122609976631495) (lf 122609976631495)) (lf 3244301)) (node (node (lf 84023517546408279781031942) (lf 85769423634460) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 368669) (lf 1026940568519573594) (lf 368669) (lf 368669)) (lf 69825498701915) (lf 3547567)) (node (node (lf 6375858207) (lf 1035940071326973992) (lf 6375858207) (lf 6375858207)) (node (lf 1026932878448541828) (lf 7305703361494888349704) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 131407143526599) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 1035913683047514136) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234467) (lf 963882476215304244) (lf 11611234467) (lf 11611234467)) (node (lf 1728595) (lf 7969759133148945661972) (lf 1728595) (lf 1728595)) (lf 16712130775)) (node (node (lf 9731940489) (lf 1035945568885194776) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 981896874993221690) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 7305658340891777351716) (lf 66526426882133) (lf 66526426882133)) (lf 3293463)) (node (node (lf 48930482233365) (lf 8486466129995403804700) (lf 48930482233365) (lf 48930482233365)) (node (lf 1144019871287656622) (lf 5682263782215928414216) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 140202699579599) (lf 3293515)) (node (node (lf 53328528744465) (lf 864785690750517292) (lf 53328528744465) (lf 53328528744465)) (node (lf 963883583311200390) (lf 5903624713299868942348) (lf 963883583311200390) (lf 963883583311200390)) (lf 16040878251) (lf 3892510731)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328607284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 94564442914860) (lf 12013838499) (lf 12013838499)) (node (lf 14698520779) (lf 7231817308207136849932) (lf 14698520779) (lf 14698520779)) (lf 13503584176538181550126)) (node (node (lf 1663115) (lf 6442876952) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907620) (lf 119854284357684) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531272257522401300) (lf 7969732112650693017622) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2089087)) (node (node (lf 12013723795) (lf 774704901707366428) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 116554675683400) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354006221012) (lf 891813892429758502) (lf 136354006221012) (lf 136354006221012)) (lf 3309863)) (node (node (lf 1286173) (lf 6442876968) (lf 1286173) (lf 1286173)) (node (lf 5570617411) (lf 5903651732698609958920) (lf 5570617411) (lf 5570617411)) (lf 15504007363) (lf 3277151))) (node (node (node (lf 2483101701) (lf 139647305891892) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 100063074762804) (lf 125905692565637) (lf 125905692565637)) (node (lf 14832738445) (lf 828744804740546580) (lf 14832738445) (lf 14832738445)) (lf 679987)) (node (node (lf 253969) (lf 116553870163992) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 100062001168438) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 1071957876451164182) (lf 48934106488855) (lf 48934106488855)) (lf 3449251)) (node (node (lf 954848892909928580) (lf 7822239228152575868956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 8486466160781729382484) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867162) (lf 972881985465417790) (lf 999920078253867162) (lf 999920078253867162)) (lf 3473717)) (node (node (lf 990878240020267148) (lf 6442926120) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 7231862342004387381256) (lf 55531042054213) (lf 55531042054213)) (lf 61029808136231) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 1144031961552699403) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 1026926274868150324) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 6493992585651732906004) (lf 13893198023) (lf 13893198023)) (lf 8523817079)) (node (node (lf 1695879) (lf 1026932871938015256) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 105559559241786) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122609976533143) (lf 6125057710773940551712) (lf 122609976533143) (lf 122609976533143)) (lf 3162383)) (node (node (lf 819742003734659206) (lf 981870486714122268) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956087) (lf 1144039658134208608) (lf 69823350956087) (lf 69823350956087)) (lf 52232909938767) (lf 3162439)) (node (node (lf 14966595743) (lf 1026937269984591912) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 891813890416492552) (lf 1630279) (lf 1630279)) (lf 135805189808295) (lf 3449251))) (node (node (node (lf 79791760605864921497911300) (lf 3489988632) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 963886874261880884) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 972878684514615316) (lf 14430150867) (lf 14430150867)) (lf 17114783927)) (node (node (lf 10805715081) (lf 119853210615832) (lf 10805715081) (lf 10805715081)) (node (lf 1387137825643986964) (lf 981902372551442490) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348761) (lf 828759099465662500) (lf 53332287348761) (lf 53332287348761)) (lf 3162395)) (node (node (lf 10330573011789929414664) (lf 1035913683048071196) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581121) (lf 6493920521460625080328) (lf 1581121) (lf 1581121)) (lf 1144036915530088606) (lf 3375445)) (node (node (lf 87046201075363972919820304) (lf 981879282806980652) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8486466157489704943750) (lf 6493920523659648335884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 130857723248810) (lf 85765799510027)))) (node (node (node (node (lf 1597573) (lf 112155286732811) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 1144008871808286764) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 6125039685380314759180) (lf 42336231399437) (lf 42336231399437)) (lf 17114718415)) (node (node (lf 81000834017446539126980612) (lf 136347495333912) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 7516979252) (lf 1433647) (lf 1433647)) (node (lf 121510599237829) (lf 7969741119849947774998) (lf 121510599237829) (lf 121510599237829)) (lf 1720444884563509310)) (node (node (lf 7748434236364146507923) (lf 85765799706652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 117654187327560) (lf 135802505322663) (lf 135802505322663)) (node (lf 16644776148) (lf 1071957877524906022) (lf 16644776148) (lf 16644776148)) (lf 3522857)) (node (node (lf 18143888187405) (lf 139646432870440) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 828747002958528520) (lf 14161584323) (lf 14161584323)) (lf 1876069) (lf 3408225))) (node (node (node (lf 4630618117) (lf 112155286781963) (lf 4630618117) (lf 4630618117)) (node (lf 125355399856260) (lf 116553870164020) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854107422429315212) (lf 6125012668180596998164) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007251)) (node (node (lf 647199) (lf 125351036928024) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 7896161326730020814902) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215052822) (lf 8191327228716233981974) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3178761)) (node (node (lf 116558702747780) (lf 819740901605031964) (lf 116558702747780) (lf 116558702747780)) (node (lf 483381) (lf 8412697199984778100822) (lf 483381) (lf 483381)) (node (lf 14832853205) (lf 1071964475802632260) (lf 14832853205) (lf 14832853205)) (lf 3424567)) (node (node (lf 2214846487) (lf 981890277923356712) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 7010510420318724866056) (lf 117111747289283) (lf 117111747289283)) (lf 15504007367) (lf 3441009))) (node (node (node (lf 581639) (lf 819740897712504856) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 119852807815220) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714439) (lf 6494001592850987663380) (lf 16040714439) (lf 16040714439)) (lf 8523800679)) (node (node (lf 7600842271574581133446) (lf 981901273039798296) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995961004) (lf 117653516124218) (lf 105564995961004) (lf 105564995961004)) (node (lf 8191327264458147414166) (lf 828753601639006240) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293455)) (node (node (lf 7896026205551422750854) (lf 7822338307344378200092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 96114251522628260181950494) (lf 5460866824533992112136) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 105785658228184424664121374) (lf 3293511)) (node (node (lf 12819095703) (lf 117654187327528) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 1071957875511640072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16644882660) (lf 3219847))) (node (node (node (lf 79174032212100) (lf 125351036780568) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068262641749675245580) (lf 1035944469373550644) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698602707) (lf 7969885233938512265236) (lf 14698602707) (lf 14698602707)) (lf 2039929)) (node (node (lf 1319057) (lf 139646433230872) (lf 1319057) (lf 1319057)) (node (lf 65425170161703) (lf 1026940568519524410) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287332425) (lf 999900283352629284) (lf 53332287332425) (lf 53332287332425)) (lf 3293467)) (node (node (lf 50031738740763) (lf 819749693805658152) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389089) (lf 7305577260705321746440) (lf 106115691389089) (lf 106115691389089)) (lf 53332690018337) (lf 3490133)) (node (node (lf 88521290514576) (lf 1116987273641361452) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933166948361) (lf 7305577262904345001996) (lf 48933166948361) (lf 48933166948361)) (lf 1941733) (lf 9328558120))))) (node (node (node (node (node (lf 548869) (lf 94567328546860) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 8412535047308448284716) (lf 1335331) (lf 1335331)) (node (lf 12175202411205714526218) (lf 6051207673089068548108) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 15906480301)) (node (node (lf 106507) (lf 100059182432280) (lf 106507) (lf 106507)) (node (lf 130303739125925) (lf 117654187327540) (lf 130303739125925) (lf 130303739125925)) (node (lf 8043744303020015894674) (lf 6051252714582900473878) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712130745)) (node (node (lf 1812127763) (lf 819740897712603164) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 126450683084858) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426865689) (lf 8191327236412815376420) (lf 66526426865689) (lf 66526426865689)) (lf 3277089)) (node (node (lf 120407194837147) (lf 100059182432296) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115624272032) (lf 6051207670890045292552) (lf 106115624272032) (lf 106115624272032)) (lf 1859683) (lf 3539287))) (node (node (node (lf 1335443) (lf 119852807651339) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 100059450884148) (lf 29140078370853) (lf 29140078370853)) (node (lf 14832738507) (lf 828753600296828940) (lf 14832738507) (lf 14832738507)) (lf 202317723713584)) (node (node (lf 112711552868493) (lf 100062001020952) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 136347495825460) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406036) (lf 7305703369191469744150) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204243271902)) (node (node (lf 46732801155093) (lf 981870486713958428) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 126450683084872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224209946) (lf 7969786166841337839658) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3440941)) (node (node (lf 86322065875085) (lf 1035927976698888232) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 7231844327605877866504) (lf 14161633475) (lf 14161633475)) (lf 195719848296484) (lf 3424613))) (node (node (node (lf 13221568645) (lf 9328918586) (lf 13221568645) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 126450682773556) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989319) (lf 6125039689778361270292) (lf 6375989319) (lf 6375989319)) (lf 1859763)) (node (node (lf 1302673) (lf 112155286896664) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 963870382258569270) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 7305631313796454940698) (lf 135804250415303) (lf 135804250415303)) (lf 3326217)) (node (node (lf 84023517438318590189256710) (lf 963856087936090140) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 532509) (lf 1144031961552781398) (lf 532509) (lf 532509)) (node (lf 14832738461) (lf 1071978769453793374) (lf 14832738461) (lf 14832738461)) (lf 3277119)) (node (node (lf 6375596059) (lf 126450682888232) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 7969759126551875895304) (lf 125908377182341) (lf 125908377182341)) (lf 16577781959) (lf 3359091))) (node (node (node (lf 1122313) (lf 981870486713761816) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 136347495497780) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13826097296) (lf 7969741118750436147220) (lf 13826097296) (lf 13826097296)) (lf 7986667575)) (node (node (lf 2214731785) (lf 1117009263874179096) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 7516782650) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 6272640672762163413028) (lf 1777753) (lf 1777753)) (lf 3211543)) (node (node (lf 48930482233367) (lf 8486457122796149047324) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200686117023) (lf 6272523563778688778248) (lf 140200686117023) (lf 140200686117023)) (lf 122610245099679) (lf 3162443)) (node (node (lf 35736342732825) (lf 1144040757645852712) (lf 35736342732825) (lf 35736342732825)) (node (lf 118211393151171) (lf 8191327221019652587528) (lf 118211393151171) (lf 118211393151171)) (lf 16040960203) (lf 3441023)))) (node (node (node (node (lf 286739) (lf 100059182432267) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 954857684640153644) (lf 2886000675) (lf 2886000675)) (node (lf 13893214411) (lf 7969669056758351577100) (lf 13893214411) (lf 13893214411)) (lf 69826572574799)) (node (node (lf 1155211) (lf 116553870114840) (lf 1155211) (lf 1155211)) (node (lf 130304007577741) (lf 119853210615860) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522516036) (lf 6125057705276382412822) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2007261)) (node (node (lf 12013707411) (lf 1026906483658653724) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 9371927879724791709760) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426767385) (lf 7969786164642314584102) (lf 66526426767385) (lf 66526426767385)) (lf 3211559)) (node (node (lf 981871590655615114) (lf 116553870114856) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4765294659) (lf 7010438362724686807048) (lf 4765294659) (lf 4765294659)) (lf 15369789635) (lf 3440987))) (node (node (node (lf 1089541) (lf 7516618763) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 100062001020980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14832738501) (lf 5903633724897170210836) (lf 14832738501) (lf 14832738501)) (lf 974899)) (node (node (lf 7526974222789667537028) (lf 105557411708952) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 864791190456238134) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 891813891356016662) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 117108525670547) (lf 85769423585308) (lf 117108525670547) (lf 117108525670547)) (node (lf 12886417590) (lf 9371900864724097204300) (lf 12886417590) (lf 12886417590)) (node (lf 122610245066907) (lf 7969885249331675054128) (lf 122610245066907) (lf 122610245066907)) (lf 3260721)) (node (node (lf 720662262378037388) (lf 116553870164008) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 46734412161093) (lf 6493992579054663139336) (lf 46734412161093) (lf 46734412161093)) (lf 15369543845) (lf 3424615))) (node (node (node (lf 11074183301) (lf 9329049658) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 105557948629044) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695943) (lf 7969714097152671875092) (lf 1695943) (lf 1695943)) (lf 2007269)) (node (node (lf 1433739) (lf 125351037042712) (lf 1433739) (lf 1433739)) (node (lf 62125695672361) (lf 105557948629050) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631447) (lf 6493992588950267789338) (lf 122609976631447) (lf 122609976631447)) (lf 3260685)) (node (node (lf 118208171532435) (lf 1116978477548388380) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 1035947767908532314) (lf 1564735) (lf 1564735)) (lf 69825498701911) (lf 3195205)) (node (node (lf 10805829787) (lf 963886874261880872) (lf 10805829787) (lf 10805829787)) (node (lf 1026937276495052932) (lf 7969786148149640167432) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 127008828350631) (lf 3375481))) (node (node (node (lf 40134926082057) (lf 85769423388696) (lf 40134926082057) (lf 40134926082057)) (node (lf 783720904639398026) (lf 981896874993221684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 7969786154746709934100) (lf 5839167571) (lf 5839167571)) (lf 16712130743)) (node (node (lf 10805715085) (lf 117655261069336) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 112156629106746) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 7969741127546529169444) (lf 48934106603545) (lf 48934106603545)) (lf 3326231)) (node (node (lf 48929945329673) (lf 8412697168098940895260) (lf 48929945329673) (lf 48929945329673)) (node (lf 1144019871287656606) (lf 5903624711100845686792) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 140202699579551) (lf 3342667)) (node (node (lf 53330676293657) (lf 94562832252972) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035941177349128326) (lf 6051198665889813790732) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16040681643) (lf 9328607256)))) (node (node (node (node (lf 1138821) (lf 105557411659787) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 1026915279751823404) (lf 15235063971) (lf 15235063971)) (node (lf 14698504387) (lf 7305604284502109274124) (lf 14698504387) (lf 14698504387)) (lf 17114718439)) (node (node (lf 1155085) (lf 125351036878872) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 1117012562409111604) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530389) (lf 8191093041535610290198) (lf 119311307530389) (lf 119311307530389)) (lf 69826438225983)) (node (node (lf 14161207443) (lf 7822194192156302082076) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 1035944469373550664) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564376788) (lf 909828290939273254) (lf 14564376788) (lf 14564376788)) (lf 3326247)) (node (node (lf 18143888236565) (lf 125351036878888) (lf 18143888236565) (lf 18143888236565)) (node (lf 6644359235) (lf 6051225685288554807304) (lf 6644359235) (lf 6644359235)) (lf 15504007331) (lf 3318163))) (node (node (node (lf 4630585349) (lf 100059450884107) (lf 4630585349) (lf 4630585349)) (node (lf 94569074278532) (lf 1144014369366392884) (lf 94569074278532) (lf 94569074278532)) (node (lf 15906480269) (lf 7010438369321756573716) (lf 15906480269) (lf 15906480269)) (lf 1666396739890462770)) (node (node (lf 385041) (lf 117653516009496) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 1035927976699035702) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470535) (lf 7969849206241004863510) (lf 52232641470535) (lf 52232641470535)) (lf 3482023)) (node (node (lf 116558702747794) (lf 7896026204447548293148) (lf 116558702747794) (lf 116558702747794)) (node (lf 16644571321) (lf 9150548947436481200212) (lf 16644571321) (lf 16644571321)) (node (lf 999920078253801626) (lf 891820490707484740) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506485)) (node (node (lf 990879889489035404) (lf 7516667944) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042086981) (lf 7305649318299359805448) (lf 55531042086981) (lf 55531042086981)) (lf 13208400242012121219110) (lf 3309935))) (node (node (node (lf 73735) (lf 85764591550488) (lf 73735) (lf 73735)) (node (lf 1035927981531652230) (lf 112155286896692) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972619) (lf 7010501419716539875348) (lf 14966972619) (lf 14966972619)) (lf 8121147495)) (node (node (lf 1433759) (lf 112157702848536) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 1026926274868150330) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804653068439) (lf 6493992592248802672672) (lf 135804653068439) (lf 135804653068439)) (lf 3211535)) (node (node (lf 963857191810515078) (lf 85768350007324) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 69823216705591) (lf 1144040757645852768) (lf 69823216705591) (lf 69823216705591)) (lf 69825364451415) (lf 3211591)) (node (node (lf 10671579287) (lf 1035944469373550632) (lf 10671579287) (lf 10671579287)) (node (lf 56630151028807) (lf 909828288926007304) (lf 56630151028807) (lf 56630151028807)) (lf 9076870067985174806694) (lf 3473785))) (node (node (node (lf 79791760605869319544422404) (lf 3892641816) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 24741897609229) (lf 981901273039798324) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 999900282278887444) (lf 14698586323) (lf 14698586323)) (lf 16577781975)) (node (node (lf 11879456905) (lf 1144034160575987736) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 117654187327546) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 7010555471708161441828) (lf 66526426882121) (lf 66526426882121)) (lf 3195163)) (node (node (lf 10330573015638421438472) (lf 1026906484464451612) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 35738356162593) (lf 828743704423596040) (lf 35738356162593) (lf 35738356162593)) (lf 1144036915530023070) (lf 3391829)) (node (node (lf 87046201075363972919787536) (lf 94564442865708) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933166964805) (lf 828743704692031500) (lf 48933166964805) (lf 48933166964805)) (lf 130857723052202) (lf 85771235573788)))) (node (node (node (node (lf 1204359) (lf 116553870114827) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 8412670155297269645356) (lf 12013887651) (lf 12013887651)) (node (lf 182524098199620) (lf 7231844329804901122060) (lf 182524098199620) (lf 182524098199620)) (lf 17114718383)) (node (node (lf 81000834017453136398098442) (lf 139646432870424) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 136347495694388) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237781) (lf 6494019608349008805910) (lf 121510599237781) (lf 121510599237781)) (lf 140204310388959)) (node (node (lf 1220629) (lf 864776894657495068) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 1117010363385823304) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 7305793449980110340134) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 2214830101) (lf 100059450884136) (lf 2214830101) (lf 2214830101)) (node (lf 15235326147) (lf 6051252706886319079432) (lf 15235326147) (lf 15235326147)) (lf 55531981545509) (lf 3440993))) (node (node (node (lf 4630683653) (lf 116553870163979) (lf 4630683653) (lf 4630683653)) (node (lf 1026915284114751620) (lf 117653516009524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 7231817312605183361044) (lf 1695823) (lf 1695823)) (lf 2023651)) (node (node (lf 647215) (lf 126450682773528) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 8486457137089800208438) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748167) (lf 6051252716781923729434) (lf 119311441748167) (lf 119311441748167)) (lf 3211529)) (node (node (lf 1237015) (lf 9371765730346996776988) (lf 1237015) (lf 1237015)) (node (lf 483373) (lf 8486484176279750525014) (lf 483373) (lf 483373)) (node (lf 14832853197) (lf 972886383511928902) (lf 14832853197) (lf 14832853197)) (lf 3473719)) (node (node (lf 4228128799) (lf 112155286896680) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 7231871349203642138632) (lf 125908377182403) (lf 125908377182403)) (lf 15504007335) (lf 3457393))) (node (node (node (lf 1122439) (lf 85765799510040) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 6443040820) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040845519) (lf 828753600833699860) (lf 16040845519) (lf 16040845519)) (lf 8523800663)) (node (node (lf 1187857) (lf 116554675683352) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 119852807815226) (lf 97318457409680) (lf 97318457409680)) (node (lf 9076798002144061571222) (lf 7969741125347505913888) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326223)) (node (node (lf 18143619768341) (lf 918820093407363100) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691372719) (lf 5682227753418909384712) (lf 106115691372719) (lf 106115691372719)) (lf 105785658228184424395685918) (lf 3342663)) (node (node (lf 14966579351) (lf 1035945568885194792) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 7231979435594699227144) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1884388) (lf 3416479))) (node (node (node (lf 9195012228) (lf 94561490010136) (lf 9195012228) (lf 9195012228)) (node (lf 97318390292645) (lf 116555749425204) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 8191327227616722354196) (lf 14430134467) (lf 14430134467)) (lf 206716307161176)) (node (node (lf 1450129) (lf 1117019159478976536) (lf 1450129) (lf 1450129)) (node (lf 11437260579116744491030) (lf 119854284357690) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526963769429) (lf 7969849213937586257956) (lf 66526963769429) (lf 66526963769429)) (lf 3326235)) (node (node (lf 85231410240267290920763402) (lf 94561892663336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691323553) (lf 7453151213295266594824) (lf 106115691323553) (lf 106115691323553)) (lf 193520556818520) (lf 3539285)) (node (node (lf 105563922088092) (lf 1144008871808237612) (lf 105563922088092) (lf 105563922088092)) (node (lf 1477229061188665412) (lf 7453151215494289850380) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 1941709) (lf 100059182333963))))))
set_option maxRecDepth 524288 in
private def p24035 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a3e1628e329d1b07446f2c0611bc93a2e2cc802c9d13180c3494e8780c207440aa4e858c0e0a52703c2a301d60ddc16a47219c0e1c823a3c01f00520fba2aac5570aaa1d1c1ae43f580ca0fd2741c5770af211f429c4e8181fa11923a4c7970e911dbe3a5876e8deb1f6c37a4e7f810e039413c803b013139f601483d09bdb02440ed8e78922b066c48a46db803601ea060cded04d101f636d80c08083010402f807c808b01143c84d73808a35ca73dc0ff089e037273cc0ff1cef114406e4e5d8d660272374c0f70103017c0404083808e020a36cc0570182015c36c87cd0dd239740a24e7581163882730c7550d791f260318e608f5b1f243d646d781821da436b4e738726102a6ffcdff0181376e1538dda9c0303fc7004e7181fe11a2737c7570ed31f743b44e0181260acc06e4759818238040a346d581821b5436c87db0f9a1af43ac8073000e0f72736c063056a0372734c1c5011239a2735c0ff01b939a60838e6785f63882732c2f706e5398e018809c9cc3172c1f946df8dbe030272fc05702ca051a72ec2f704a138f60b28e3c9cb71b540604b0f8d2e0ddc2908b0e9cb3090412447478e8e0302198c68906611f263ef87c90c6d383602b825d006a01c2396c6c10e59378e0b280e704be0a8438ac0571c1a1e5c38a8247001e00146f14e0d80ae1b143768e0c9bff37fc12547478db61ed43a347238f2e1c8a72bc0db08d1395603081df098a055a3a8c7cd0ea1394e0858ddc8ebf1d2c3af4e51867a250a359c6b30181393e0258285042608da726c6d7018137be19c80c11bde05fa725c10b00c207740aa4e498d821b32133c33904cd391e534833d15d51496239854b0a4939162a58b549c8711c42474e418116099a71fc343147538f602b80e7037a07c40a28e030e091b4639187970da137262a68dc89c33023c078828b1c3138ee15a82508e371f0438d46b98d721df271cc6550d011e363ef878c9c6f160423586828fa71f543e946dd8dba030271ac7850f461fa23bbc7df0eed375632f854f0d39370e0778dd48fc31f8c3f08dc29c67114c06e4e3188be15da717c33d1229377603081dd1bb937b60608ded0e411c7e3ed871e9c5b0cf44ff4e2b808a01ea714c05f01f20202713c20f0b6a0932388c7cd0e21389638286c18f9a1b0203fc05f008601fa711c16503e1388602c80c11c02053270fc0fd0405387606c83729c37010c3c846cb8fba1b2a70cc04b015938463ee87209bff37fc3884dfb80b63842386c1bb0332030404d86b38daa1f6c36446b18ebe030435986de8d5b1c3438a86ad0d621af43ae8dfa9c2f1b640604dfb9bf601d270ac7cd0eb1384e38a87970eb9384610782489c1f0e4c25c83e49c1b01c400181449c1701146b84e0981320b543658e078fba1caa702c095089a03726fecdfd0181380e3e686e89c031ba46ffc7cd0db137f636d8d8b02891cc635887309bf7001c1ef4dd5811e06a46ea46e58fb61b926fcc0711baf03046eb86bc8df71ed437d4df784562d026f0cde10e1937d60e181449be71f6c38646f78fba1bda3aac7db0ea937c60608def8dee37b63ee86d69bd71c040f94de981d607c40608dd70e01063e048818e9bcf0dcc15b838a85b7031c16d4de582160552375c6eb0f6a1c4a6f1c14500e21b946f0c7db0d791b863ee86e09bbf1ac438a4ddd861e0552120c71501821ac436e42398472006c12041938122064a6edc20f048d064e08981929bb30b5406087291baf1f6c36a4dd5809202b26e9c0c71ba303241b947bf80c60b0410882508d6f1adc3df46bb8caa1aec34d4dcf8a9a15fa6e6c01d005608da076c04700f501f6076807c9b9702440c9436f89be138422d857486db0dbc06b836c9b9314246d14dc78ca2144c345421d843608743254dab8a8e36aa35cc6b90fb11aee35d87e09b8b07a42c04dc38caa1a726e0c7d10e671f7c39946bb8d761f3c3414dbf8cde1934196868a9b7b19543414dbb842a00b26dcc779092136de2bf8db58eee1f7c3ce4db388e21242181c14306051de63ea87789b6319a43544daf80de13e45c9478b8eea1f8c3c546b58d6a1cf41814dad8eea1e063f187809b5707ec05281b29b53199c27a81430975369e31d8d589b4b0af413747b98d3218943f087e30f71368e33f857f08d71f4c3ea879e88c31184065846a9b4313ac6cfc46f091d367600c80290795366e26a84cd02393666087813289c70e842714d97821604ca6cac133004e08f26c9c45b03be13542b94d91819603640fe4d8f80ca0fbc33b83ec9b1b1d6c6c5c7b50dd536261f78d878b7a171c325421781a203540164215842a085c3254d8580ca11541f64d838cd219b42b84d8188be03726bfc63f0c8a137a6bec4511af707542b94d7983a207f23c8c0f51ae108163ed879083ff081406381fe9aef1934334868a9aeb11442344d7380be03dc03e4d7180be01f26b7c0fb07020b826b6c6690ce2176a271c09508aa106226ec4e30c8213726b5c45108d2031c2bb4d6983aa07f26b0c095073635826b3c44f0aeb01941cc83ee8ae315d406c85709acb113c2344d6380be113c1f7407b80be03e403d4d61884a113420c4d5f889e0fb26aec6071ab718f46acc5470d25355e10c826e8f4b1f7c3d24d558fc61f826a9c11b0319354623c847b0059353e10c82bb04b135362a584730a45) (q (ReplayFast.packedGroup 6 0x1d6602c87589edf014c2d7823c9edb014c0164f6b8b2a3da633c864a8e430a7c16a87211c8105760eb811302b93d9e2618f6588b60fca7a6c4551e990b8e0ec82bd06d50b7617180c905b93d8e14a82971d3b06b474e4f618a8e02ac0db4f5f856e0dca3bacf570a9e1dd46aa8698949b29341a48a1c9ebb290c1a48a149eb73d4c274854f1eae0d3c3bb83870f3a078c2c04f598b12168a7abc46f09d212427a9c46f1ea53d563d087e89ea713a46ea84910ef21f9a7a8c47d0a6904f6086818a826f04f400c81369e9f11dc2524f4d87420fba7a5c6010d250f4e30383c9879200741e94f4981e602c27a3c54d0b013d1629e8477094d3d0e3bb87a50b4218c42474f418c9e1a4a79fc47709553cd629f86550b1a10542998f350be53cf61e084aa9e7719ec2724f398cf60c9279bc47509513cd630485490d313cce23a84a69e630f042d84f2f8b1a17ca796c53f082a14ca795c7770a9e3ca63ce857e9e4f15342934db98112023478d84711b721e3a792c7d10d0507be0f785849e4704c42554f218b22163c0164f1f89fe124408f81b703c61612425c4770a6520b6416833d10953c76046808708413c6e23885288ebb016c3ae8e151bbe385c00582489e33006411b4f178a7e14e278ac39907d91eb63d685b68e0707c438180989e270134057435d86720d72788c04f04793c3e36587569e1b0f7c73080749e17075407e8e769e13016425c87cb1b1a0532783c19d01313c16327823c9e07164c2f9435985460ddc36e874906b13c06072841d007a027277fc0e5083a00f46c44d2f806e0fe41ef8d2d9cc201ca695cd2d1a5e0ff46954d2d87f20fec6964efd856e0dec76d4efb83ae044c0c54ef98c0e10f277bc52f1aa53bd633986a89de703dc0414ef183ae0552777c10d039e068c0c54eed87323abe26a8eae9d6717f47594eeb9d8a0b7a745c59b1d15174615c82e08b9b17342e8864a9dd3132475c4ee781f6370c0d48049051e02bc09e8ee58a8619443494ee38a8a1a4a770c3a50746192a6f7c08b055237ba060c08b05520ce40604edf889e0fba76ec47509493a661478e989c1b0ae43544de1841238346f082469db703fc1704ed988b60fd276bc3990992357a76ac06103ba0372769c1df02a93b462ff85f89d9f18743534ecd86f60daa765c0191ae13b260ee82b706f60c3c1b54ec785720b7a762c0db08c53b0e19c81c502fd3b0615b81e11cf136060f08d809d7f0e3c1ee4ebd895e055a747c1dd00c23a3a75dc5b307dd3ae60ab802907d907ce0f9809b0e071b2c3814eb7873a0f3a75ac31f0632192a6c0c2c51b013ace2c685f89d631b8c3664eaf88b60fb2756c5ab0c953aae2a184a69d53113c2314ea780560f32752c64d0d253a8e25c814c9bd71d9c6f54ea1891a04b274fc4c502b53a7614886929d3711742ba432f86fa0cba74cc43701613a5e33986a69cf717fc3494e738d4a0b141b84e69886a1a4a0a2c10703761b343678e030e0e05140f882f71cc70dd41b54e5f81e610cc0584e5d87320f3a72dc0fd03f90e7e0d68692873b0e7c1ce864a8087010c6b84e598f4215fa713c2a104b63822707c1390a8a06ca704c0e5007609e46ca4dff88e20ebc2474df582ca37d26f1c6890bc50ca633d832286430c8432183288db3018c36c4d95810e38226c4c0871cb91f8e02d8e588fbf016c6ff470d81c61c323eec0651b111ab602e86ac84cf022c13347db811a39ca3eac2ad1cd11f3602e8e268f97110c70747c7809e36523e0c0651cf51ede0de8e5e8f6b06f46f147b1810e398a3d7c04f046d01d602b807480e3015c038407780ae01da039c05700e501e602b807882ff02240bf424780b6091a04ec087013906060448180830b02240c243e180ba0f821efc05d07bd02660438098880f023420343dd80ba0f721f2c05d07c90f8e02e83e2830702240c1424d80b60932124c05b0491092e02d824a829b01640a6414780b2051a0a4c0590291052e02c814a828b01640a24405811a1012204c08d0811026e043809a813f021c04f4269811609a2205c08d08151e9e3ea87ae8f071f543c1473d8faa1cf23d1c7d50f4d1dc63ef87708e4b1f7c392470b8f9a1c2a371c7cd0dc51d9e3ed8e5a8e9b1f6c3b347398e9a1ce238ec74d0e391bce3a686f28f431e8c3d047858f461e123bec7a30ef91d963d187648f531f043d847738f821dca3b1c7c10ec51e663e087a88d5f1f8c357474b8e961e623a9c74b0ea51e5e3cb87b68f2b1ed43ca47078f6a1c1a00ac7dd00291d3e3ee874e8e131f7438446378f9618da357c7c70c6d005635780149d2b0ce40e282a906b1376e02d8dda9beb041c02c8df48f93113c3e44e3b80c638ea6e3c66d1b8d36960498da49b33013c6cc4d5f80ca357a749c0f91ac93a4607e8d748833025420c40b3811e02ca058c08f01610946031825084b3018c12c425580c60952129c06304a5095e031825684df024c1374d578126355a253c651094d0fbe03283ee82ab01840aa415b80c2056a0aec06102b902be04780ae815b023c056415980c205620abc06102ad16c632785b0895b194425644a98ca212a2252c651094912ae32884aa8d1719343454d538122354a0c6c0910319062e048818a832302440c843f180ca0fc21f9c06507e50fb603283ec9b0b0e846c24047808e1e426a7c0631a9d) (ReplayFast.packedGroup 6 0x1fec30085fd0bfe40f44028829103a1c9c11487a30b4e0ec440c503d810e022c30085fd100a20a4114827ca0770d8c7e55039856a095a696c027003208f236ac6d50002003469650378216006401483cf18420f3281ac30904a940ce10882549efb3df42fa4fc181d21ab27c0c37d1f013c361398e068d5b3c343564cc9841e3f02611c04f0275306660c8c23199126fe1db83b5137d40c610482ad048d40be109823aa02711dc29a4ced8b2e00b2495c3991abd24662e18fd0850f16bc029823b050e1a4c2178460921f33b412f90128f4f03d4040473d88ae14c42bb469b8bfe166420985f28c6718cc34d89130456246234dc227045224aa319c903121e08b448245b78c161a6c3f3873d0f4e0c0431985b6a05b0ad4129502b89de13d427d8b388d63022402e84b1038e1ac47ea4fd38b6a3f4a814c547036d405e0ce9016a04f1b343858230a04b150c25541f3807207ca7fec2091ff9408e28f8572a04314c40c6501f837a03ac3ac501d85ee0b8a381c0e30e0530660ce81971831406e3b48406a033072c25c8146a02f09e404c5015868607c2809c25d19f140460ce80e301351b8e37186f883e706740f9412d8072038c096500f8c8a12aa806c51d0a36150c23a84aaa0170bec3da50098cee1392803c27901391ae635c86848ecb1d941ff4d37a00e2f541fe8d36a00f0fec1fb8bd2a00b1964341500381d2097c15087670eb21af40018070a003083c3f14dfb854e37ea6f0c25d1bc13ffe21886928e571c243954ffd84b63f6239ac6170d511c6e39a871b04c53fee322863f09c11d963b287d89ff317942f1858b0b611c36044870c9e231da43874cc78b5e3c42610c5431e6504b60ce812c982f305c663819b1841305e0ce8197182d3cf623a85431e793fde32a86989feb10542f94f9786fa080a758c39308092e560e18f9696c32d7c5b78b5d03322db25afcb5f16c2066c5ca4b5f833a065c5af412d81363ac40964f0d802600147864f0f9e1e026a697c1270929323e25a8c8e9a1b0e3c6974ced99da09846864ff384b609745e7432b869e0caa7f8cc951772059466c4fef84be05bc62a4fed9716058c5ba4cdf993a059466f4feb97b2059c5c64fe982be2e327f3cfe702ca05ac61a4fe7989205846444fe5849a1bac0a64fe397b632cc0b08c769cb31a7472c87e88f371e6c6d445838f42160a7f0c5410d2533d612f825d19e93f7e6788f288f371e043cd4fdd81aa03142344dad88de3f746d68da89fbb049c7ab4fdb803609427ecc2a10fc51ab635682489faf15040db4fd5871e0fdc1ee4fd3855e092210bc21707dd3f4622e83ee9f9f172c7d14fcd873610627e5c6750d513f2615280e51c2d05fe19c82751f9205fc001800f0da13f2637e86fb0e461b3c133800501313f1e29081848da30a7c3684fc58386041c0a64fc38a62138a7e0c2a704993efe02883cc9f77069c09e4fb9839205327d9c3c7009e16c253dc10d1b95238653d88e110d6049c4b248e1824204a44704a7b912e24ac0918a7a9ec719c43534e7d88ea1e6633d864a8b4b0ed424a877b0efe1e6439c85a51b8318cc17a4cf78cea0d8c355462f87621682316c62f0f32168c31686330d02370417a462f8e6a1f5c17a862f0d011cde11582f50e6a1cdc3cc877d0b4618c42484cf189fa0ed47a1448b8c62122c2d24ceb882a10f2291c54d0a45339e00c8e7c816701340594ccd9776344c1fc8d1490571e8c3de4815823e0bd2408c0950122150429b40cf819e0cca405c08f01260a5c14986051c91201e3cc87348fe731140cc8bee819f3ecc06780c3012a005c04980230c9a35c412887f31c1e0e041be8811101620543fe8ce7046e201c66682291d6620aa666c0931999339e1c0809319ce3d8a405ce0f070219347dd85450d260d24673833d1015339e00b80231f72181411e4ccd999a339c19c8ceb1766097c67b4ce799e2324417d8ce69f77023c01080170126024409c81b50d220a5c19e8349101520e62808db29023204441c4faf8a26193423a866d0fba13823fbc095012214f47dd47f39f5e1fcc3fb4faf86823eba181c66706053ef623784ef0921383e0478021002e024470781ae999b023c04980911822333413a8cce9f7711dc29c4fb9811e024c048829305320e0434881b29f6f00c40384fb58b76192a782c08f002e024c01186931e0a0a62724c017004608f235ac6b50fcd1fce19e87f28f6300c40398e490f61204619e88109f67008406681549f6319b43454629858e18a27d7c34b1029308e0cd8c229f5b1ac41ee4fab857608641294fa9856a3e8a058c04d016127064ea89c9076227027d3c21f0442192a7d2c08b053e1b727d1c21104a53e862bc80c708cd3e7e220839307ca39bc2054f9d81fe119a7cdc445072616d41f24f998b6a0f8a7cbc1070eb13e5604684430ecd3e4e02480f1050202c27c8c1d903153e3e07d81d301b90b761c082dc9f1b03ec7c5c1d501b93e2622e83f29f0f0acc13f8f85842609ba7c1c37f06d51f863f087ce9d6f014c75b46278c4e1adc3eb4f8183a6080a696cd2d07b93dfe600816917d13df62fd85ff08310c1e22e86a685ff0bfc31783069ef7148420246d184ea1b427bcc04f02711b4604c86d11c813dde2e982589d4300fc7504f7581260af406e4f73858209427b8c399009a10ec058860507a1))) (q (ReplayFast.packedGroup 6 0x193c7f04d458686290a69acd351a861a5c6a24c79830e14d2475c8eb18f1432633c90470c9533d6019807297932f245d88cf519d1232e46590c8a24f142456d512594f20cf45795123822e192a823c2ed208d397e0268e5ea24303641f7511f89964476260864aa2370cf450a511788fa44125e4d1171791411e177802ca007114423145078a0e23242868b148a0f141c27f88cc967311442bc4b1980b6400a473d04711ce2c6459c5119831214e288bc26104b62eea88ac67b09020bbc3255053a0a629d42788a58a09b2ba4533c33d14cd1f9e2a487e697c3192419148f58a062b72475ccb702c22f82474c8e911ea155c4754b13a09a2c4a47bc8f70a9623ca4edc54f0a9a276a5e4cd0b19ea2f22889c2f107391b5602e86d4a223014409c4f3b82a63cea887c10f0222192a886c6011d49442e2298622a2130bbc19151078a8e3be2882c5410a65440e17482e71555440608a84e08183083c06050ff8aae1f9e3f38ff6885310a434950fd89c23b4c26d50fb8192031c1b850f987320fc2195c65f065538d632f8e350d3143de065857a99db151425347818cee192c34ec59519d90cae3c08d5508e6155c25d869d027e0caa87ac4fb11f943ce1de84aa9c6b38d425d47e18caa1f82878c74d0d9143be2288572a1db01f43ca855a8b4b049c2d24fdf89fa3f7a85ac5131e6526164c28349216926164c289fea1d7058465448e98a9a153c474506d845221d2678ccf120d943a66d8845f20a11e0e01584868a4b11cc2a587830a49439e77083f4a0ef0edc72190770b4d1b4610786d09e57012409c4b139e562c4c27a88c8a1bf437c58e84ef11992c662858b18a1cb141452f50e38c12152484c50e1822e05623e1c7c30afd1e6e3cd857ea17303642334d4da172353286fc4eb0a0a23aa795c4f10a16236a6d0c4fd1e56368286ec3af09fa36dc72147c38f421f0a6d4c4730a9636a286cc3af1b41435e2a4857ea1ab18243534839824e20e27b4c64f0b163da2823d04711cd413e27f85030a0e2332823c5010a0a2ca22dbc6610b6d2a068238a67153e13f45405047a09e411c2848a58a09f297c2818a7891cf23ec46884fd11cd40ae22b8578966f435482788cb11ce40ac59b50d5a1b2435c86a50db8a9e36b286ccb33167213dc58a50d789da140c58e50d5965213ac5a250d388ae116484c4a85950a2a642a58a8c950b153c2a68a84a1a3146c25250cfa19e225427d8a86a19f14342798890a19b0acc07882de9197143427985091195432e06180cd0406383a864d0c909f6143c58e50c9919a13dc47550c7819615ca862c0db01960b7a861c3ab0059430622f86a8a113152c8448d4ca17f182c31250bd842a08da294c1790a5142ee3018d588f071e3c3c18da8a0f311d483c50b98f061e3a59ec54d1679260e116822b130541e628990788b2f19e42cb864aa16f19dc28d417780de05da127c6450c82093c2eb4b418aae2d0285ac229133942ce33b864a93c3089c4f050b18a7a11dc029804f095542be3048e96a15b049c24850ab80a60f3a854c3b71e85429e07780aca14b19b432545a58a0a16924c2c22b1309428e2a78698a1431e8484fc54f0afd427633c8326a137049c43050998cd21a9a84bc6570d01425602580ae92cb0d2c4b24d9f876e367a849d09306960cf43fa50938fe20d0440950918ce6192a847c44d08d1423633585d69ca3405c1a58e50a1170d044904b3d8a9e2cf2527d08b149d3c8e2a183c31e45422e1a1833d159d42263c68f28a10f13fc78f868495a70cf45694b03867a2c0a842c12721070b9c17a508188fe00b283fc029003a04e278fc5470fa21f643bb87a11e3d41f61a08926a0f719dc26d50798cda136a83bc77d0f55415e33885d68fcf415c3f350758c8a18fc26d50738c161aea838c1d70226063231ac635092141be07e8468a0db1eec312506b8cba182c34c5069828636ba826c5012099419e2388522a0cb1204325478b88e23c6c3c5848e9687155c5a15063803a08f2830c2d90535417e2c2846b88d61a123f0c7e10d0541761f685d6a0b70f1482cc2350b61415e3e98e38a0ab073c06e49418696252a48fc941123d414e27e84e914b529265248341125d414633486aaa09f13f427f84e9163d413627e84e91195412e19e885e8403073c1004929925241261a5833d129524a652183411251248e491833d06962512491c923068228f24a0c34306960cf44a0491f923e0d1e1a3833b1239247e48f83411471293e527833b1475411e27f85011139405e4908341147505fe151817e9e6b17fc79a4def838a37ba060c1c5018136560728d948d63111c358500781d6405a0f9c0e303e51b4607286d09f93021c7e447758cbe1dd27d0c4511f413c260e58f0886bb0aa41ae403b8076401a7e3c1c71f8d33ae29f8cea9cfb194473e4f9988923e627c7c2b71f1d41160ea85789e0f00e478342678552099a81ac4410fb51f3615587cc8f9701743e5421b843640d239ec1db0e7940860ed9020a02300e4808504383a2055a7bbc2c31eed39ce0f08e729de3044c7784e9981e63a62797c5fd1e5d3bde0ed8ef69aaf0aec6ab50418b6a1ab278ac45b09863c5281fc343067a20ea81ec7270c020cf41a48808901b18042fe880c9f7b0844128482f824e3ef23d1c22b0b451c9e41787270c02201416787fa8e4f) (q (ReplayFast.packedGroup 6 0xdca7c0c1b9209e2fb4743811317d607145fc837d1f0203241b5504f83763bc45f54fb5873a00b2711c01d00f5381e2da838f08920f920face0706ee06fc0fa4ce18b823ed2473c8e70a0f141c644d04f0a1e142446f4a3994160d1619f8345147130be26684d304392e966708ba502d23222557caaf06ae2b52605c16902de05c46174c0781ce388a13bcc0704ee09cc6054c07980e09d4649491789b2192a441c88323ba245c0938912a3bb048409189f09107220c42c812910fd31e62a08c7894170d0c1a4833d141539060b2814a845f390419e822e8f6303843d8413b809204ea8edc051027547667d58fa90531461e00883dc92cf21b44b3812712590d56079843520050d4e1a98355155532fe2bb8cbf01b942ce1e7802b230d3a0e23a90b2892311bc27684909887180c7414c199832310a741c5430782453a65fc0d1019a02540488e82846f202c11b4c3d84ee09d462a4c3b8c0e356260ec0311b291fce3f98c3a9837306c65f819b1889305e0cd8c1c978b305c61e4b6796ce2f145b1827316d12f1613a8277175d2eb625083ce96cf2d9c5d68279178914ee23e853a8e371c6c17a51d7805600a4178500f8a860f048078f30a34f00a42418f17234e14ca8eac6051e813ace04980951d65416630283c720b1474e07880ae8b2316441198f30a28f221c6fbc8a302522172510c64f0c9a17924f0c1030396051a4cac995153608a44fb49839306278451049dd9bee2772730c7550f1123f6730917691ef10ac079914691b710cc78948919122219409488da91d323a447b88fca3a318042c985f4a39f150c8c14ee38ca23b8a8e6c4c31b090da61b481568baf192c2eb91cb843a472a753c01b1d4d472e160831704a1472630b903aa38f181414d51c58a860f042524f8d88be3e328e1c617213115be339856f0d55470622f84571e051cae074829f041600d4139826105aa1cac117472d8e5e09843964ff78a9a3fda799c6590a96368a6cbc4751e6612940288d96a37f014425251ad8a8a12aa32ec60b0cba1ee2609c19d032e304a5f0c64117c1410622490409f97113c1f94cc5a2aa1aaa60fc54309590d7e0ef91a50af60d7c7e54c15982a066c0cb8c1e982b30540ce8cc4987b30f45fe4a3194622fc2621cc01188606646274c41987e06646254c3d989a06646204a31987a06646234a07a35a28c41138a06a35b08ac11489e88e5f00d48d641f583ea1c1c3974feb9fd605c40b28cb0a37b3c64099516fa37a05c48b751bd9772059c5c351bb84be458a189c25704a60c4c10e51b9804e04ca8dbc0310131041e0838146a36b443c0994fa79f4e09ba712c1bd02ca38928d9c5af230d46c67d38da48e5b1cb416a51af8b7e192a641c1bf190546b61308070a35700c403951a98cb2296a559c65b0cb22aca8d1c0192345469e0ed818aa34b077c0ad4721841609cc39051a380520f32889c02b0052444a8d0c15f17ed467e3a986d292ab256c4ab854d12a9467649c890d048a25d28cdc219057609428bdd17b04ae045c06b8154836307440d85139822644e2765c15b02b2031c765445588aa0e841fa51998eba0f7c8cbc00d00261f8a8cac44b0afd45ce2fe9172a327112c30a4699882a3c5a307c60f0aa21a628c8c10b02b1463e1618256a31b07740ad518b8eee20ba8c4c2c70c55461e029823ea30b048c24a51838bfe3a92415c625105616822acc55900f91d963b2867ea3031204270517f8a42334a7e0c2a11f810bce3d287770b4e0bcc249517d89a613347d3517b843a09528bcc033020a065c0738181229201ca7eac4471fa9017e07c805f03c239da8bbc44107260f728bac10503760602751c1cb1d4545ce2c685f4a02714f4809517186c60cca8b7c165192945b607480748d6b197c35a8dd4a2d7100c2f94e2581ce07c471280728c531adc3145169977616d45ea50078072401a1aec1c506b945960af9164a20f02ac883505b8c0e416a798c6031e610d1e1a183468077039401d4ceb8bfe33aa783c0e31e0d3d3e29e8f4ea2cf042c8214dfd80b237f21acc1bf06b13fbe12e8fee9c2716d47cd8e13049545960de9134a2c71c4c3618071000a09225cac0891729458616c82d701b9457e0288d9d026945763d285a68c4319c431086a8a2b703f47195159881a14ca8abd1550d521aac1c383851f1b0ae47c6515586ce0d9406e515398ea2f640b08cb0a0c3028c83051518bea355c2eb514f811e025421e514d88861484758514b8c82190c08e417f81ca05fa8a4c6f70d7d451e2268462a28b0cf44cf5143839e372a8a0c2ef1b9544fe56f833d14b944f623f83aaa277449c2bb4315862a192a7f4c33b13d53f9e7f38ba51fd22dda832c3bf08f212aa693c67720c90e6e04a839a985730a46938c2b04ee33ea614d13b04e609e4614513b984a09d46794ad1867a2b423ccc47d0f313a0e7418536a273075c0ab42db81ae0b6a762c0c91d89449e06390b89e33009c78c439b873600b288dc44d08312bce88d8ae10a062bca88dc4ff224d38b61a4911a96030cfc7164a97952e0cf45805137a266313c5c08165187144d60818146a2672ea45c9816b19192ea60af8161175144c62c685b0874f0e9c20c512f864e0c8c0ee8156a25b11d428d4423875e108a694cbd91a52097c68c50f7818e43da815d02b0a7144ae22d83eea253) (ReplayFast.packedGroup 6 0x1f7c3cb82f7243218520bec55d0042007c90e82f901ba037c0608bf90baa2fc402d811317d6022408b8115055e00a45ac86a10fb62ffc2e6831f072a192c2f6837317e60bdc0a8820f1bb61c3c3888e110ed2385c134817d0e250c7e90e80c1063e2fe22e6cb59243a045408b80c117f21f6c5ff86a10b6617343d98bfc8fb717ac18f864a8f671574010801f243a0be406e80df01822fe42ea8bf102262fac15784410f66300c3ed81bb11ff03f45f647db81121f7c8cc82f723bd1ece04481c70f2b39943ef46a18042007c90e82f901ba037c0608bf90baa2fc402d811317d6022408b8115055e00a45ac86950d421a943258c03038e17ac5ff84430a4201f436f87950ede158425787138b26102c908839317f915760608bf90baa15745f8431f8d420c7c1b9455da3da2fdc7648bf485f30be40608bf9243a15745ae80e901ce2fd45f6837f1c3d15763d38bed01d61ba45fa44099dfa2fda17cc0c117f20be45fb830f1f010be6226811317d60224157843f0baa2fc402d86df0ede06045ff843f01120abc02d86df0ede3cbc17c852108a2300a17cc43f0052006420584090722106c1e68bfa830310fc22e845f08b22ff460182f917fd03062ea8bf100b6044c5f58089055e07140c081eb018210fc22e845f08b21b7c5fe8c0317fe1dbc17cc5210fb503060c08117022a2d64670818103d6044c5f585d517e2045c08a8029072a03042ae8bfe818300a40c082f905fa2ff40f5811317d6022415781c50baa2fc402d8115022e0e5436f876f0726016c90e8b590816147c389864b0bda0302389c69f09ae15ea17cc18103d6044c5f58089055e07142ea8bf100b600a408a8117072a1b7c3b782f90df604045ac8c030e262ffc2908fc706722fcc2f6864b08160e4c5fe84d924211c4e5f5855d80b617bc060c0c117e50e565ac83951806111c2218bfd17fe0e5e90885eb122d0e565ac82fd17fa0e542208bfe85fb135490842f98052045408b818102262fac0e28089055e17545f8805b03d601f4010801f243a10fc06e82fd18061c4c5ac8e7901f22fd45ae825f05f22ff42208bff072a16cc6fd85ef17e50e5631185eb0d3e192a17ccb5905f10bf65ac844717fa0be62e68fd083d7007c010921d01be38ca0c0c11317d607142ea8bf1055e040400f8021243a301417c80df01ba113c2288bfd180616d434b81810f66464a0c0c451180611345ff852101721bec3ca81810aba06540f58d9117d90be6602811317d607142ea8bf100b60224157923f08aa1b7470b8ddf1c2a366c2578ed917fa16d47038f9907ca2fec0098397072a1f8c12682fd05f203b45fb86af16ba1f3c1fd806f0cfe300434488fe9db300a476f4d9b82262fac04482af038a17545f8805b08aa1b743cb80291b36300c76c85b507e22ff276cc697055e464a6cdc45500523b645fe91a50baa2fc42da805b02262fac04482af038a1b746ef82f7199209343ef8bf3041247b45f78f8717e9115608a8113089611242228c0317fa2ffc6cd8454a47f487491f86770cf2056a91fc117022a2d642c9864aa44304540898029089611246018bfd1b36357a2ead0012441173e2e785d50c9548f65ac921d02b646be33b91aea44f009c1295221804e0942157c2af053a009c12882af244230141589226a4430abc14e802724410abe00f8bf1054f0abc602921d08a60a9a90cc69506e50cd684c8334a41b48740ab4fc582ae2fa27d1c2ed049e165a3a2c2af097216d47e2435b8d2a2fb40de82f701be030c5fa82c3243a05945fb830d17f248341bb835b0e8a17143608fa3243145b612f916c862b0bbc08b8314a4770b1407b837b05c148e67158beea3a3039c0b8807285bb18245fb8d6f05ba0acc8e852379bbe332291ac4af07d948ce01b8bfaa463111c5fe844b088630145ff83a1123148be2f78bfea45b03ac0748bed0f4e2d72915c0e90e5d48a65fd8d6717f9489e3518bf884e72fcc5f78bf5052609cc4bf522583b61aaa911c449180948862e28252a43f2ff42d983f2a39b1124225844517fa300c8e68bfea43b03640638468a43700345f983e50b663eaa90cc72f17dd485e8cd808b17e509fe13f82dea42b0bdc128521383c247da908c45d07e9483e07f8bf4a41b0a8c1588bf5180a03fc2298e6c9f4b16cc15d8bf3056a2fd41618c0500b20a747d287970c2a482e06d80d70d2a1a5c2bc8c02a413072402c82fb1fca385c7108711001e09327f2c00900163f92903c29d056a0adc5f88bf9041e0bec7e2c24d0dd63f12902cd7116b90c6e5f4831b17f1448e08a9122a4070594900c15517d1398e14f82731cc61cb2711cecd17ed358e7118d62a3ff003c12451fd832a062a8fdc1bf05461d9a8fcc18b17d5380604582a91c2d0a9e15082a717ea38045f951f788a61a942bc4f6d9dc2357a1cec39d1ed947d60ef8156a3e709cc5f9405f888e017c60151f187022fda8f7c0190f2140061888bf69f6b3ef45f746a3861a2fda297c08b200101860298b59037207040df81bd0376300c5fc8be917d6114426280610122044c2bc857302ba1a8c2978319042a3ed28f6c25b23d7097c8f4cbef1c562d728f3c5b50892385438883df00263f4a02fc44117fe025402f51e596b21a4a8f1cf8117ed47861308beea3bf07740ad8155098a006460083fb23bb01ec5ae504f8d4a)))) (q (q (ReplayFast.packedGroup 6 0x1f7c12691ed002608245fa83df17de01bc6b98b5c82fb051c5fe8449023a2fc42da806b17d2070c04482af0202007c010921d05ee052471087df097247b46018e7917e905260a38bfd00d62fa4080801f0042487406f80dd08a211346018f0917fd04760138149023a48b48168bf4823b05e40a4811d004e0d6415d82c1056a2fcc5fc8bf502fa07fa1acc149244d04760a38bfd00d62fa400f8021004e487421f8449088e301460182c322b639e412c80dd05de03e408e8b5d090a12041ad90f68293009c0a482c10d4609420a4c06b02f2452c0138149245a2fd471d82b50dd23b6c177832516ba0e040738bec82932fe42df85c50292051c5fe8c05089201ac0bc914b17d2070c04482af020200a400c801f0042009c5ac8e21095e12d4600835917ea38ec17790c9064a3544344851886b301ac5f485b317f2171460285bf029201640a38bfd0892070c15780890dba1d240808e21095e0dac25c8c030f2e009c0ff8bf304de18048e08615243a1a542bc41ff80d62fa404481c302020abc02c86dd0e92393437b8ec306723a540ca835906ea07fc5f6436b85762fcc905835c8293051c5fe8c05089201ac5f481c30112016415781010052009c17b827317ea48b4128919b1c9a036c5f986f70672061428f8f7c828f01ac5f4802916b2051c0e581c318062fac22d811902361f720a3c06b17d205241eb8bf117ee0bec5fc839516ba051c76c85b305ee0abc90e83f506d60e5e7668bf486d701ac5f4814917ee0bec5fc839516ba3b642d982af020200a4916825f08aa11741b5837d17da05948b18d8b072d0dae76c82af028e16cc1ca8b5d00d62fa40a482fb17f20fd417b921d06d51156157922d028e3b642d9839516ba097c2978bf300d62fa40a482fb17f23b642e3802916b2357c24091b10c021a4c23084271e050fd615b82bd17ea2fcc916825f0a5d0f5e2e58ed8872b006403d4147803247740a482f700d62fa4013921d072a051c7bf8165239a2fdc5f68c051eee2fc417d8bf9058a0df41b543959db205240358be90b962fc417d825f17f210245fa4147817202f421f8ed90b6601ac5f482af020200a41f684af028e362c8b18394872f48d40a342dd80d62fa400f8021243a3b0407f8bf91cda0bec5f84149889e00648ee82dd17ea00a41f68481095e0fbc0358be9020205242618c03039605346c5839702ca41bc5f64397a45a16cc0358be9055e2d648dd8bf10b9e174c08c8c0517d6112c5ca414985ba2fd4916802907de16cc1f684811b1e01ac15784df1efe05246c591bb072b172c5f842fd85fa01d21afc25f22da0bf60028246829301ac5f48101095e130c7bf814885bb01ac5f4810100520b7415a82b705662fc45fc8bf307da0fbc25785b31f720be63758cc885bb008490e87c084e70ad40139214838f38840bec2f704a9030637e87490e461be4388820f05f6099c12382cd1d2901ae157810100522d640898115022e2fac04480c1038e01ac60282b9058a0afc1618bf517f22fcc5f8922d0672016c91f817d17fa0bf4601839717fe3f1c2218df082fb03040358c0505862fc40be82bf17e6006406482b917ea09a46ed82f7243a056c060806b180a0b0c5f882bf17e6083c157801901920ae45fa826900b6044c5f582c517f20ce49168115038e022408b8101004e2d6413982dd030a1bf437d872300fa099c2238271180608ec26b8eac85bb006406080c900d630141618bf105722fd413482bf17e605f410782af049235c45ae805b245a071c0898beb0112147c16e86bf1c9a11041eb8bff22da358491942dd818201ac60282c502260afc5f58bf917e60ce416182f884d3097c902417d818201ac60282c317e2044c5f582c517f20afc5f98339041e0abc134870e80d7071c060811317d6022408b8115055e2d640be8bf5056a0d7c03586e916ba0b746c38bfc85bb2fc402d84491c9a039c16e8bec80d70d7c38780c102fa2fd415a8bf100b6044c5f582b717f20acc5f98339041e071c04482af08aa39341ca8bfd0b6a3f4c3748b5d00d622fa1cac0c101b61d1a1afc11317d603040be8bf5056e2fe41598bf306720ad417ccbf1041e0abc134ce1104d105f60be8bf117ee045408b8027062248f412a417da3da48b40be8c0308960be218fd22d0b6a3ff491c42f9838e016c0898beb01120abc70b8e150dba377c90e82f917fa16d47e987df00260bdc1f284af02b50be606080db022e04540148b590fb905f6014817d08923abc5fe417da45a00648ee81c700b6044c5f58089055e385c06080db005248740be8bfd0b6a479c3ef83fb05ee3a7c60041c78182036c064811317d6045c08a82af0052007c010921d016a071c0dd81c518062fb45fc8d810f4e3e3c1608c0516ba2fd45f8825f05f22ff482083fb07f230045fd9003098a387c2128f1706bd0be65ac84d51b0e0fd20bec4d507d90306010801f243a0be406e88ff02fa3014910811317d606ec18f817d180a008400f921d05f2037406f85d517e2016c04482af0dba1e5c0608614863f0c7c5fe82f900523aea060c11317d606ec17c831f17fa00a434a8ebb0baa2fc40898beb01120abc010801f243a0be406e80df0aba03043ca8bf8863f05f4602855d0042007c90e82f901ba037c0608bf90baa2fc402d811317d6022415785b5089203f45f681bb0dba) (q (ReplayFast.packedGroup 6 0xb740a686e70ed207aa034c18517e20474601814717fa48742578069245a05245fa80db05ba0ae41598573180a2fcc2da8cc91e2207aa034c06b17d212bc08e8c0300be2fac00f802100d206f40e48bed17f23c2c06480db208a35ec1b28189040101a60c28bf1028e2ff40348bf9038e0adc15e82c517ea2fcc602808b041e16d48f68fd8838f12bc0e3817d03fe30120e3c18517e2071c5fb82f700d22fe40a38bfd023a300c90e8243049a0e5c7fe91ea849b06145f8805f17d601ac5f48059055e009c29787e317e608246d282e317de3e1c13883751bb22fd2121c4af243a16d412141c780d22fe4257811d180648740e38243a3ee3012034c14717fa01ac5f484af030a2fc402c82af02020bec0e38c0502fa385c7268dfd0d821c4412683d907b601a481882fd23d101a60c28bf100d62fa402c81010032090c00a806923b909360358be9055e04046fe80591c2e1c4470a818517e2051c1268bfc838f071c0c28bf1023a300c02f8beb028e2ff4157801f0b6a07fc3ef91ed048337b45fa41ff828e2ff40c28bf10b6a182408e8c0300be2fac00f8021243a022c046882d17e62ffc22b853101ba43dc2f89056838f06145f8811d1806017c5f5814717fa487406d81c7011602345f98bff057e14c4602857b0be216d482b882c838f071c5fa80c9030a2fc40358be900b20abc00c8e170e2207fc60282bf17e609a46ed41ff828e2ff415785b523da092a0e3c18517e2051c5fe806b17d2016415782b9056630145f985b5011609046644185838e01ac5f48185056a2fd491682c117f2072402f8beb023604645ac91af1f49071e08e8c03030a0aec5f9808b055e0ad45fa922d00d62fa402c82c117f2072436f876f03d6036c0808027243a071c257857283d7017c5f5814717fa147c298903517fd061608e8c030292017c5f5806b17d20abc080801f0042009c90e8f0b08a22fb406e81bd01f22d740b28185095e15cc2988bff011a1b620c2c11d1806017c5f5814717fa01ac5f482af02021d6436a808d07f22ffc5fd85311ac1052600f8021243a037c73b411d804e04745f881850582485408e8bf1030a0b040358be90396051c5fe84b900be2fac08d8119055e04040138b591d461bbc3af81491c42022c046800d17e62ffc1f285b304b217c418e864a8293009c0a44185823a2fc40138bf9030a07ac9168bf5056a05260a485b304a507ae5fc81eb028e2ff4080806b17d2061475186ef0ebe380c08e8bf1039612e402f8beb0232016415780271c4238040068bf307ca0aec2d9817d04b230141928f390cea1a5c42a41eb828e2ff4080806b17d2061475186ef0ebe380c08e8bf1039612e402c82af03d63884700921a83d7017c5f5811b16b248b45fa82b5062616cc0a44185823a2fc41398bf5245a0bdc0358be90396051c2a4805f17d6046c013825504a240247d2411d80d62fa408e82fb03fe2fe208ec11d17ea051c5fe8185180a16d40f5806b17d2072c25c82af020205247f28e2083ff04745fa814717fa061460285b503d6152490e82f717ee0dec19a837083d7051c5fe806b17d2040415982b717e62fe417d82f91d45061608e8bf500d62fa40e5814717fa12e41578101243a0ae40f5817d1c42061417b82fb17da3e0c5fc4185823a2fd415c81eb00d62fa40e5814717fa12e415781010eb238840b291a105f62d7491d8bf8823b006408e91dc830316d48f680c0823b48b40358be90396051c5fe84b9055e097c06085b5180a04740bec08b011a48bc5f9411d80d62fa415781cb17ee051c5fe84b902021d6471081651efe0bdc17d8bed17f20df419840c18eba465c1f2405f80be05f4602801f0042487415c8e6b02fa114c602405f82fa30142298bf5245a01ac5f481c3055e022402c81810dbe1d2c08e8bf100be0bec5fc82f7018205f4602921d209e300c1b9814717fa01ac5f484b902fa30140e1802916b21a542b0851f0a422ffc20c85e7084e1a4a0c0c06b17d204745f8805f05f62fe417b8bf5018205f4602814717fa4874223904f1805017e5fa80c1023a2fc40a38bfd00d62fa400f8021243a06045fc8185087e017c06e80fd16ba1ed45f6418597ea06045fc922d02fa30140358be9038602240a38bfd055e040490e8e21095e12e48fb8c0283030304916817d180a04745f8806b17d2070c044814717fa0164157921d030a39343ea81ff0ed212bc25c8bf3180606042f78bff0726408c205418580d62fa400f8021243a10fc06e80f901fa2d748058bec818348b40be8c05023a2fc40358be90386051c5fe82af0202487416282bf17f22fcc17d8339018207fc0c284470a3e300c30f8e3082fb04745f8806b17d2070c044814717fa0abc2da844902fa0dac5fa922d063e0d645ae82fb07ea2fe21b5c17d01b6051c5fe811d17e216d40358be90386040490e82b3056e2fcc5fc820f240e0ce417d8745095e1f34601870f0dee408c0c2417d828e2ff408e8bf10b6a01ac5f4921d02fa0dac916814917ea0bec7118bf886d7051c5fe8449023a2fc42da806b17d2070c0448059055e1b7436f8ddf0ebe0d641b58bf523da0c7c7e98b5d002600141f281431bf10dae0358be9023a2fc41ac8bf705f62fe40be921d1d990d660a38bfd089201ac5f481c3055e022402c86df0ebe1b746ef811d17e216d40808dfd049b) (ReplayFast.packedGroup 6 0x13247148b5d17ea05045f881190e0a004e102817d001a2ff426a8c03099230045fa814117e20a847148b5d095e001c06f805701fa2fb40b881c10afa017c0fb8bff17ee0dd41bb8bf9061e43ec34a855f0896301430b8f4c801b2fd40a08bf1054238a45ae825f02fa12bc03586bd0eaa37cc00681850492004c1f0400d80d61af45fa814117e20a840be84af1c522d741fd8c01030a13140068c0280d7007c90e81551c522d745fa814117e2097c0be84af000e037c06280c3003e2d6433d80c11806133c2628c0107f6047403a8bef006e01ac10a839d17f503061508e2916ba097c00384470182070447f40c1800e037c0c280c08283007c90e900102a900362238755000e037c7148b5d00ae0f9400680fd029a1d9a003c00703d502d620d8ea880d7007c90e815506162fda031c4c300c3170c7c44007803e487400380bd0301001e00f921d000e0bdc90081ff000e05245fc921d037a2fb47cb8bf6800f07fc7148b5d016a48b40318bf10542097c0c2806b180a1ab41fc8bfb000e01847098bff089a071a030c01f243a12bc0a08fc4800f018c5f881851c522d7405a825f0542092c6f986bd0e2e1d7c0ff922d0d5a0fe45fd83fb1802007c90e8de100e22fbc003806107ca2fb4257815717d2072c7488c0283ff007c90e818183fe3af40c041858b6a08020c0c1810882111c5ff81851805060605a806317e20a849168181040106162288e2916ba083c1fc8184841f02d40318bf1054238a45ae825f245a410410041ff83fe08060358c0483ff02d40318bf117d20a849168449030212e40ff4185838e2fea0a4c1c90309018e72b8063243a38145ff820102922ff2100c063243a113c06e80250b963b7a0a4c14903ff35d46014149816a007c90e806b180a05241c98441054a48b40468e2916ba015c36f876f08c2106c20341498292072c90040b597ea359405a8468838f1094232418585ee478c5f440d5856609fa05acbfd01b6071c76d8185016a2fc47148b5d23e22fb4073843f01b603540688057003e48740358e79089a0a9c6028c0317fe07040468e171c2a3e6c3e584af1f8902d60ff869123b2171405a41ff81b60b7a0e3c0db05be10fc06d8e2916ba015c00f921d04e247941708283051a2fcc5f7808b04162fdc6b7837b17da06dc5fc80e7037e0aa436e872304ce47e20c2c18517e2071c2e88c050b6a07ae6b28bfc839b480c5f641c7838e395c16f41c7830a2fc416b85b3243a01ac60285b517fa113c3e0802507dd06162d982b51f523eac16f82990c0a177a0bec01f241905360e08bec8293072c0e6831a828f301c8fe8bea823b00d406f91d100ea2fb413080fb17e9046612f82a1245a007c90e86c10e2201e41af8f7f05ee0552069c3fb07fa48a205ac0ff0b26036c22682df1e060a0c2fd406b816a03e45ae806517ea114c5fb80bf02322fc412f82a117da48b400f921d16b204742d985c30b7617045fe806b18021a242f280d30d5a0fe45fd85af17de08241248df30d7a1cbc0b2920317d20c2c88e815681a7007c9188c03004239545f4406b8b862ff42d980b501f22d740328bf508a62fdc05f811917e2097c1508bed245a05c4035807922c63f0435e86c50e0e02f49188df30e62034c601824b06ea0ddc17b8e7317f1047605a80f916ba01945fa845317ee02fc08c8bf104be2fb408e8de3180205c443c411d80d6178c3448c00823303242e282570c460c441ad8be881a70b541a681f0817f03f405ac45308d101ae1fe83fb17f62ff42e1857480d30e6448c406588a639c202fc1c11f2900865f68b5d02ca017c0108bf500ca10245fc406580ca2ff42208bff017202fc0318bf101a6031421f8b5905f637845f782df051a1a4c213846680bf017c90e8069057239e202fc01f0046005c012809517fe11045fe85c3042d0086010921d00c6017c5f8406997da2d745fa8021087e487406e806917e201ac5fc811906b60bdc5f6837716ba008405e843f243a2d642bc8577016a12bc5f58e410dda1d2474a8bf30bda1e641848bf682332fe41bb8b5d0042059405c80bf1f7a2fbc2e2872d1a9e47ca05ac43f243a2d6405a857880d72fb45ae806900d62fc205ac73d17fe11045fe85d3185e094a035d21d0d4a0084351837280d3008490e805f8f6a402c17b904f17f1008616182c517e2402c5fc401f96b2051c5fe805f17d6046408d801f0892111c2208c0518062ffc2f5864b0d3e1cf200fc05f17d601ac5f482af0202007c010921d023a300c03480b5029230140be845f01ba03f46f680f917da2fd45ae8165203d052608e8c03016a017c5f5801f0482051c5fe818517e216d408e8c03016a0524034806b17d20abc00f802123da03040de8f0b17d902d6034818517e2051c5fe806b17d20abc0e380b503d630142da920917f20adc15e8bf517e647b46fd87170ebe3e6c7038bff1ac22fea05ac0db00d206145f8811d1806051c5fe806b17d2040405a922d17ea0b7415c82b3029a30145f986ed0b6a48da0f5c069030a2fc40358be9055e040416282bf17f22fcc0e482fb1ce9071e034818517e20474601805f17d601ac5f482af020214c45ff808d038e07ac60282c517f2072473341eb80be2fac08e8c030a622ffc28f8069030a2fc40a38bfd0b6a3e7a0e3c0db00d20474601806b17d2040405a922d17ea))) (q (q (ReplayFast.packedGroup 6 0x41722aec1631751156e17685968a5f2c6c592854f164514ae0278dba89b304cc09b80511e9d041e0e1810688d709d48db445d83b23dd222ac131025e1a72204c2c104ad0fd6286846b1b890f961bc905e86631dec304833087c3153c72c43db83f60e2a1ebc35720e50e5e0a182ea872b153472c437188a2031c2bc411983aa0462175c35705d61ad21b5cef709c10da67f386e907150d7e03f80ed09590d6e313868086b3140c6ff433583b2063a198c6b70c490cbe3798786864f0c9c06e856b19890c9e2b48ece864b185c78185fb0c02355a18fc67506460da4193431d8bf217cc15f86228637182c06043139626437c58a88df09f22cca188c543094909de0288bac812f025c13b8c08861b475c770430989c2042c87e42fd93de0cf4506416599ba326c0b28bba849b093435542f98bfa44c2171c33d14350b8623e8f2c85bb00f41dc919f01350b160938a1e858713cc80242bb898a44e215ac33d136d0abe57382a7867a299213fc1310942430a139c16d1d4109a60b59178801316340058603226233ac02582850011094e2e2918e849b0e1c1c28f8d0d5109260c5819103b614ca123c2470492272a125c05120fe0f3a04bc09704ee324413c8c9e8493270412383af1389091e4df89c08487259c121812302522262121c8e3024229f2120c4470afa12c41ee8e610a2102e63ab86bf07ba02e40394219a322394c2b78154842f0ce43904211888615f42ad420f88863dea102c1112101080608681cf031907fe0778049015d07de2ff8ff483d700ac13782bf0d3507360e681eb1746097466d41eb84c2096c5d041cd99ae2e7c12f8cd48397197c8518e350eea1fa40af8582838f1e943998dc10b45064e1e19024830b181c14d418180520074099417d82fa048c093892e82fb25a40908a7e829b052c4b1812114ed052e0918127124d052604a84571f15051e0fe80fb0709050659f854f169d04768a9811d186a05bc5c6411d82d2058c5bb41199b2215e2069c1d70325031630384648183162441540bd81fe35d205dcfeb174901e630285b080d713b46cf405f8c023b8a010c54521a1007e31c869280270cfc521400d83c215e2005c4151da1002607980ac800f239c63a4005881e000e2ff8f028003000402f8bf5054a0802000c007000603f4000400380be2fd47148b5d04be00145f84001800238a40048bff17da002c5fe800d17d22d7400f8bf100061af43728df31b0a3d3425785b323fe1eda004c00d17d238a422284430011000e5f6801f17e200345f48e2916ba059402f800717ea004c000800b17fa037c03880c100062fec6b3892b0b6612bc8dd8d8b0f6d007e009800701923ed40068be91c522d740b2805f17ea004c00380df0192487439786c50e62007c5f98f0d1cc62fe200fc0130002002c5fe85cb1a9d001602f8bf5000238a45ae800523c1004e00082f700262fc40068be9000e38a45ae80fd01fe2fb43da8bf480270bdc0058bfd017a00345f4800701be38a45ae800517de03f407f8bed17ea059439786bd0dca052c25787c8801700345f480071c52112422380fd001330140108c02800b084400380c904a63f3c2e2922317f90006004800117e2001435180071c522d743df8bef04c2483a002c00117e200240068be91c522d74002816517ee2fb4186832e800b02ec004800117e200140068be9000e037c7148b5d00ae37e400180351bfa2fbc17b80d2800b007c90e8b59011602340448bf317fe2fac10c8da51b9618042958692800300345f480071c522d74009800b001200345f4800701be38a45ae805f17ea01ac1ba80010d861b1403c87070e622fb416a81bd069a301a000c00b000e037c7148b5d00e202ec000800480f30df45fb406b801600240068be9000e01ac03c80048177001c0068be900f306f447f400580be2fd4005800d17d2001c06f80cb1c522d7402b87671c2e37e458c86bd0e220014257807904920f6490f406b801a2fa400380df1c522d74045808901762fcc5f5901d0e29017e07f80068017001c714805f16b90026003920f001238a45ae800b04c2097c08c8bef04222fc2005c00701be38a45ae8057001a2fa45fc81c90016385c70187670e0203145f882fb00d503160048e2916ba031401a8bef01a7084400380c904a10316004800d17d22fe40e48e2916ba015c00380df0016007c90e80c51bf103067148b5d006e034a005c00917f200345f480070192022c000800b17e603045f782130232034c35e8df3023a3ef45f8411d85f6091a08cc007019238a45ae825f04a22fc2069c00701be38a45ae801f243a01c4062c0fd03990306004800d17d22fe47148b5d04c203045f882fb0ffd030690b800997f2001c90780c101122fac00482f7001a2fa40038e2916ba007c90e80fd17da0ddc8fe8e3c81830bdc0068be90392001c06f8e2916ba015c3b38e170e02380c035c00d17d207240038e2916ba007c90e80fd01fe2fb45fa8df506ee051a02fc25f241d004e0b288fe801b001c07f817d1c522d745fa814117e2097c0068bfd0992134426c8c0100261af400380df018a030c7148b5d003e2d6407e8bed02e201e4397807101a62fbc01783e91b75004e0be800d17fa13246008bf502822fc41508e2916ba097c00380df00be03f40098bed01a61c1c0b885b322c5017e0be800d17fa) (ReplayFast.packedGroup 6 0xeb40558cea85e71e3423886af05e6167c1d683b7038e2b6408f85470a51157e19e8aa8854f0a9c1a0855e854f0a9c2f48942943707440ad4a0f83f607e41be90e90c420372506c5451e8a129c23d81b6939745bc4e58cd902d2321a4e5d16f173d271600d826e916322c419e888a854f0a9c230898b8a8a194473d41b7836e06d24b3c967131527061c49171071526de255912d0f0d26ae19e89b6930319447a54967845a26024a8c1dd09c917ee2fd89aa92670b9c1a58932918f14cc84d46f79fba1bda3aecfdd0eb91d167ee874489073f74241459b9fba166a295cfdd0a551b7e7ee86de88ab3f7422a445d9fba1172193cfdd064d09367ee824c84ff3f7413f41499fba0522102cfdd04091e067ee87808d1f3f74702439d9fba0e72346cfdd219119fe7ee8f208c533f7465f45db9fba45521cdcfdd0735168e7ee90468acb3f7473c40dd9fba0372016cfdd005914de7ee8d508a6704a4091888a8a030edc4634325876e2542153c461054e0c9429f88dd0bb61402206c4150a6d0c3e187918c854f14045338501054e11843478501064a293c20685490aca2cdc19e8a5f0a660d8c81d8609235218a2299cab31b4510364b38cf7067a1a34206865b1451103619e8a5f0cfe17a42ed8607015614fc3e88f1f0f4a11b431885330b46103411189bf9ce20a6a4b3c33d15011a3e4b385018d1e2b6c571832515ce140456c853f147623744dbc349141923763038ea48a032b8446e8501116123761db8f430f3a1eec2bf90e30c491a3e5748ae3064a2b9c347846111ba2aa41b18cf7207615242b2860915c22bcc56e86590c5338dc33f81e30fae18a41c448dd95b6196c51d868106921f4450687a50696250c0558ae1210e18c43d189aa8f0742a479245298156441c0da84030a511cd62c991508d1f38fc567463d8a8e460a192c32507b7176c1ed45fb867a262a2edc33f067a27ba1edca0d069228ea192c3db0c9a0c9461d85db0bd30cf484545db8c9a30ec4a1855f869628ea1edc995064a0f6c533832507b60cf452e8341067a0cfc192847113de2484055908714bd0f6e5748adf08e228ec1a4834b141a250c055908715c10ea630380ab05310e9e7ee824d06ce455c8b083da864b0ea431e86410c8a19242f283a70bbe470c30b869d064a1cd42fd88dd0c023694770917d08b6157a296c0270f050e9e32083a70a5a3b3a1d4c3a90d22176c2ef85930d3a138c4db45db87521a3c34885db0ce2164c30b869d0d52138c2eb43a98bd2138c2f290d308320ea42ef89b78c9a19a43258617211a472c6d8499595b61a3619e8a588bd317a42ef85fb8b26185c2fd45e98d1a26543268db10bd21a4a4cac68d0bb61cd6338873493072b8c4b3c33d14c11a3615e89670d1a18046b68fa692cf3a94349863b0be6185c2ed494d878e3ecc25549478b52192a498c64b125f3f7474546d58a7e39ea35ac6d50d69249630b8f62836f450c0db413b9fba023c09d802d1aa2245e1de831091ff042c0ab48dfa246055a46ec5930c0217ec6ab908c91b70e3c1dc48d18afe189444cc54921a921862798f3290ab341c5f3825d1a49212e12285b6905718042fa47ff98ba2dd412e8c548fe714f479f47e9a1d631ba3f1cb8904b62e1a3efc16f02d230ca3edc25d19311f565b38c2b02d2025a3e6c6051dc51f2e0a18c8c8f9302ac0c247c1894244423dac66b0d151ece30b90568f3307dc3228f2c8f2b09845e147878a8a12b23bac98313291d2e3a587f28ebb024482a474b983606740cb8c108e272a143898a8e8e9303d41c54743867a283a296c52d08ae0e9a381c1990e05173e32c85ce8def3544255435d896a12cc69841c5838a0d7419c87430dee060a3a2c64b09071214241802c8e7b308c8ed85b0887310e4789472f86820cf4498472d8af2452403847178e2e070c0de81c919851c5e38b81bb038a322a38bcc8319011c5606c84688e272a842ab8a868e232d045aa470f8a9a152c59046158c2a35fa37ec34b069238ba37cc47d09bd1bbe0be886f0252226a376cc3d00010b6e0ee81d1070e0b6a36fc6a91f1a1aaa0d7c6df035d1bae6c6810680e300cc073816b00e11b7e7eb80d28db3022c14f8e168dab12bc4658b2909ea23422e3c5c71cde45da35ac8cb11e22c7c2858b448c5f162431746ad882a000a352d1c50c8a3cc2351c6a50d46439453c46a59116225427e888e8d47142c2808a58823706440c79071023600a406c83ef09c91a860ed818e82ef142c0bb469f8a0213f443043078ce60e6418383ee8d3b185c781459ba08e00b42cd8e7c8d37116420c462787fa0fdc5be461b96f205a461b416782ce2daa30ad12b1ff517c630d8f028bdb014c2d78e5c842f03a410b45eb81c23eda0a6c14d11ba04a444945d58bd6175444445eb8242048c51e45e78eee36ca2eac5d5128a049c42f45d58252048445a42ad855a0aa468445d394920cf41a5894c860f15b41834317862e1aa2124c2490a7117462e88a3f068224922e8c34b067a251a2e7c65b0caa2b22192c593064913ae27590a084d306ec1344219821608622e6c6511d05104620891a682ff07140bf45c788823ac22e0c281219916ee1388a388b2f150c879458381c246aa2bdc4b11fa915e60cb91748adf14f442541ff835207fa100c1a30401158607988da850f084c143455f8cd6)) (q (ReplayFast.packedGroup 6 0x19241f484e4864344248fa83208e431cac19e87209807077c809424d86c619d41264bf78bfa3b8a3d9c58d17ee1eca600c67d0bc52ba619e8a1293ef2ba453f49f593ea0cfc5204013802627da5fac7d70d6e1f443b88bf492770d2c49d4bff8a06123a42dc8890682216a5fec3411311244e07b829a90b30cf448446fd8dfa244a3a4c74901010d361a6834b069221621a6c87f069a216a5fdcbed1e5d2fe62408673220242425fac41f0c4a100c5fa4bf78b86138c7974bf58c123cba5f9c5031c852de66308b7904ba315a5f8c5bd1ff52fbe1678cfa97db3acc30f4bcd818e431a5e0cd5320e2137a4b1c90f1782096c5e6427d859e09f230fc61f0c3a0372492d19b19391a763ce87bb11a118861b286208ae719c430086170d3a2494354845706ce15ca4b0cbed12c211cc4b14bed88e211bc4b5435b859e0d6a5f5c4590d4d2fa660a8c4100012abe7698aae97b314744739136955f377435541d9831e07649124205805a081408584de8ad715ac63c445f8dda314a1a9c45f06390d461a88353155d2f167a68e9b0be5096606d825892b3025c0b08b66919f150c73d432592a60c944ac45019192140446746b589ce3b7435a4b5d81b22d722f8c5930be23e142fc4b11a11e10f2408c811090614d223fc47f214907ae2cc81eb17590d465868b1106a22b2a5d4c0c90196188a0a0c14117510afe2ff8ed1057e17ca5dfc66b216d105e27888a6849300a429e8417049117162e285f496a339145a849518c8619240f08950975b104c7684b53a05614d20a0c14116a6152c5a54ba982822d5a5d2c4570d4d2d868628e70969f2d3c26f487186ae21c23a5c74b16c12e8e7f8825d19bd2e561fe8b60971b09144364b59978a2d841fc8c1500022d640cc8c3e8f07349c3c1802c96eb3d347e88f2e96bb3f3418e4b5998960fe462645cd8b2617325aacb7104b62dca5a7c0d91bc92d3601483ce968f129434885b0968b32f40b08c7e946315142a383c88e971d2c12e8a30968736147c48f2e9197466c1299172856f0adc16f46b591961ad2478c311188614da465c8cb11e12d062a1843c963334dc58c4b3f97820fdc5df49e79b0a170c79742bf857e09ba4f1ce3b1ee60e223cac7951fe62ee412f8cfa8f2b343c3ca8cee93bf341c699826117cd1fa64ef825f0fd1277e63381611939275e4f189d713be279a59ec5af21652ca65948bc2966708a45da4b2b9a56097c594cd2107f2348a387c0c901ae07f2297c44f1ce114a6294852f0e1e2caa592c4e707fa0fec69582611a0123ee07f8eea91e323ec28584f111e123ee47d84f916892c8e3018ee4964312e46a04b1f9eca3e2484c4b1da31a46943554b19963234e24d1c9a30286273a58dc0db1c3900360f0800d01b60dca3e1c7c30c552c665ec83f91a7d2bc66c8906e913333c444c8fde95af19fc2d18e7c882310442d145a18a2a3462249c7a50eee1684318849295a713fc2c24aa98c4a16142bf862b232a0a940e08de88b23403c1e08591046a1bda14cc093011e0a62543c0411775294e5698a5294f3181489444f3950e29d42798a7891cb180c7fc48c78cfa179236dc6db04a91bbe1a5863282fb1bbc0be88e48b2f14cc46389208363056c0ae91910361163e2c5858e860f0c1c87c446b81c211aa24dc49b1551104629f8410892f11e42cb427f892e09fa47ac0571bf108460e0821089f703ac8fd41f581d607d2276c4fb09da23d227dc8b509f62bc251ec3e922790f4602883d091a70ed41d888d29417114c23240a9815201524f8c02907d2282a2b6cef50ada176a3a1c74313e20cfc51e474386921d0a533c357147d29565338ad7067a2952580c1d1070d2a76880864a92272c64489833f123912460948490950f13fc2768a8690df0d2c437493d869624f252fc1e90b09293654e84ff14fd1c4659e8710946328c46098c17198122b609388ac828305042a68b429207297c48183491209289e5808a4c9403280419f833d13d128065008349144d285e0148a0b88fe43f24fcca17148a0cfc4fc45bb941616ec7f489ec96330d341a089ea96270cf45724acf94322b3a530ca611e892bae3038ee4955b0cf45564ae99c862a5250bc33d0692285a573c10b23e904d6887813495430efc5504ae3a20a3bea567c9fb067e291a50cc349067a286231ac6830fa21ddc399863505e92ace19e89ae95530444888499b81ae031c16f42b5856a266a550c58b078e1a32547c64f0b1a44523f0d1390fc12946528833b147d277e6d089de8b1f163c30a495586962552533c33b0686291211dc02b003a08ea388c711169929960fc838694c311dc29e8249021a14e24bfca61067a0d244bf453ba22e3bec29d4a6193120cfc4bd4a5f86820d344bf4a5786962672524c6510c9528e632884770c951a3632885370d1923ce8df84a68d5b1954356450d94722d1c28688f2947313cc87a4a1f83c203724c0c10d03211f860858c188f0711fc3c046bb83a637440fe46afa34a32c2356c54d1b4517a61538e468a5314bc2a6855716390f5e2a08f5085e73944179854513020f6a179d04d054e0bcc19e8a6914b229845328a290caa0d5c540878307ae1aec2948a5714c618243568a5c8a531f842a68a5e85e70f6c1538ae315b62aa451d8aeb0cc20d2c1738e3912861f443e782f315be2bcc3c18f4315b2) (ReplayFast.packedGroup 6 0x107468b853101a50aee04d81951f2109e606f80ff01f203cc61380fd19ba09dc68981e50d7e1b2c06580c316b611242228d151a2e0e847e18531083640445e68f4d1b1e317c26685bd221e14aa0f2c6c50e621afc36586c11a160a945dd8057179233a4803803b1cfe09e462f841d032a066416a8d1719a607940868fc92042112c68d427781fe342c15280f91776015c0798c270062021c07e8cdd01be2d6c2698d15089209dc68c83fb23a21af435f86c509f61d9c36587311a2207040dd81bd1a36334c64d82bb19d239fc13c81e517920b5215dc11301863b4c89c867b0632133c1ce427789a6345422480ff1a160a9407c8bbb00ae03cc613808701fa337406f82bb1c9a1b2c0f3823b80a600c42d78277047609c404e8f070836317c25088c883cf021c5dd80570ece1ca472686cb0062342c5e48ce903ce23d215dc0fd19ba07040dd81bd1a36334c15d8c9a84ef0f3413b841b2022317a269c0ff1a160a9407c8bbb01e6309c018808701fa337406f80cb01862d6c1cc892b1b1e12bc2698f15099212fc68d8c9b02ca112c0e088f5203e2f240808215186d134e49580cb0732363c07f8d0b054a03e45dd80f3184e00c404380fd19ba2d6c68c81710eba3bb464d84d3088a2e3c68b44d3837a12bc1cc80df018623d480f8bc90202134c61b475d81f22eec07e8cdd1a3205c425780ff1a160a9402b80f3184e021c06f80c71a3615f422581c11bd643b40ca81990a3e2f04669469999ba2eec0b2816b1bca317a242c1fb0eb9120e2419119005906260c484850d3109b60ef8b38801300242c6800b04da3cd41e28482975f242c4c7812110f50ca62d183288c472fb43114b9d8a8e47525c7c42508c12c860738dea94b3351c5908cb4919316bc1e4459789b613742408e868a67165c490853314b1165e2cb8953024223223edc7db0f291b3e36783491e0d287e1c8841d041e43c404d495988a2287a376c2f702861a247e586ed1d96286c8c88be519c605ac63e46ed8d1232ea22fc9590dda117a2dac01b2371001e28e800687c73afc1f18d3d0b6a344a5b4c64f21752d96345866b0bbd2b76196824c94b7296c19e8adc945f17641534887975e33e41fd8cfa90ef2d8c5b4825b16c908d611a82330059072e5178a2b145a072c443487590ee0cf443a4b139c5603b42d84a639626298a5c3c0ef21292d4602e808d0882385a5a4c64b0b5634b20f3c0eb04f239fc0f382d4935b096c5e5496789920562439c9ad067a2632388c87312cd135e5ed8521173910a621487111691072e274854f08de072a267c4cf09ae0852269c4d3099a08524b1cea71edd148e3e887cf0f1a355429146d981ca1b62487d10f1ef121e605d8878888f1b943aa84b9088e461c80c452d8a5a0852214c71116a10d761ae8d32884f109c214435d86ba32ac2588ca68fb71f6c4878b8704b6258c25a8b88970f2edc25a8b86921f243c130825f191d2e160b78fef02d230c20b3d1371816059c2ae816d1709059e605816716dd2e2e6838d3304b634924e9c4ef09ea274a3edcc57096a324c3ed8b8a971b31b45e38161194523ae5c6885c8c3723ac30d816f02c62e3a62ed19b20720a4a5a6c0191699244e0208913010112a629b84a898af258c67c46758812463c6d8436380ae01745ea40a9826202a2190c67506c60c8467b4b538a822d4a4b5c34b12d5315668a84471a35314e22b8576828f051c1c3496b8a9a25aa1e3c605046a0f1c7fc4c4d8c8a416429b4c4b8a9a36dc6d94c418a7e237261fcf471b6a36ca61ec47718791f0e2a6850b0f8530f632890b1217930de029802c986716340fb4c038a9a292a532c54f149715fc7aa906a93fb182c3dc45c58b26355c2e249ef8cf230ca439c22b045227ba42bc6170e691bb600086ed04f231aa3a2c857069621d2208cc370821104e2608eb4882321cc115887e87d3060424b43bd88221d121b0c36114c90eae2c983e908260ef41d543c3a272300c1e1494f8a0a34ba397ceab079a12a230ac72f14960d2c4a742e385c627f419f8a4a85c70d24171440d8a7e10322ccc5990c290f0e29e847716a502a61e180a886a717fc796841506a530de116906c98674274085912e8cbf024c0478296887b150c32f83bd08260a1421e435386a617ca3f3c47d0fcd15a62b4915897d7379c1c34a3d882628f20a4c14917d530be2958a618056418a504c59d0bc924fe2ce88c68dab1f643d087d70d6e1f443b88f1d155118ee11190828c7310545304327869624fa135c6070a7e105436a8ceb1e0a18e431d80a70bf209ac193486786922822291cff710ce148a611c4770fcf07dc79686090fcd25ae2a7896a975b305442d4917912e0d2c43548d392e60d2c54d450191a61402009ce2d002511fe326847e9023150440848f1878223c2467c651119d197e2cc8bac84ff11e448b412f825e09fa09dc04902750f8632f83e08bab06542ea414d832a053260dc34b10b10ba617382e9133d305e19e8aec982b0d2c8254a4786660e2a496ca47068224b2609c51d0f2918be31785090afe0ec42a6854f083e3e7c1ff4c118a1215fa604c3330709301e12b82c107091fde32787f708ee3d3c2ad8aa0980b189420f88678c1245aa0a5c4951c86052c0a6886695af243c4b18bb6877f0f1c1df8ad68f070d24440473da21e1cf2395c783005a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a60439139095e075c085805700761f0409e8d131d7e3854031ce17053a1a3a007c06703c605c468c809d1a3607040b58c5f02ca042c073805700762d6c3218647001e309c043803102720bdc18c82ed0f82344c09e80631a2a31540bc806919a6034c77d81d722721a3c88b40698062346c0e080e70332287c0348d1682f3035c14e88df1c2e12bc70a8ebe80d305e468880311a36015c03481bd030734241568182837b021c13785ef04e2347404c82b10d65018e264913919a6066450f8062827b042c3e08d130062019c66684c91b0a357c89c8d170302334c0ca8a1e8273003c613806703c605c468c809d1a3607040b58c5f02ca042c0738e4b1de246444b38cd3095e345462a819903ce01a6034812f99a6344401880871a36015c50f8ebf027a345a007c6470c86019c0f181711a32027468d81c102d6317c0b2810b01ce015c01d8b5b009204bc0ee81d719a604e48c88967001e02bc6cc81351e62128483c8ccd05e5003e62a8d15095e022468880d70092023c0ca800f043e00b41c681bd07ba385470b82a31a160a0413741bd8076333421990b8801f34540448d09055a37bc70086dd0022003c70a872304ce0f741388e5f199904e60eb8cd30112077468880d70092023c68d81c102160bdc17685a302a604cc09c838d032a204425081bb1a120ab419c818315ea148468b83a11a2a31546668fac83070ce40448555067202240c181c50df615620ddcd1103c609bc1388281050a342c1c18bc906ee07d44de854b137504be024808f0c8e190c04e816502162d6c34c88df06320bb419484af099234447dd813302720e3468a8c5519a612840978089199a0f7409ece151c02385c68482b10bde347206fc26919a5030e5ad8692813b337413c8bba80d31f0468940639b0a345a01dc0df16b603fc07980fd01f2342c6138cdd1776021c018805703763474061803b245601cc2f58ce9037a06fc69480631a2a333411d82870d9634245c7829f1a2e110472640638376347407f8d0b01f22eec0798c27018600ec2f5803101be01cc0df8d2901fa33740de922b19d22d6c031806900c2170c48c8d1b1a2612bc26484c71e9a178c1c683a51936345c289841d0886243c2038c5f0ed6380c89a403b8376347407c8bbb01fa33740798c2701fe342c06f86bd0d7e1b043a686cb027a06f40df8d1903ca317c10a8d1b007601a468985c312323d341c68d17083a110c203403b9776015c0188087199a3154250805109f61b646888d09013a33a401d8e7f083606540cc8d9d1f22334a04ec8c90b5e106c8178271013908565dd803100c633340288461083600ec04e8ce904e209d42d7902f1a11018e0df80631a3106fe1fe83fb1a2601a468a41bd838206f40df8d1b193634641fe83fb1a263bb468a413d81fe342c0798c2701f22eec0dd8d1d018604f410a82218836118210ac7b104ea17bc684413d9a2e04f410a8d14827b04f468c86bd0eaa06ec68e80f91776015c0798c27010e03f466e80ff1a16031c220917709f612bc2588d1123ee346a10acd17027a1afc36581bb1a3a03cc61380ff1a1608840348d13042a0aba110c1bb1a3a03e407e80611a32337443c89c309aa15f468d413d81fa33740dd8d1d037e037c07f8d0b01e6309c06181e518be1b0c38380c7044207c40ca8199027a334a110c0ff1a1603f41bc8cdc83cb1afc365827b1e0d06fe0e081bf037a346c6888c9b098a484a061c0f91776015c0798c270062021c07e8cdd01fe342c06380c316b605c40b2816b0d32346462f88ff021612bc26484c50982132c68a8c551a36070413b81e50d7a1b043aa84fb0db23afc1ee8d111a12344c1c6841304420144016427781f22eec07e8cdd02e234640b280c702d6317c47f84c90216079e3e08ccc83cb015c07c80ff01be030c03a8bc90a560abc1c682cb1f5906ee07c8bbb01e6309c01880fd19ba037c13b81e51a32079c68d82bb199a06ec039827982ca05ac2628ae718bd06ee15d8d150892079c68d80ff1a160a9407c8bbb00ae03cc613808701fa337406f86bd04f21d9c0dd8cd28577079468c81e71a3609dc68980ff1a160a9407c8bbb00ae03cc613803101fa337406580c709863d9c16a83ed21de36141b885b3071a147c68b8695088a1074386840519a61db43b782790f2e1b4c2f58613042b0b3c78041e783ca346413b80ff1a160a9430480f91776015c0798c270062021c07e8cdd01be031c22581c11f9239343b38e150d821b2c38082bb199a0b5447a81e718be067478382cd03e1079e07e8cdd038203cc613808701f22eec22580df01fe342c15281e51a3209dc68980571f921b0406386091c2a0aec66682d503ce030c5ad804f073a326c1f184af097e131c80f8215020200b41d083cc87c7357c6c283cd9a2e3bfc1388dcc873b032c0638ee885ab03e407e80cb018e3ba40b242bb977633742c1816502d6317c47f84af09920f8c68a41e584ee344c07f8d0b054a03e45dd805701e6309c018808701fa337406f83fd23a21af40f28d1b089607043b341e581be03fc07c80f3184e03f466e82771a262eec01883fd23a2079435f86cb1a16032413c8cd3033211ac04c8d0904e23e1213cc6bf0d961af413b8d1301fe342c15280f91776015c0798c270062021c07e8cdd01be09e427d87671a2206f464d81130576) (q (ReplayFast.packedGroup 6 0x3b5468885c30562347204dcbbb1a26060c0078d190afa0ff446640718072326c0b2803b05460a7c1528d111a1234740498e8e8073004462f916500e22eec01c806880e3362c36180b70022317c02b8d13007e003c01d8067018601ca02bc1830382004462f800f0332015c64d809b22ca380c6c587050d86034c14e80b703e20dd40768bbb036601c2069c18300ae326c04d801118be040c0888d1708860704046800f0eb2407c0738d0b1de62eea04dc4af0972069a02bc19901da2eec0dc8cd30122075c02b8d190226147c069405781ce015c0888d170306110c0e0808d001e00ec2be810f01362c82089ced71a2a03b40dc8cd303c6044c0888d17072603b45dd80e700ae060c22181c1011a39343b4840a8227044c0eb8091002200ec14e80dd08a6347415282b10556342c6888d091f2217040d741b99776039c0088c5f00ae06640888d170306110c0e0808d001e148439685790df61bd403e8701053a07c41ba81b385923b6c68541a7925634520ccc01118be06540ce8561184d04b60088c5f1a3212340888d17001e326c0818069083a04b2083c05707fa039c6eb8106830705e468d40e381c6039c5438c2682f300ec6ba41658dd2342a09cc1132085037e0088c5f03a2075c06f8cdc822300ec226846316b6109a087c01118be00cc007844d089e345c68a83fb0962043647e8072821710bc7ff41098022317c00784af0992278464d40398022317c081819d0072003c8b286e71b161b84367812a820f00dc8e8409b853a0372008c10b0022042404d8cdd0a2e12bc0838d130076010c5dd803716b6359468a810d0d7a1d5475f9177087e345c2138462821b003c09c410b8076010c085409b8136004409b409b807601fc5dd80e7021a334c04d810f0d7a1d346ba846108d223dc68d844f1a2e345420d914c821f041c689807f177600dc007810b00e5026e0838d1300fe2eec01b8195001e026a086c1071a2601fc5dd8037032a003c0d3809b984e043404d86cd0d82042c2c1410d8076106c20e91271d8a1a3c68b410b820e00ec06141099a3200444738fb11a3200441894107820e00448884107821e3454008800f0222042c0868d9d1936334c0e18109095e041c7018d8b0e0a059468c84e10cda2a040bc8bbb1c3633742198c270332038c80a41798d86003c1fd85830866309a0b2c10900222d3428e8b5b0cda055e2d4910e821300440858c9b021e345402881090a2e3462084c03b096a296c1fd8108821f01440088b5b1cba055c8ed810f02ca162c693910f0cd62cdc2d0416587322dd20abc01100a239741cc83cb0c062d6c6ac40e19dda3d3c6c94063801e15c44748d1a8023118400880631a2a055c5ad83110c82192423a8f6c80c7004413f8d1901c2344c1888f4f08ea018a070c0e119ba004468c8489001e10cc21283c1184e345c1c9816501da2eec1fd8179054e0904257826d1a3505e61fd813c82cb109468b83c101c233740088d190836122401d8c9b02ca0fec0418bba82cb12d41c9800f054e09048bb85c71a361d6c28f84510aee362c0ed810719a5038600880e102af10c4772413d91fa160a070cd19001e344c1888f4f08ea35f410091671a36334c64d84b30dd615ea008c41b0912003c03f84a11776344c01b801101c2345466688db0ea61b1c09cc58300e6309c0748ee71a150386227906e8023344c03f8bbb0076337400880c39aca3332031cd5f1a2a0fdc52d84b50962326c68d81df21dd00460738037001e01cc35e86bf0dca1d3c46d83b91a2a0e34008844f07da12bc26487b71935003e0078cdd0076018c90e81fc80c7030c6138063177600c4070803b032a11a4230843f089e113420d8d151a2e026c1c986c90e9a101a097c1370266044425240c388c210dc0078cdd025e06b4061412f801e337401d81fd00822eec02b85611a26003c66e81b9039e07540e981d119a6346c6888c9b0112058462f8ee703fe342c20d842b01d20a8c68b839108861b5c10741099ae22eea066ce49185d003e007809d80c62eea034c041184d018e01d8080801f078c033816b02e2059462f8d190216003c03184c912ce055c4f780d907e5018e007806703c605c468c809d1a3605ac62f81650216039c68a806919a6018c0668137091212848098d13199a00dc1c78133030201246138199143e0b7468b841b223503360ee8195019a346c0e0810b01ce019c3e08d13199a04bc0ac831f05ee2f841918c790ca619bc28c8cd318aa346c0f1849f036612240ca81dd1a22035c68a81c101ce015c0338a5b096e060c0dd838f006e077468880d901120704073805700ce084c09c83df02121afc03a8bc905020b6a084c21319d2081c015838f1a2202240f1874f002a236c1dd81090836167c20c8f930f5a345c6858383161d04e63ab8e150e9e385c46d82a308363e4c685412f80ce33346898c551a2a042c5ad84af0982132c0978c27009224c2031c06900ce078c0b88d19013a003c0b58c5f02ca042c5ad81570982447c0318c27011e01243c0867f1e5641e42f0406399a6315468a8d1b0382039c0cc80310216055c257808900ae00ec3e0813d1a263afc50f8e1500c6345a034c06703c605c468c809d18aa346c0e0816b18be059408580e703ae3eec61391fd227212bc68a810b006201a468b87c1027a344c8bb841d1e1d) (ReplayFast.packedGroup 6 0x1df44678187a24a0ed44a7415d8b4e0ed48e7912480c318f4494400f973a1182006caab048a003419988cb001d00360308aab048a19942d9910315ee050c182873b231644940068ae080c32aac1a48a150c0a0914332910315c201bc0309125024e141438d8223030e34bc0ae877b2092161c3b986b7173a301457741878692285430283ad075e01e45778da712510576697877d209218dc53c847115f50186289847502b9003645d8b0715562bdc00683d909f21bb2006c8bb001a018209ec22b136904964a08a4281bb08ac3d28f5880c3211c03090e90cd20d2450a892906860e9c56a406195ee2aac0a18061234a32b41a880dd02320e1a06ec06115562bdc0a191a5195a0d441c381f9167101868288af71556050c4a08b0d15ee15140308afb0aae06c465940618786404c2b78cad196636141a8869714b211641c2838705721212006d10311762aac57b8143108e0d3c8c683030e761d043d2918b0f0a0d2c892894b001a32cc0308b0d1ba62c6c1b6855715f611dc8098c79027a117406e8f5f17d630d465082c1194a069409280030da23032030caf721322b840308caf07b2470c583400d95562bdc3338549001a35dc27384bd09762b8431883d9160e176458287a31369060e12281798006059681c8c0682bb4714230413d830e068c5f541399a9a36a2096cf3108c104ae0898864822f0d240394113869601ca088c78300e5043e1a18072821b0cf4039410b83421b52083cd7706fa4142082c6a50c062da41e085ab095a3ecc0974073820a225c0398460820b041c08281091dc6216a082c8890c020412084c461111e01cc44b888b112a226c44f8cf11fbe18242a4854d0f32224a039c85b173a01ca083c93f113a222c083889b0cd2225444c91cf111d041e110888c820b0cfc43f4103943646341c440ff8046005c11b40e999ee247a071c30b02b1037e299824307b22242069c04f237903166e68ede8187275c4e340b9940e261c4be822d134902de4c289e5144a089c5514033882200ca05acac1157e299455e409b824604845154093918e024c04d8a4d016a29fc53886850fa21ddc4fb83af055d02d605a85410ba502d646385fd1e8102762388522813711844c585d2812b11dc0c48c231e4624ba049cb690ba501de122800280e721fc19f888880e3316c634825d17050166862805880d3008c0498017012a08fc30085f880c745a45ee40399c56244a019c885112e089c43e401f8a8e2da42ff8ea51ab6453c2b4856b003e07ec06e86210bb9007e2ff8547006600e46ad85691d4a27042a3914f003e03fc02cc2df0bb6383202bcb971996097c667403ba422475c873403987521f24303910720c23574159856b0d1d00ce5b4826b047100961c582b7070d00762b68e96800700ec6b28e2916b62eec0018ccd02161182001c01118be00cc00e8195004a044468b8d15072601740018cdd011a003c5ad813d22ee02e4613875f0dc206943638cd300ee33d408280e9002a04ac6858225073e33a40258e98803b000c66e801d03a200ec0fe40258006337400e81d1007607f4257800319ba00740e890430272045c0ad800319ba00ec101832116a6018a00ec01118be088464d81030222345c68a83930882003c0bc8d1b2032406c3734003804a015c68981830382044468b801118be003c04d80690006309c20e901100e21b34365854b1c0602dc8b28d151936113c08481d71d71000e02b80031a2a01cc0208ccc8007009400181111a2e060c22181c1011a00ec5ad801d0992042464d8d8b00b200e403e40738006004462f80571a2600fc0c181c10222345c00780e316a21b04039406980d2009400181111a2e015c68983910022317c01f81830886070400780c3184e02d468a80e316a202dc3608769080a0ebc039c073013902d60888d17088600ec5ad801d02121b9c3b480b50809030e1c8841d202243c4202401d9abe007422780c31cd23aa2061c437018a3d2205bc0030222345c0c184430382023402e80e31c99026e03481111a2e015c68983910306004462f8cd30a4215e437f876f041e10741d78c2704d22a1a038c41d03e501a600181111a2e015c68983910022317c01f818308860704046803b08c211a420d844f1a2a01740718e171c9a1d4436583b9202201a4666403981ce2a1a012c0030222345c02b8d130306110c0e0808d0022317c68c848d020e2eec0128cd30072147c09690710f0e01c41fb8e931a2901c60c18d190afa2c5201ccd1900e21e240088c5f0222345c0c180571a260094669808d088607040018107177612342be8391001e00ec096809b042214443c983f70ed200e204dc1d70a9204445ad84af0962057468a844f1abe0fcc1d18f6b15c64502038c1111a2e015c689818308860e4401d87550e9a15ec01cc405016a3452012c105032e148413986e30af1000e04e8067004a12bc02b8111007600e4666844f07e6170c00184648073015c033809b004a12bc0088d13030600ec01c8d15089e357c23184970a2d00e6007801118be00fc05b80730d7a0a740888d17088600ec68684470b66326c01c807108a6442c31182a680e3347430682ae8073044468b81d722fe037a012c0b70022317c02b8d13007e044468b800f0072326c0388bbb0136009468a8ccd0219009614e803b089e13246af83f3004a))) (q (q (ReplayFast.packedGroup 6 0x4841a088be844b25d44b8886d08e6043a0c4c1130d16047c32087b51f622a240c48b3519da072e1a5896c83133ec43da81131512049c47641139f621ed408f868b0c8236fc05a81130312072c7558460808f3bcc023838a8397060c4e74189839602d43da8dbf02ca000c1228225056a062408885fa844b02d46df87b502ca000c1228d7714ae072e3da8dbf02ca08940e58113016a047c3da8d771f6236fc001824512163d148ce857113b6350c27a87448397044c05a868b023e19043da8fb11b7e33b4892854f02ca000c122887b134613d40e54225822602d4345811f0c8235dc1128ced045a2762112c0b50f6a35dc6df81831221044e11281131aee02d44ce822d848a05e63da8dbf02f1089605a87b51b7e049c0c18874822708940898fb1151601842448d7720a6292c542822d13e60cfc51f422d98821182089c127044a02d47d8811311dd089605a8225024e12243da8fb11b7e22c418983d910ea09140018d3f04a610247b28d34844b02d47d88dbf00c213a42a780730286072e3578d42822721d412285b706ae025205ac113045a1ed47d88dbf03962af489288a309ea02d20e5c23b039608b47d88dbf024e229411288a68477044c0e587b51b7e2afc09388a88227072c08f868b0c821ed46df8ced12761a2c320811f1b7e3d1467681cb045a194c7d88113127a08de305896b0f71072e116868b023e194c3da8d771f6236fc5198a350c16072c7a287130f7108b66bb8dbf146e0c9c6bb868b023e36fc51b864119da22b45614225824e36fc455854f09d2292a0e5c7b51aee3ec46df8a37146628d430581ca825331fc6a58129076a0ebc4358c3b11a90856138864d08363104474852d17ce00b43d8804b1859084e27a83e0842308447f68bce84231f7c3f4420f9c5203f40b34203840e2e1410181630fc5081e3ff8b5504c2097c628405780ae2e6c12d8b9884072e147f641ff88ea0c220feccd9173e05bc62241f59842258c79b41b381da01fc79b4113831224e2088c4f114c9042e030810f08de11cc53e8a930ca214f40858f4b13f5043e27a879a821709c4567409d8b9640ca04acbad10ea025445e806b00e608ac088809d09ce1934300863d1fc23b8c45988b920ee22d204ac095117e230404e800d02162314035810f0a92153c2a688b71172144c45888b5022622cc85f83af0f761dc420f81f51759044e006810b118a043c2a788b70a9a22e423e85491e59043e085865d1189027608588c500d6230408788af1b7e2284330809d117a044c2ec89fd117d044e04e88bd00d6003408588c50a92153c2a688b7117219b423e86f909b614ec2ec8f4c813b01ac08788af1b7e003408588c5013a15242a7854d116e22e433686f902263bc41eb885e813b07fc45a809d0019042e0068bad0222230403586690c9a180461d8fe11dc622cc45c88b5116211c486e83af09fa152424783310d4d02767ef88b0812b1764035c8b100d60032004cb9d001101ae4618095116e13dc0d987d90f4201ac84f88c4812b025445e88c3013a22cc3f581b30fae1adc45888c10c4a18247978403001a1f5c35b862b0fb21e843e887710a1210842c283e5021506ce03588c51c72230a04ec095117a16340d988b50c0601ac46288c31c72003404e87e7117106ce04a88bd118601ac46283c108ea150c0d9800d1b7a1f3c3ec8d550f423cd46e788b8812b2eb404a88b3118601ac4628e390fb21e843eb87630fa21dc43d2800d0c5e22c204ac8c300d623140398349110238e43e886550fde07f404a88b11172372400641fd815601cc3d288b510ea08ac0e3848b03f901ae461806b127e22f2035c8c300e601ac3e98349182a22043e68af30d0901ae00688c30f7a1e7c035867300e60d2460a88810f9a2bcc46888c084030b44315406b9186003403588bd116e01cc1618201116a0d2c42f87d10eee2da445990d91161080603588bd00e60d2460a87cd110101ae461807300d607fe03983491102017c5d6406b916e196445a84ed08de1a0c3e88777092201ac42f88b30692220405581fda10e00320fac403222d07ce1a5886283cf16345a1847f16e9079628585052249077e5d78123024e24120eec8e107620ed4280895d024229aa0ebc79515ae0fec5de89ad1765055e02881810266055c7df41d58cb60d6a0e9d03318b9073e23a83aa838b164c2cc41c38c0e10f20dfc4770491038e08a80e2830f310c0c341bd81262a9a002c619000906ee33b872a8373019c5d1411b8d42046a0d9c6b511cd014e0298b3c835f0cb46e341a780c2068619e800c80c311840308a9f127e2a6c5b4892883332da4230406180c211820cbc52b1e7906261a0800c827b163400582132366393c67541258456169c40382f4801b0624892813d15c200345858af30d0a1f443bb8a430696252c0098b9d15de0ebc4a788ba801b04f42ec8d4515aa290c5838b09136a04940c49125027a193c5708847117601bc093800d0cde0cb41268b0d032e0b1c1c587a717622ddc2d5890e832f22ec570806f024a099438e87c5217d04965218125136a04f4113800f142906267ae89290f9a04f20c3c5430b2105763748748827b22ec09e8b0b15c2143c582846114861a143e887a50eee061c2a189b50456169c3169049075a047c4db413d88c22c1457088bb148604f4521815d0f56) (ReplayFast.packedGroup 6 0x6e08f80111b7e353c10d82552066095c81c801b004e00ac06480d701b601ec047815503a63ebc441845f0225016e0238dbf00b6353c12a903304ae40e400d80c9011e074c37e408f815a3a14057405b825619b40238dbf0c9a059402d8169011e08fc10890fd09c204540e442119c3212046df80111d4a08141aa84dc811f05a46df80110cda08ec71482070702023c87e86450422059c0894211840e36fc0aa80d701e2177c16f91d50c0a053e21c85b0811f03c4047866d003212048c080ad09b6053c16b856482d3177c6df80110cda08ec714816904220e04326825305b2093438a824884a736fc008866d047638a40b48211070219344cd8249049b16340f04249a1fa055423e8d5302ce1d2c47542119b7e004406783810cda08ec50b864d0bbe16bc2d581e121fa08d423e899b02aa354c0b841e189022a720b4cdbf0cda08ec714864d040e05a412081e109ba136c324821083c319b411f8dbf0476177c2d781e11e3243f47698ef702e1078633685ab1b7e285c326880b052e0e2411a82bd03c22fe41b942418cda36fc6b48596847f16b42ef417182ce22c40b888ea842319343368dbf0022072424082059d0e07966ee838883932d2487e41698476081c063816902aa120408a8b4882d3031c10384e10c9211f423a8d530392083c458816911d507262d78eb682d303f45ac405b825619b40238dbf02d2358c02d4169830204dc1f7912b08ea2d3a02dc05b1b7e032c76c8dbf01cb1c540aa40cb818e032c3a38154818b44840aa405b8256011c0b48f3702ca016c008820502ce0df41c0861b040e0844151825f17022dac0e480c501de012c8538b87188235a40f286a3020e25545c140c59e9a2dfc5bd800101ca00f420e80c504e2362421f906e840b011c0b28dbf00e60d2c475417197d22e5460c41698cda00446df864d060e15d41cc80d10196036422d816902e2055426f86f908ea354c2f6820707020dec0b38b79012a07443a584391ee23a920e8c87110b905c624084df022a251c81b41698b6a014410241658256011c0b28d67002203b43368dbf04762dcc6338c6507f622c40b88169188e30c41c08e87040e16bc81b4165825619b40238dbf02ca38a407a88b104762dcc633817102d2311c61881d11cb508ee0ff813682cb358c0b288b11dbe00a40c08b7318ce05c40b48c471d0e30c20b2cedf0302318c5b983fd18cd04ae02381650255072e52485a90e5d059652d81cb008e36fc0378165047e0914714811f1b7e090412a8257004e056411d4241978605b40b18ba114362e2211fca2d024224da0b2ca5b00de072c02380111b7e38a411f818107e216d412a8241048a059451642418b6a04dc52d864d01ea2f0c3438cc70a16055c5d580610d4a277211fc06f0c9a2e042858687158e09145b9825722f608ee387816682ef07a40bb41cb9512011c0e542378f2a05b4103422d9d0e089608a8d268407080c3ca41e78b26170c27185f283430cf457c4113816a01ca088c69d024e179a05ac33d0129011e31e84608023044c02380111aee3ec46df80b5145a28dc514811100c102d602380731b7e3ec46bb87b5016a00440238113034205e4546899114ce212a0bcc14302f1068653485fb109606261ab8a3a8227011c00887b51b7e044c51a417987b213e47e58cbb232231f2023c047002236fc15a8179048a2ab20c1c34912f905961a589368227060c15a4047808e1184089842f1d49044e2188460808f004405a868b0c8235dc7d88dbf008e044c5648165159a16244d487a30f561df45658f57158612942a2832682cb011c7d88d771b7e044c56480110f6a157c1ec816509e22b2a0b2cb431a7d044e0238dbf0abe0594008860b008e02d434586530c821ed46bb8fb11b7e044c55e84a51e9e151411b8ac68227157c0898ab9075e34f45d48a0a82270d245028c41158e044c5624165802204440d0411389fa312a023cdbf0f6a00440c180470bbd042e61d897e81eb2ca459f83fd07f6347a061c3f107e600ac12c40478f6a3ec402380c31ae60be2061cfb10f6a011c17c80450715011e08985fa80231a2c31f87b51f62042c0088b65008e059406180f501ee0e2a0b2cb2702273f2c58c40c39c160d2403c8a22808f030c6df8fb11aee1ed405a810b00222d94023868b0c7e190455b8a5b02260d5c57241139baa3d4c3f28b170e6618ec5a340c38f6a00445b2868b0c86079c17c8e2b1631011e5a58b57165a13c463a8fcb00fe2c62008c01102161ed450c40118c9a0624008804720fe0f4461d8136808f00440c48047016a1ed46bb8fb11b7e030c6738159023a238c48088f91eb623b2061c0b50f6a35dc7d88c41022500460c480471b7e1ed40b283ad016a35dc7d885af018600442308c410ae205040384011844a15c40a08010844b29e4620915e83131ed405a8d771f622d940c491d48023004467e825d17b5062629e84a3022715c40a08c7682171ed40898dbf146635dc08541138f6a3ec454440b58f6a35dc05a811303120894085caa500c201cc2a7810a844b089408987b50c9a090c1168c3b143108b611281130f6a06246bb8fb10476238c48088f909d2153c116423b824e2cec892854f09ea08b67d08d42844b044c3da811f0d161904676892d023e1a2c32081130f6a35dc7d88f45028233b40c480b5044a)) (q (ReplayFast.packedGroup 6 0x118200dc875003603940ef401b803615842fd89050cda21d46df80550052019c4c78505183203f4120406788ea43f404b84e080ab0eb42fd83d51ace17644cb805501ca263a02ac50509261d841ff401b8bf638a443a8dbf1e6e263c0ef8505170231ec1da83f9132e31f42ec844f08d2032c1074001808e006c05680011c5201c46df85d900aa34b4033807280ab01c46df866b00aa191432385bd0b7e41d487e81130d4602f43ca405580e201cc6df866b0c9a01540f08067a43a055472d816680ab018403983eb0b960154008807100e6172c0478dbf00c2193449081e901ca1a8c2998067189d01c66df866b0bb204dc0ff87c707d6172c80b806100e601562858e710f2901360f48060800302b400d8047000238a4335864d009a2fc402a847500e246d4028831108c101c6335847509c2172c2ec801103ea023c48b405580aa17644c1813700e201bc5c0850512c901c62ec891680cf0e0411685bf040d01366df8055009a1764326813700ce01c47698d2d044a16fc05e820680e341ec240805a80cf16f4112805ba43a0552026c0550cd617644c18dbf002227c46cb853d009a3a34729821907120b1c1a5891711a625e44bb87c312dd01360088d970a7a150c23a8dbf1de23cdc39781f51d4e468c0268e871da62abc4f1874b00e225e44b9854d12dd015633585d91b7e193408f88e118423cdc23a8ea7234643f41788d86800336fc00d866b015a011c32680c5000214cc02a83b503e6048419e894480ab011c00d80ad0002020433585d91b7e27c43268067018a0d2444180552156016c19e8be3174e05b404a40818cd617646df801113e2193403380c500ae0d244418055215634b4115805b06fa3a1c040915d17be2e4438c82fb04c502063358dbf0c9a031429983b512450156008822b0692220c02d8533177201541c0809f176a03f4040409f87920f3c026818480ab220c299822b173e05b402a80810b4e2ed43d583c9079e01343be8b63033a02ba040c3f71aca2eda02acb9f02da14cc09b82d9071201541e78bb5091a07744318c41014e0cd45af4055814201541e9829a80b7180401c40019c52011c00d80ad016619ac1158067038e1c6413282cb05a619346df85d9018a04dc4f88b71170208e48558b7b018e3104000802916fa189c5b686b1054e35ac5c14001818e00443268dbf0cd6176403380b3018a04dc1158b710472310420d8d2d038e1c6413282cf05a60b1c1f5846900b641bc90e834b019200045b780810712063404f8b6b02ce05145b640c780ce00443268dbf0cd61764062813713e208ac5b890ab16f62e040e38719018e140431383eb08d23a04040820e818b037423040b380ce36fc33585d90c9a02cc062811f01cb308423040c5855e08ac0e386f101ba03141d8895f11ae05dc59840dd88ea30842a181ff11e616f48da40c5836603143e38157176903160fa8b7081670abc437822b069616944b4406780ce08ac6df80110cd627c42ec864d016622c406280dd08ea308479b81f523460eb487e83eb0b9616f43ee808f05ca08b4092816b03f903766df853312660d2c4a987370d3e255a063c34b0649031609b81ff08ea16f4887813309b2014447983110d22079a059c06f175902be4318c4110d21a7c0a540ad808e174204dcbb9176a0fdc6af8bb6811f059c1c0820280330564081801923a502065b882651a5a0b1c0f2405b85220202014cef106d6137200dc0471b7e1934095866d00b6047c00d80291c56023c79b82430a66015c12280f5061a3b7a047c5af0bbd02060799095086a3a9202bd147013624d4093891a805300a402b808101e20a3c2ef82f908723a92040c029023e19b46df8081011e42d479b8439018e055404bc1150225023e040801b005201043ca8dbf048614cc04791470a0a026c49a408f827e19b400880410f2a19341228665011e07341c4816d069e377403982ff0902045439d873f0c9603743d4858711c216e42d483d501e9023e0778d78810319b408f808f048636fc01480410036080c0398df70cca0b9c122805701020e241a783010e76037447086050b1e15842d840818052015c07785df0c0a163c0a791d480af00a4020801b023e36fc02b8795015e220c04b80ad01020732057cf37184202ca040c081110502b685380191d0d02060b6811680af00440208dbf070203c4056801900ae266c0aa4057823e059c1a640298dfa0044014866d1b7e19342ef860500ae02bc06282f9010216343258019078a11f45578b5d02a9031616c8dbf004e0392040c0110cda177c3028dbf019e193417c858d178a444c0f0802c80af004408f86e90702059c5d640298052471c2ef40298036047c02b8029069a080c040807b0192271204bc203022d00a63268dbf002219b400d8057023e02bc04b8027003200a4240811304de01ec441853301b61e541f7864b15ae16341fd83f711c240dc59940979de23a1c55781551bba031406b80c7116202547d3808109a21d2c0e881d680af006c33680111b7e025c0578057040a047c336801900f61e54089888316ce0cf40b7807282271204014801903963cda02bcef1023e0254062801900f61e540b7805716ce245443b40c59d0e05540638081046e0732057c649022a475c06290fc812f047c336808f110630ac04b8163022d023e23a836f1e6d) (ReplayFast.packedGroup 6 0xd630380390c0e31040198031005e00042578035179a35d201ac001095e00446df80350bb21a1c189803b007a466c81c8294807b006400084af10aa23a40a0852907b201bc7e58be48077006400084af002236fc58e9051163e19d41bd87da806b006400084af002236fc32680350cd22c74828857321320dec33a861d00761f6a01ac019000212bc01a84af11c208ac18985331a0e2ee403788e8806f12bc239814d12c100d601a822b08520c4c63f4035800212bc62d8c5911d213bc27a9124806700c4008854716d200cc7b08c4101560e040db8d2d0f9100ce05a8011003200bc5b48dbf000200c42a384af036200d40198239024e449427a8c9500aa050c1c08a0317de2b02019c22704560b140194035847212bc01b831318b100c6017813716d200c42a3907f000212bc6df919100320c4c125807f11ba00f45dc8d03006a0fe46af8d04807b01fc0218032806304dc7bc8f19173a34b2017c031007a16d401788f1009e1a92017c031007a16d400084af1b7e46442a1835f04fe00643e3804d005e23744e58043844e281c83482fc805f00c401e87c7005e2bac019402f84fe150c1af8001095e36fc8c885b5009a010c46e802e809b006400084af002236fc1c0870f1b2209441f687da808711dc021402f802222c42da8001095e36fc8c8854306be09fc00c8375019e2604021847b093614dc09d809b005e357c5b087db110e2c948cd8f7319b233446128c290e2e1c0a021c5430c9a3ffc188403d9e8a00c42a184a708f6064425683c111ba08e400084af1b7e43841af80191d4a10ec021803d140e316464a8bb919a230940b0819b10b9010e02190690169010e11c84af1162260c15385290e22050c0b38119192d00c60188ced0f0e283421d8d5a8063150c0008031008623744d5404389f202d2018c04305ce36fc2a18001095e06c45b4835f00322bac11c8031009a41a4019404d992a050c05a40318472047c00c89830e2200c409240439b7e2bac500403d807a13e420b403d916213d455a4037845627e201acd030063004400084af1b7e464464a819500320dd45dc80371c4a33641be83810352068c67f879519f63094668919b02fe33ca014c14303722e4a00cc00110ea00c400c80670086047c01e8875000236fc038834b0286264c03081e91b520cbc0b94019807a00d40148001095e36fc02690e11d560062026c0351e8a019c138803d002221d400083750102050c0268c3906fa0e040908aeb196e32a43fc87fb13260a8c2fd87a7172601b403a817b1bb210fc74040758a4a0182038c34b130d013661c8121009a3232033c0291205010e01a864d0a7a3d2a01ec02910b2241201ac029002221d400084af1b7e04dc0ef89d3006a241c482890d1216050c6d690db18721524488830f20a100d6000887513a600a40ef81371b7e0d2c43a84af130e01840a181e91872286c6274019800212bc6df8159143600643f0402990ea0004014803189f217ea014c03117ee00c42ec802910ea00046df803d006a261c4cc898f028612bc2fd83af1f960f646a48cbb1b3a056201acab3000221d401e8dbf0062176402182e90069010e3318667134d00d6093882f0efe1ce417a877d067a11bc2ce81950c6e083401a8143133d00d61a48127105e1dfc39c82f50de61dec3b9817302ea039c01a82310e161c2436686bf0132108c03a403d806217640148875000212bc6df898d134200f44e64031805200c4439403d9392049c0bc85fa806300a400084af1b7e00c40ad810301b23e72018c09700ce06540088dbf06ea3234018837b195203ac021803d192a027c0208b9300e20a243908ca2807b0dd46df80110052025c1bd8ca9007a09c40ca87bf1c1632745c9807105420a44047403d84e232a40ca80c90146303c04f8c951f7a32741508d95005e00f411e8ea71971027e6078ca90446389c49282928087025c008803106f632a40ca8dbf06ea08e464a804301e6303c7048e27053e32748cd8ca28087025c11c8c9500620d3c0338e0f005221d40008ec508ce1dd44ac84530426426405b403180ce0e24018802911f500c60338389012e32340ca887504e20b64018809f192a02844cb8043172601c4073828f0506303c65180990416409a021c8750106010c3c38c39024e2752050c06707120b64040809710ea000405080410106010c607878719723f5c1db841d13a204e489240a1812e21d40338389013e325416c803104e2323465b81951726039c038828f0506303c65180990552082c36686c90e161c7c117407180ce21d40b3809700523b8c83f83d100e1027e16c8d2d1c160a340b38ee31ef100c60178d71172600d40188c950516303a04bc00110ea050c040401b828604fc05c8ff119b2010c0af801a810336fc04b4067802200a443a8001095e36fc326837506fa0e0450d81fb00ce02040a18097a28a261a040c271032a32dc65482a3010232540228b931d3a023e60e8c0e81030a8c0ca88751c12303c02081a9034a0e7c1448b93190a085c5c64067895e286c0ca88750472019c64a8cb719520a8c7048c0f035a06a405884ad00e3091c65c40678286060c4c34055823e44cc0209028803708e461c8c59028602e2000c0010036264419e89b08037000400d8c1b08c20004014c64d0215006e23080010c7a006c09b890315d6)))) (q (q (ReplayFast.packedGroup 6 0x425c41640098012007c33e884d067a06f2004c7d10f1a1dc400f8089011a002449f803504e22034018909300723b8c53c833d007900d601d8349003e24fc3e88829101e1fec2c687270f1a1c9400f8089011a075401a8609044617cc230812d082a00f640f8f1b104d00260048349067e204a004c0230076424c3e880090082017c19e801f0f1a1dc4044808d010e20fc78d88450a82003421084ff007a20f2020c7d10012017c04680890f1a207c78d88270a821dc400f808700c2108427f881d007b3d0c0558415075a3be201dc809067a2012004c0310076204c004833f100900263e8801f0f1a02240468009106633dc2a4806100e6149c1fa882714f21fc2004c7d10f9e35543c68771003e0214044808d010e01842108f27103a0024413403b8fa200c419e8725100600ec4048227006900ee19e877100720d2c3fa4039973a3c7441e4037867a214a01ac087011609f200fc01f207e205c019c33b102500c6424833d1051008e41d833d102d007e0d3801f004600c40198035207a0d2c19e8001006e2104289883e806f000425785171dc61fd201ac00109ce023440f85132112208a019c00109ce36e4019807302461fc401a863d103900d600084e7011a02243c583af103100ce04680891e361e3c3bc8839067a1fb2018c827067a211200fc01f004500be0ef8874803f007c849402390620cf4428401f8c9a40f47f04017802e008c7598691047a0a6200dc02f00360bbc300801f1dc604ca017c01f0c020144027804908c22d0420789be803f007c23a819308c100b62fa869b0bf1007e00d82ed05de180400f8299005a125c230401f8036191c00f8eb300d1007e00d864705da0bbc00f8033005a070c01781bf006212a428984c3227a115c01a913b0cf6178c3d98617062d00d6176823c8063006c17682ef006100ce30084750a8a46b401981b4805f007c00d82ef05da191c3008475202600bc2a291ad036e00ce1cd82850bf100c61df823c805f006c018830b063200bc0a3891e8063006c17682ef005a191c300867b08ea194427281bb07420f9c074831c805f006c17682ef005a070c8934029982e29ba00fc01b05de0bb4323867b08ea1944048802d003e076c0a98f3b03760e643f991ad0235007e00d82ed05de0244016818b0a8a419411e401b8036144c00f401b8052006c23a8ced123d006e014867b1cfa006c2c6860108ea19440668299126204c448f4029835e007e73e858d0b9a178200dce7d02a20714328849f1e950066086806a80232da448f400188c238a400084af1b7e00cc8d2802f00e6193400881671cf6151c29f8bcd1ad1004600885470a8604da008c001002200bc039806109ea12bc6df8033234a00c400c801f179a360c2b88029047200d406780590f2a19d45078a2f003636ba01ac239095e46946b4803480532da40828136803f007c5b48639026d007e00f8031047200042578dbf00664694017806100e600640c085b5009a00d200fc02f0022018400084af1b7e00cc8d280370cd2033c018823900e613d400c864d1fc2007c8898051093610b429c84831dde08744e58029140d00de018802f00e600046df803713d627a41cb89fe806f00c411c8001005e01cc27a80191b7e00dc4e58a07016e08a40a182eb148900de0188011005e01cc00c8dbf0702370c3ca919b0fa900ce019853f230500ce0198547006e010403f902923de06da01bc031000200bc039806109ea00cc5b482390a8e36fc25781b1003200dc4e58a07028641a465e82a70e2500de000801100e6018427a8019095e0e04083871313bd00ce0008011005e01cc03084f5006200642578dbf0066464409b85b50f5e1a9403f803507021c3c1288794806b13d44e58633140e07a43e54033800200bc039806109ea12bc6df803300823b2c01a80370e26152c334892703b2306201bcc7f197a057c672403580020044039806109ea00642578dbf07021c3c08380450f221c4c7ed8b8a80670004008802f00e6018427a8031003212bc6df80350066059c13f8c1f0702364408383ed07821c4c1ae823917ce09846834035861e05640ad9051004e3c6406b871304a22152019c137000201cc03084f5095e36fc0b381070e262d1401d403191ba151c2a18137188200bc0398001095e36fc01891a51afa00ca018c13700e600042578dbf006219a458e8107006738a40b34031826e01cc03084f5095e1c4c63f8057006e043a017c035006600c40178019000212bc6df8313007200f4021804b18b2015c121853307b2091468280c319dd012e113888318de098412d8b810db6319a021c5d90dde316467d8883059e05f201ec03516c100e65b08001095e373411c85d907e236fc8198e2b1e32056400c8053007100d601880351c563104019802f0032000425780111b7e1934343803d0bb216bc2d5903300860e04145852f009622c40b390e101c6192a025c5af01ea48740ad818f02e1010e00084af003236fc0818fcb00730c4c01c8b2b243a2e045c98be51cb6157406f403d800212bc62085df0ae600bc0188033006a181c7158001095e004453090ab18821934343852d047a012c6af8dbf1a5a05647248313003215c401d803d0702059c10a88e9025207ca01ec29723362cac01c403b895e15c45f38b81172623a40a18056807322c429987e91701) (q (ReplayFast.packedGroup 6 0x34529401786760d0c520400d9412010c0198039152e00b45ce8271002e008c32a81951c721f443eb87cf0fb21dc435b8d550f42012c026833d10862bb400686250c562fd430786090c220b4c7978403001e108460883b30132154c3658048809b00b45ce8a6f17ea003c1d7805f14ed012e4c9833d1365010e57e833d152100f60758044806b0ed400740319d662a3c2c684750a8625342cd402d805a0cf483e402d92920d2c520402783da1612007c027034e003c01e85e8801f2654026804f006239442a6804f07b6012c016800f067a00d43048f030806293c83380010f1a139c7944035809600f4153804d008600b40078a4f006a0cb41b08f0318a6351a01ac03d13060a9c0268043001e293c196910d06c218f45188e31006a34ea027c00f147611841a0863d124100f601e8a630bb2003a026c02d001e19347f08e508087003c02580430bb2260a021ce51001e293c00080430a260134016864d1fc23a942a3800f149e17ec115800109ce0cf456d8adf20ee2b62021c00f149e01344588001005a296c28b8ee3008624a42af834b0286256c1758942809b22c4527800f0002010c5348061145201342898a5b072e28ea026c00f0086293c0308a29009e29a4330800109ce00b4326804d00a23f841ca8a5c80a328a4021804d00c222c44908533026e07a462486bb18e1013e01d800e8087010c025c03d14c5010e517800e807b010c01e8e4680870abc016800f0c9a069c527800109ce010c7288fe118062972021ce51001e293c00084e7034e00b43268fe1067a0abc6018ade807b293c013800f054e3944021802d001e19347f0913f001e17ec00088b1007a003c00084e7055e19a45148ab502222ac201ec5b30079010e7598adc806b2b641db8ada805b18041ed400f87b63944016800f130500b649f904c804f0f6c02f8e508033009c016800f003100b649f801714a9009e00b891e803316ec00bc8c7006a193c013802d05b2006406a8016803300b4463846116d200d48ea8019180100b633e8043148e231c01a86050cbe009c1b38365005a0df402581fb074e05245fd404b804e0d9c72d4027808619f4604802d004e39c2021c67d2392178a01ac8c708c22da437e402d8ce23002015c1fb1b56029453d9028804f430435540258696067c02740219646118200fc635024e025200dc707009500460cc801b0022004c3e887770cfa0cf427689230ba211bc856806a8037007c37e8011067a007c759801b0a7a00341a585d110c2252200dc58b025a08cc111801100261f44399801a803f151400f858b025a08cc00880130fa21ccc111833d0fae1adc010801b989a162c32786791542006c325402181fe4624427401f8a8a004400987d10e66162c0968223067a19e42fe85f11b0a215c39a86090bde007c08f9065187a00b41e08c1f003617142738035067a0d2400987cf14220cac50e401f867a0bd41728349144e28e450890ff1425006e32482e5102a12aa008c01b0b160044096867900261f643d08061219e007c03090cf00261f643d0857f0022018400d867d150a010c3fb401f987a2a142bf401b80261f5c35b801b2076182431280928037024c2c58011025a004c3eb86b70cfa0d1400f801b123d007e4f6820112f5006e11990cb154231340104011803e018433e8b3700261f643d0801121ae33da008c0110035007e33e8b370b16004c3ec87a1004e007c02781e3005600941c5402b803619f400f80270a2a162c33c802a809f1614030402b8c9e042401586030c9e047405d804f221e3cac0fd81ab22222c4200fc58b0036180c589810900c219f428a8b370cf2004c3ec87a100a2014c00f816716d2013a029c58b0c9e0c5407191f522723da40f5840d090d014608480130fb2018433e8b370c9e1e840298b9d026a01ec00f8bd90057487446f401f8c9e078c2c0801f1509009e00d864f00a2009c015855b003e121a028c0130fb201840288825104220d4275881a80a3006c33e8b370b1619e42dd80610c9e004c3ec87a100a62e7402883bd150901462bf80608037024c00d867900c213cc00987d90f421f5c35b88d08037004c27980610fa21ddc00d80930fb21e8484f8a7514da2fd41d78a5a80372a345418a7321b229a2009c0510d021964009801b0cae2a248e48a5080a3006c00986810cb201448e4834315a1014600986810cae19640d0401b9c72004c28686848027014400d80130d0a1424028801b07b5014e82d846080a3141c34240198d2217642c585b10ce2193c779805300a2019435486a720760dec02a84a3093a126400c80e10bad01560278d9d1da60062029c37f01f61b7c35482991d8d01462c58691085e16c2027c64f0e7901360c48a6880130024554401580120052025c00900f901260048e4c808b00246ec40199fce0062021c51b00361472012c5e501ee020c6b980790049010607c80ed08ca382c472403d8cea0914344800280771a240004033806627d201cca95067a2bfa01bc1270c6900d61a48a1280670d245744031867a2b7a011cb031531005e1b38f4b0c020b6400b85db0c3e20ac2fb863f1749007e29f8e888013007c0198008803f0d0c004c01f001200d432d880f067a20da004c01f001238e401180371065008e00f8009004647240184037803e002471c8036806b0024340801e8063) (ReplayFast.packedGroup 5 0x34422783850862012c019801f0072002a00bc0010d120572006c011001a005c00c862880632ddc0188c72804b009404a400f8802003a018c3f9001d00ae037800e8037147c6e5400d8a6a003200cc5630019005e2b3800c802311f4006400994be36d48c24005800a0b8a003c615000b300446384610bfa001c008800f003632240028a8f001219f4738804108d203cc00b80190b8a304a00cc0070022006c54780051ce211a40798017027a006490e867d066e00ac37e401b8bfa073c0184019800e004454785fd000a39c423480f3002e19f4020800f001232242e2851d1a51005e7598593238e08d42d78a3c802707bc00b4009809e306c004800f19120ad400c81a7009e1a143eb87d90d6e1e8419e880113720d24312862b0b0a15fc2a885530c220d0c01e4009832a013c0d3800f0036142400987d70fb21adc3d0833d10020ad41a48343002e0022027c93f132e11845fe8905173a25fa026c2e10019012e8628b1b070901262df85c90051005600a8756806711e42ca8032802f15fc312862b08960a9400b404594420892021ca211d6900e65108fa2806f288467040339442175a016ca2122f500a6510864a804b17544a281271239007e255824f0ded002e05484550d19001e33e88c70016006c003800f0666007c71585af0a3a2c64297809d1a51007e007801b1911001e00780070a1e21d2003c01b0016088c463867d001e00940148007003e1d0a003cb9d066621d409b81df000d007e00c801f0caa196c433401f867a007a014c2b50032088c34287d10e6600a4016865510ea00dc4e4402d95762cbc84288d88053088c34287d10e660cf43eb86b70eee1dc400c8875005226a484289d88053195485f89af075e0d6486c80291f3e1d92012c00f118e006c33e81bd003226744c786850fae1adc3e887710c4a18247978403005200944c64029875e107a012cc33001a1ab4030401b801638ac23080250016231c33e8a21078216342a185e300360f1c0c3812f177e46d200dc00507820fa478c801b005100965fb88c68037288462189e71b1e11d40cb400b80160034463846105f20eb42c6812d00362e7400787430a061ae45f9400b918e1634096801905f20eb4230801b173a003c20a800b057e087c012846d08fa173c34087d10e861ddc5ff4025944207dc67083528037231c00785d30b1a04b417c83ad12460d1c281868512521f443eb87d90eee1d8c35b87a115a6189431583ff08021254012857f038205ac07581f1232a0a9402e801a8053003c1998b1901a64032013c4610047288461d40178afe161401381c1008900361108029001a18f4016400d802e))) (q (q (ReplayFast.packedGroup 4 0x1324260866d0b2600a402281550d1225445804003800a0004039800b00561324260866d000e1a240ae836317aa118490e800d02aa379408a8b770052000c2ec8603005a369c121807700ad000e002810100021a2425780070bbe2d34696803700922f4c5d88bdd00060e3c703803f04120052006c0050002002c0398689005613140ae8bdb0982001c2738cf70022177c006801717ba00645e88697150600d40078f430ec100662c98042802f00140008689098202fc032803706320e0a008c0050002131467b84610d122f6c26480610bb2004475980bf1752019474783828023005c55280631f5645ca006c46100c2005c551400b803201cc005802b001a1e9c00281f9000219b4344906f089e114422684e517ae0044240801b09ad00360028019001a0002005ce29000a0064000800b001b1a241c5802716c1002e005811f0032068c0d5800503f6078c3fe8007131e000403084e7017e0074837899d01b630fc006400b800a1ff400c807300c219b40058fe703f602fc837801d089e11444ce84e51fc615340084019800e04dc039800b15e20da2005c03b0009001e002800b0042177a002c00708c2008c00240178a921534026400b8bb219ac0008689002e11842a188dd16c208e41c58b6108c2150c5788e91017e41bc77180a90d4e) (ReplayFast.packedGroup 2 0xcb44c784c900e6066409b8905005e00c4004400f8bbe00140008061000626243fc8007131e01cc27385d9132e0ad401a8f43067e1e743dd8012801b0014001800d132e000400584c10cda1634014811500b50036002800b000e000c4c78001098a00d40068999056a0c6c06090af13390036002800b0002)) (q (ReplayFast.packedGroup 1 0x2540128909005605745bb400b867a000a004c0470009000e0028003000e145c0004003800a0034196815d000a000403080030016003400384e7001e) (ReplayFast.packedGroup 0 0x4891f000a000434480030696001c00481370016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24035 : (runProg 6 (evenMask 217) (s24035,get4 s24035 0) p24035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h84 h90 h93 h100 h104 h112 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24035 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4133 u84 84) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z808 u112 112),(R Z5208 u93 93),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6897,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4770 u76 76) u93 93),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1105,(R Z5380 u90 90),Z1105,Z1105⟩,⟨(R u121 Z2125 121),Z7173,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z387,(R Z4897 u76 76),Z387,Z387⟩,⟨(R Z1363 u28 28),(R Z5564 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2255,Z7539,Z2255,Z2255⟩,Z3469⟩,⟨⟨Z621,(R (R Z5061 u84 84) u100 100),Z621,Z621⟩,⟨Z1649,Z6744,Z1649,Z1649⟩,(R (R Z2477 u46 46) u64 64),Z3716⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4276 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R Z5292 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6939,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z2869⟩,⟨⟨Z285,(R (R Z4799 u76 76) u93 93),Z285,Z285⟩,⟨(R u7 Z1135 7),(R (R Z5402 u90 90) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,(R Z7228 u28 28),Z2177,Z2177⟩,Z3255⟩,⟨⟨Z452,(R (R Z4940 u90 90) u100 100),Z452,Z452⟩,⟨Z1388,(R Z5679 u100 100),Z1388,Z1388⟩,⟨Z2310,Z7608,Z2310,Z2310⟩,Z3519⟩,⟨⟨(R u30 Z666 30),(R Z5091 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1698 65),Z6780,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4387 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5332 u90 90) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z7061,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4823 u76 76) u93 93) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z5470 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2219,Z7294,Z2219,Z2219⟩,Z3353⟩,⟨⟨Z500,(R Z4966 u93 93),Z500,Z500⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5796 u112 112),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2384 126),(R Z7753 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3578⟩,⟨⟨(R u7 Z714 7),(R (R Z5128 u84 84) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,Z6811,Z1755,Z1755⟩,(R u116 Z2644 116),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4739 u76 76) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,(R (R Z5357 u90 90) u100 100),Z982,Z982⟩,⟨(R (R (R u104 (R Z2077 u100 100) 104) u112 112) u120 120),Z7098,(R (R (R u104 (R Z2077 u100 100) 104) u112 112) u120 120),(R (R (R u104 (R Z2077 u100 100) 104) u112 112) u120 120)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z335 7),(R Z4862 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5525 u93 93) u100 100) u112 112),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2239,(R Z7449 u28 28),Z2239,Z2239⟩,Z3413⟩,⟨⟨Z548,Z5012,Z548,Z548⟩,⟨Z1585,Z6716,Z1585,Z1585⟩,Z2427,Z3653⟩,⟨⟨(R u71 Z751 71),(R (R Z5172 u84 84) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1789,Z6852,Z1789,Z1789⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4199 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),Z5221,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1895 u53 53),Z6905,(R Z1895 u53 53),(R Z1895 u53 53)⟩,Z2825⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4785 u76 76) u90 90) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R Z5385 u90 90),Z1112,Z1112⟩,⟨Z2136,(R Z7192 u28 28),Z2136,Z2136⟩,(R u116 Z3117 116)⟩,⟨⟨(R u1 Z404 1),(R (R Z4907 u84 84) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1369,(R (R (R Z5569 u93 93) u112 112) u120 120),Z1369,Z1369⟩,⟨Z2259,(R Z7568 u28 28),Z2259,Z2259⟩,Z3489⟩,⟨⟨Z632,(R (R (R Z5074 u84 84) u90 90) u93 93),Z632,Z632⟩,⟨(R (R Z1656 u94 94) u128 128),Z6751,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u57 Z2509 57),Z3725⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4291 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z877,(R (R Z5315 u90 90) u100 100),Z877,Z877⟩,⟨(R u104 Z1953 104),Z6978,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨⟨Z291,(R Z4808 u76 76),Z291,Z291⟩,⟨(R u7 Z1143 7),(R (R Z5419 u93 93) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2186,Z7244,Z2186,Z2186⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z459,(R (R Z4945 u90 90) u112 112),Z459,Z459⟩,⟨Z1392,(R (R Z5691 u100 100) u112 112),Z1392,Z1392⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7693 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3545⟩,⟨⟨Z689,(R Z5101 u84 84),Z689,Z689⟩,⟨(R u65 Z1704 65),Z6789,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2589 116),Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4399 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,(R (R (R Z5337 u90 90) u93 93) u120 120),Z940,Z940⟩,⟨(R u7 Z1996 7),(R Z7072 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z4839 u76 76) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1187,Z5480,Z1187,Z1187⟩,⟨Z2224,Z7303,Z2224,Z2224⟩,Z3372⟩,⟨⟨Z517,(R Z4971 u93 93),Z517,Z517⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5806,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2401,Z7799,Z2401,Z2401⟩,Z3611⟩,⟨⟨(R u7 Z722 7),(R Z5138 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1759 u100 100),(R Z6829 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u116 Z2648 116),Z3835⟩⟩,⟨⟨⟨Z155,(R (R Z4744 u76 76) u112 112),Z155,Z155⟩,⟨(R Z1049 u53 53),(R (R Z5362 u90 90) u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R (R u104 (R Z2081 u100 100) 104) u112 112) u120 120),Z7104,(R (R (R u104 (R Z2081 u100 100) 104) u112 112) u120 120),(R (R (R u104 (R Z2081 u100 100) 104) u112 112) u120 120)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z340 7),(R Z4868 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R (R Z5530 u93 93) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,(R Z7491 u28 28),Z2243,Z2243⟩,Z3425⟩,⟨⟨Z555,(R Z5018 u120 120),Z555,Z555⟩,⟨Z1598,Z6720,Z1598,Z1598⟩,Z2441,Z3663⟩,⟨⟨Z771,(R Z5193 u90 90),Z771,Z771⟩,⟨Z1805,Z6884,Z1805,Z1805⟩,(R u117 Z2749 117),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4256 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z5226 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,Z6918,Z1902,Z1902⟩,Z2834⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4790 u76 76) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R Z5391 u90 90),Z1121,Z1121⟩,⟨(R (R Z2159 u46 46) u58 58),Z7203,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z422 65),(R Z4920 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,(R Z5637 u112 112),Z1375,Z1375⟩,⟨Z2264,(R Z7588 u28 28),Z2264,Z2264⟩,Z3501⟩,⟨⟨(R Z650 u93 93),(R (R Z5079 u84 84) u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1666 1),Z6756,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2542 121),Z3750⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4307 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z887,(R Z5321 u90 90),Z887,Z887⟩,⟨(R u104 Z1962 104),Z7040,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u57 Z2945 57)⟩,⟨⟨Z296,(R (R (R Z4814 u76 76) u93 93) u100 100),Z296,Z296⟩,⟨(R u7 Z1149 7),(R Z5444 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R Z7253 u28 28),Z2194,Z2194⟩,Z3326⟩,⟨⟨Z484,(R Z4950 u90 90),Z484,Z484⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5735 u112 112) u120 120),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2336,Z7715,Z2336,Z2336⟩,Z3550⟩,⟨⟨(R Z701 u94 94),(R (R Z5106 u84 84) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1724,(R Z6796 u28 28),Z1724,Z1724⟩,Z2611,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4415 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R Z5343 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7082,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z326 71),(R (R Z4847 u76 76) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1200,(R Z5512 u93 93),Z1200,Z1200⟩,⟨Z2230,Z7316,Z2230,Z2230⟩,Z3378⟩,⟨⟨Z535,(R Z4991 u100 100),Z535,Z535⟩,⟨Z1554,Z5827,Z1554,Z1554⟩,Z2409,Z3635⟩,⟨⟨(R u71 Z736 71),(R Z5149 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1763,(R Z6839 u28 28),Z1763,Z1763⟩,Z2656,Z3859⟩⟩,⟨⟨⟨Z162,(R Z4750 u76 76),Z162,Z162⟩,⟨Z1076,(R (R Z5370 u90 90) u120 120),Z1076,Z1076⟩,⟨(R u57 Z2089 57),(R Z7128 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z363 71),(R Z4874 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5542 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2247,Z7503,Z2247,Z2247⟩,Z3433⟩,⟨⟨Z564,Z5031,Z564,Z564⟩,⟨Z1604,Z6734,Z1604,Z1604⟩,(R Z2448 u112 112),Z3672⟩,⟨⟨Z779,(R Z5198 u90 90),Z779,Z779⟩,⟨(R Z1815 u100 100),Z6888,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u117 Z2764 117),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4267 u90 90) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z5230 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1919,Z6928,Z1919,Z1919⟩,(R u117 Z2863 117)⟩,⟨⟨Z268,(R (R Z4794 u76 76) u90 90),Z268,Z268⟩,⟨(R Z1127 u94 94),(R Z5396 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2167,Z7216,Z2167,Z2167⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z430 65),Z4931,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,(R Z5670 u100 100),Z1379,Z1379⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z7593 u28 28),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3509⟩,⟨⟨Z654,(R (R Z5083 u84 84) u90 90),Z654,Z654⟩,⟨(R u65 Z1689 65),Z6766,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 (R u117 Z2550 117) 121),Z3757⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4316 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5327 u90 90) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1968,Z7049,Z1968,Z1968⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z306 7),(R (R Z4818 u76 76) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),Z5455,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,Z7268,Z2207,Z2207⟩,Z3337⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4959 u112 112),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1461,(R Z5772 u112 112),Z1461,Z1461⟩,⟨(R Z2346 u125 125),(R Z7744 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3570⟩,⟨⟨Z705,(R (R Z5114 u84 84) u93 93),Z705,Z705⟩,⟨Z1734,Z6802,Z1734,Z1734⟩,(R Z2637 u52 52),Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4734 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R (R Z5353 u90 90) u100 100),Z969,Z969⟩,⟨(R u71 Z2019 71),Z7091,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z331 71),(R Z4858 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,(R (R Z5521 u93 93) u100 100),Z1222,Z1222⟩,⟨Z2235,Z7407,Z2235,Z2235⟩,Z3385⟩,⟨⟨(R Z543 u76 76),(R Z4996 u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1574,Z6030,Z1574,Z1574⟩,Z2418,Z3645⟩,⟨⟨(R u71 Z745 71),(R Z5156 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,(R Z6844 u28 28),Z1773,Z1773⟩,(R u116 Z2694 116),Z3863⟩⟩,⟨⟨⟨Z166,(R (R (R Z4756 u76 76) u84 84) u100 100),Z166,Z166⟩,⟨Z1088,(R (R Z5375 u90 90) u112 112),Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z7141,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4884 u76 76) u112 112),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1352,(R Z5554 u93 93),Z1352,Z1352⟩,⟨Z2251,Z7515,Z2251,Z2251⟩,Z3445⟩,⟨⟨Z599,Z5046,Z599,Z599⟩,⟨(R u30 Z1620 30),Z6739,(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R Z2452 u112 112),Z3710⟩,⟨⟨Z787,(R Z5202 u90 90),Z787,Z787⟩,⟨Z1822,Z6892,Z1822,Z1822⟩,(R (R u117 Z2770 117) u125 125),(R (R Z4125 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4135 u84 84) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z809 u76 76) u112 112),Z5212,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1871,Z6898,Z1871,Z1871⟩,(R u126 Z2815 126)⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4774 u76 76),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1106,(R Z5381 u90 90),Z1106,Z1106⟩,⟨(R u121 Z2126 121),Z7179,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4904 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R Z5565 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2256,Z7542,Z2256,Z2256⟩,Z3470⟩,⟨⟨Z623,(R (R Z5066 u84 84) u112 112),Z623,Z623⟩,⟨(R Z1653 u94 94),Z6745,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R Z2479 u40 40) u64 64),Z3719⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4279 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R Z5293 u112 112),Z864,Z864⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6942,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R Z2876 u120 120)⟩,⟨⟨Z287,(R Z4803 u76 76),Z287,Z287⟩,⟨(R u7 Z1137 7),(R Z5407 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2180,Z7234,Z2180,Z2180⟩,Z3256⟩,⟨⟨Z453,(R Z4942 u90 90),Z453,Z453⟩,⟨Z1389,(R (R Z5680 u100 100) u112 112),Z1389,Z1389⟩,⟨(R (R Z2316 u46 46) u61 61),Z7614,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3524⟩,⟨⟨Z679,(R Z5092 u84 84),Z679,Z679⟩,⟨(R u65 Z1700 65),Z6782,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4389 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z921,(R (R (R Z5333 u90 90) u93 93) u112 112),Z921,Z921⟩,⟨(R u7 Z1992 7),Z7064,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z318 71),(R (R Z4824 u76 76) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z5472,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2220,Z7298,Z2220,Z2220⟩,Z3355⟩,⟨⟨Z503,(R (R Z4967 u93 93) u100 100),Z503,Z503⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5797 u112 112),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2391 126),(R Z7763 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3608⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5131 u84 84) u100 100) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,Z6814,Z1756,Z1756⟩,(R u116 Z2645 116),Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4741 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5358 u90 90) u100 100),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),Z7099,(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z336 7),(R Z4863 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5526 u93 93) u100 100),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2240,Z7470,Z2240,Z2240⟩,Z3415⟩,⟨⟨Z550,Z5013,Z550,Z550⟩,⟨Z1586,Z6717,Z1586,Z1586⟩,Z2438,Z3656⟩,⟨⟨Z758,(R (R Z5173 u84 84) u112 112),Z758,Z758⟩,⟨Z1790,Z6859,Z1790,Z1790⟩,(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4200 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z5222 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1897 u53 53),Z6906,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2830⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z5387 u90 90) u120 120),Z1114,Z1114⟩,⟨Z2145,Z7193,Z2145,Z2145⟩,(R Z3120 u128 128)⟩,⟨⟨(R u65 Z415 65),(R Z4911 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,(R (R Z5570 u93 93) u112 112),Z1370,Z1370⟩,⟨Z2260,(R Z7578 u28 28),Z2260,Z2260⟩,Z3491⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5076 u84 84) u90 90) u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6753,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u121 Z2535 121),Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4292 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z879,(R Z5317 u90 90),Z879,Z879⟩,⟨(R u104 Z1954 104),Z6988,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨⟨Z293,(R (R Z4810 u76 76) u120 120),Z293,Z293⟩,⟨(R u7 Z1145 7),(R (R Z5424 u93 93) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,Z7245,Z2187,Z2187⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z461,(R Z4946 u90 90),Z461,Z461⟩,⟨Z1393,(R (R Z5692 u100 100) u112 112),Z1393,Z1393⟩,⟨Z2330,Z7705,Z2330,Z2330⟩,Z3546⟩,⟨⟨Z691,(R (R (R Z5103 u84 84) u93 93) u100 100),Z691,Z691⟩,⟨Z1706,Z6793,Z1706,Z1706⟩,(R u116 Z2590 116),Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4403 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z942,(R (R Z5338 u90 90) u93 93),Z942,Z942⟩,⟨(R u7 Z1997 7),Z7074,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z322 71),(R (R Z4840 u76 76) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1189,(R Z5493 u112 112),Z1189,Z1189⟩,⟨Z2225,Z7307,Z2225,Z2225⟩,Z3373⟩,⟨⟨Z518,(R (R Z4972 u93 93) u112 112),Z518,Z518⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5810,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2402,Z7812,Z2402,Z2402⟩,Z3613⟩,⟨⟨(R u7 Z723 7),(R Z5142 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1760 u100 100),Z6830,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u116 Z2649 116),Z3840⟩⟩,⟨⟨⟨Z158,(R Z4745 u76 76),Z158,Z158⟩,⟨(R u117 Z1053 117),(R Z5363 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R (R u104 (R Z2082 u100 100) 104) u112 112) u120 120),Z7107,(R (R (R u104 (R Z2082 u100 100) 104) u112 112) u120 120),(R (R (R u104 (R Z2082 u100 100) 104) u112 112) u120 120)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z342 7),(R (R Z4869 u76 76) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R (R Z5531 u93 93) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2244,Z7492,Z2244,Z2244⟩,Z3427⟩,⟨⟨Z557,Z5021,Z557,Z557⟩,⟨(R Z1600 u93 93),Z6731,(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2443,Z3665⟩,⟨⟨Z773,(R (R Z5194 u90 90) u93 93),Z773,Z773⟩,⟨Z1808,Z6885,Z1808,Z1808⟩,(R u117 Z2757 117),(R (R Z3993 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4259 u90 90) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z5227 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1903 117),Z6919,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2850⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4791 u76 76) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5392 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7204,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z424 65),(R Z4921 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,(R Z5663 u100 100),Z1376,Z1376⟩,⟨Z2271,(R Z7589 u28 28),Z2271,Z2271⟩,Z3503⟩,⟨⟨(R Z651 u93 93),(R (R Z5080 u84 84) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1672 1),Z6760,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 (R u117 Z2544 117) 121),Z3752⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4311 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R Z5322 u90 90),Z897,Z897⟩,⟨(R u104 Z1963 104),Z7042,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u57 Z2946 57)⟩,⟨⟨Z298,(R (R Z4815 u76 76) u93 93),Z298,Z298⟩,⟨(R u71 Z1158 71),(R Z5445 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,(R Z7254 u28 28),Z2196,Z2196⟩,Z3328⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4954 u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5754 u112 112),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2342 u125 125),Z7727,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3564⟩,⟨⟨(R Z702 u94 94),(R (R Z5107 u84 84) u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1725,Z6797,Z1725,Z1725⟩,Z2613,Z3822⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4419 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R Z5344 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z7083,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3018⟩,⟨⟨(R u71 Z328 71),(R Z4849 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1201,(R Z5513 u93 93),Z1201,Z1201⟩,⟨Z2232,(R Z7322 u28 28),Z2232,Z2232⟩,Z3380⟩,⟨⟨Z538,(R Z4992 u100 100),Z538,Z538⟩,⟨Z1557,Z5831,Z1557,Z1557⟩,Z2411,Z3641⟩,⟨⟨(R u71 Z739 71),(R (R Z5150 u84 84) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1764 u100 100),(R Z6840 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2658,Z3860⟩⟩,⟨⟨⟨Z163,(R (R Z4751 u76 76) u84 84),Z163,Z163⟩,⟨Z1077,(R Z5372 u90 90),Z1077,Z1077⟩,⟨(R u57 Z2095 57),(R Z7130 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4875 u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u30 Z1305 30),(R (R Z5544 u93 93) u112 112),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2248,Z7508,Z2248,Z2248⟩,Z3439⟩,⟨⟨(R Z569 u28 28),(R Z5036 u112 112),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1605 u93 93),Z6735,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R Z2449 u112 112),Z3675⟩,⟨⟨Z780,(R Z5199 u90 90),Z780,Z780⟩,⟨(R Z1816 u100 100),Z6889,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R u117 Z2766 117) u125 125),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4268 u90 90) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z5233 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,Z6932,Z1924,Z1924⟩,(R u117 Z2864 117)⟩,⟨⟨Z269,(R (R (R Z4796 u76 76) u90 90) u120 120),Z269,Z269⟩,⟨(R Z1128 u94 94),(R (R Z5397 u90 90) u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2171,(R Z7217 u28 28),Z2171,Z2171⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z4937 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,(R Z5672 u100 100),Z1384,Z1384⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z7594 u28 28),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3512⟩,⟨⟨Z657,(R (R (R Z5085 u84 84) u90 90) u120 120),Z657,Z657⟩,⟨(R u65 Z1692 65),Z6768,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 (R u117 Z2551 117) 121),Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4371 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5328 u90 90) u93 93) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1969,Z7054,Z1969,Z1969⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4819 u76 76) u93 93) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),Z5463,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,Z7274,Z2212,Z2212⟩,Z3341⟩,⟨⟨(R Z491 u90 90),Z4961,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5782,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2347 u125 125),(R Z7745 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3574⟩,⟨⟨(R u7 Z707 7),(R Z5118 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1736,(R Z6808 u28 28),Z1736,Z1736⟩,(R u116 Z2640 116),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4735 u76 76) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R (R Z5354 u90 90) u100 100),Z971,Z971⟩,⟨(R u71 Z2021 71),Z7092,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z332 71),(R Z4859 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R (R Z5522 u93 93) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2236,Z7412,Z2236,Z2236⟩,Z3386⟩,⟨⟨(R Z544 u76 76),(R Z5001 u100 100),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1578,(R Z6410 u28 28),Z1578,Z1578⟩,Z2423,Z3647⟩,⟨⟨(R u71 Z746 71),(R Z5157 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1779,(R Z6845 u28 28),Z1779,Z1779⟩,(R (R u116 (R Z2713 u100 100) 116) u120 120),Z3866⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4758 u76 76) u84 84),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u30 Z1090 30),(R Z5376 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2119 121),Z7148,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z4887 u76 76) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,(R (R Z5559 u93 93) u112 112),Z1358,Z1358⟩,⟨Z2252,Z7518,Z2252,Z2252⟩,Z3446⟩,⟨⟨Z603,(R (R Z5057 u84 84) u90 90),Z603,Z603⟩,⟨Z1637,Z6740,Z1637,Z1637⟩,Z2453,Z3712⟩,⟨⟨Z798,(R Z5203 u90 90),Z798,Z798⟩,⟨Z1827,Z6893,Z1827,Z1827⟩,(R (R u117 Z2771 117) u125 125),(R (R Z4127 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4191 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z5213,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1893,Z6900,Z1893,Z1893⟩,(R u126 Z2816 126)⟩,⟨⟨Z194,(R Z4778 u76 76),Z194,Z194⟩,⟨Z1108,(R Z5382 u90 90),Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z7184,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z4905 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),(R (R Z5566 u93 93) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2257,Z7548,Z2257,Z2257⟩,Z3471⟩,⟨⟨Z625,(R Z5072 u84 84),Z625,Z625⟩,⟨(R (R Z1654 u94 94) u128 128),Z6749,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),Z3722⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4280 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z866,Z5302,Z866,Z866⟩,⟨(R u104 Z1951 104),Z6955,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨⟨Z288,(R Z4804 u76 76),Z288,Z288⟩,⟨(R u7 Z1139 7),(R Z5411 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2183,(R Z7238 u28 28),Z2183,Z2183⟩,Z3257⟩,⟨⟨Z454,(R Z4943 u90 90),Z454,Z454⟩,⟨Z1390,(R Z5686 u100 100),Z1390,Z1390⟩,⟨(R (R Z2318 u46 46) u61 61),Z7627,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3528⟩,⟨⟨Z680,(R Z5096 u84 84),Z680,Z680⟩,⟨(R u65 Z1701 65),(R Z6783 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2585 u54 54) u58 58),Z3776⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4391 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,(R (R Z5334 u90 90) u93 93),Z926,Z926⟩,⟨(R u7 Z1993 7),Z7068,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z319 71),(R (R Z4825 u76 76) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),Z5473,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2222,Z7299,Z2222,Z2222⟩,Z3357⟩,⟨⟨Z514,(R Z4969 u93 93),Z514,Z514⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5800 u112 112),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2393 126),(R Z7765 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3609⟩,⟨⟨(R u7 Z719 7),(R (R Z5132 u84 84) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,Z6818,Z1757,Z1757⟩,(R u116 Z2646 116),Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4742 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5360 u90 90) u100 100) u120 120),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R u104 (R Z2079 u100 100) 104) u120 120),Z7100,(R (R u104 (R Z2079 u100 100) 104) u120 120),(R (R u104 (R Z2079 u100 100) 104) u120 120)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z4865 u76 76) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R (R Z5527 u93 93) u100 100),Z1235,Z1235⟩,⟨Z2241,Z7483,Z2241,Z2241⟩,Z3422⟩,⟨⟨Z551,Z5015,Z551,Z551⟩,⟨Z1588,Z6718,Z1588,Z1588⟩,Z2439,Z3658⟩,⟨⟨Z761,(R Z5182 u84 84),Z761,Z761⟩,⟨Z1791,Z6865,Z1791,Z1791⟩,(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4231,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z821 1),(R (R Z5223 u93 93) u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1899,(R Z6907 u28 28),Z1899,Z1899⟩,Z2832⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4788 u76 76) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,(R Z5389 u90 90),Z1115,Z1115⟩,⟨Z2151,Z7198,Z2151,Z2151⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z418 65),(R (R Z4914 u84 84) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,(R (R Z5571 u93 93) u112 112),Z1372,Z1372⟩,⟨Z2261,Z7581,Z2261,Z2261⟩,Z3498⟩,⟨⟨Z647,(R (R Z5077 u84 84) u90 90),Z647,Z647⟩,⟨Z1659,(R Z6754 u28 28),Z1659,Z1659⟩,(R u121 (R u117 Z2538 117) 121),Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4295 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z882,(R Z5318 u90 90),Z882,Z882⟩,⟨Z1956,Z7031,Z1956,Z1956⟩,(R u57 Z2939 57)⟩,⟨⟨Z294,(R Z4812 u76 76),Z294,Z294⟩,⟨(R u7 Z1146 7),(R (R Z5428 u93 93) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2188,(R Z7248 u28 28),Z2188,Z2188⟩,Z3318⟩,⟨⟨Z462,(R Z4947 u90 90),Z462,Z462⟩,⟨Z1427,(R Z5701 u100 100),Z1427,Z1427⟩,⟨Z2332,Z7708,Z2332,Z2332⟩,Z3547⟩,⟨⟨Z693,(R (R Z5104 u84 84) u93 93),Z693,Z693⟩,⟨Z1712,Z6794,Z1712,Z1712⟩,(R u116 Z2599 116),Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4411 u93 93) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R (R Z5339 u90 90) u93 93),Z943,Z943⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7075,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4842 u76 76) u100 100) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1193,Z5498,Z1193,Z1193⟩,⟨Z2226,Z7308,Z2226,Z2226⟩,Z3375⟩,⟨⟨Z519,(R (R Z4976 u93 93) u120 120),Z519,Z519⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5817 u112 112),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2404,Z3620⟩,⟨⟨(R u7 Z725 7),(R Z5143 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1761 u100 100),Z6832,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2651,Z3854⟩⟩,⟨⟨⟨Z159,(R Z4746 u76 76),Z159,Z159⟩,⟨(R u117 Z1056 117),(R Z5364 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2083,Z7114,Z2083,Z2083⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z361 71),(R Z4871 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R Z5534 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,Z7494,Z2245,Z2245⟩,Z3428⟩,⟨⟨Z559,Z5024,Z559,Z559⟩,⟨(R Z1601 u93 93),Z6732,(R Z1601 u93 93),(R Z1601 u93 93)⟩,Z2444,Z3668⟩,⟨⟨Z776,(R Z5195 u90 90),Z776,Z776⟩,⟨(R Z1813 u100 100),Z6886,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u117 Z2758 117),(R (R Z3995 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4260 u90 90) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R (R Z5228 u93 93) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1905 117),Z6924,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R Z2851 u53 53)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4792 u76 76) u90 90) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5394 u90 90) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7211,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3211⟩,⟨⟨(R u65 Z427 65),(R Z4923 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1377,(R (R Z5665 u100 100) u112 112),Z1377,Z1377⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z7590 u28 28),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3505⟩,⟨⟨Z652,(R (R (R Z5081 u84 84) u90 90) u112 112),Z652,Z652⟩,⟨(R u1 Z1674 1),Z6764,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u121 Z2547 121),Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4312 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,(R (R Z5324 u90 90) u120 120),Z909,Z909⟩,⟨(R u104 Z1965 104),(R Z7043 u28 28),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z304 7),(R (R Z4816 u76 76) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R (R Z5447 u100 100) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,(R Z7256 u28 28),Z2198,Z2198⟩,Z3333⟩,⟨⟨(R Z488 u76 76),Z4956,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5756,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2344 u125 125),(R Z7737 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3568⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5108 u84 84) u93 93) u112 112),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1726,Z6798,Z1726,Z1726⟩,Z2632,Z3823⟩⟩,⟨⟨⟨Z87,Z4619,Z87,Z87⟩,⟨(R Z967 u84 84),(R Z5346 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2016 71),Z7084,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z329 71),(R Z4853 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1203,(R (R Z5514 u93 93) u112 112),Z1203,Z1203⟩,⟨Z2233,Z7398,Z2233,Z2233⟩,Z3382⟩,⟨⟨(R Z540 u76 76),(R Z4994 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1560,(R Z5842 u112 112),Z1560,Z1560⟩,Z2412,Z3642⟩,⟨⟨(R u71 Z740 71),(R Z5151 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,(R Z6841 u28 28),Z1765,Z1765⟩,Z2659,Z3861⟩⟩,⟨⟨⟨Z164,(R (R (R Z4752 u76 76) u84 84) u90 90),Z164,Z164⟩,⟨Z1079,(R Z5373 u90 90),Z1079,Z1079⟩,⟨(R u121 Z2112 121),(R Z7133 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z365 71),(R (R Z4876 u76 76) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5551 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2249,(R Z7512 u28 28),Z2249,Z2249⟩,Z3441⟩,⟨⟨(R Z570 u28 28),(R Z5037 u112 112),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1606,Z6737,Z1606,Z1606⟩,(R Z2450 u112 112),Z3707⟩,⟨⟨Z782,(R Z5200 u90 90),Z782,Z782⟩,⟨Z1817,Z6890,Z1817,Z1817⟩,(R (R u117 Z2767 117) u125 125),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4271 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z5234 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,Z6933,Z1931,Z1931⟩,(R u117 Z2865 117)⟩,⟨⟨Z270,(R (R Z4797 u76 76) u90 90),Z270,Z270⟩,⟨Z1129,(R (R (R Z5400 u90 90) u112 112) u120 120),Z1129,Z1129⟩,⟨Z2173,Z7223,Z2173,Z2173⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z436,(R (R Z4938 u90 90) u93 93),Z436,Z436⟩,⟨Z1385,(R (R Z5673 u100 100) u112 112),Z1385,Z1385⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z7596 u28 28),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3515⟩,⟨⟨Z663,(R (R Z5087 u84 84) u90 90),Z663,Z663⟩,⟨(R u65 Z1694 65),(R Z6769 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2560,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4379 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5330 u90 90) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1975,Z7055,Z1975,Z1975⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z315 7),(R (R Z4820 u76 76) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z5464,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2214,Z7287,Z2214,Z2214⟩,Z3351⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4963 u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5790,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2380 126),(R Z7747 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3575⟩,⟨⟨(R u7 Z710 7),(R Z5119 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,Z6809,Z1743,Z1743⟩,(R u116 Z2642 116),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4736 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,(R (R Z5355 u90 90) u100 100),Z973,Z973⟩,⟨(R u71 Z2022 71),Z7096,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z333 71),(R Z4860 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5523 u93 93) u100 100),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2237,(R Z7413 u28 28),Z2237,Z2237⟩,Z3388⟩,⟨⟨Z545,Z5002,Z545,Z545⟩,⟨Z1579,Z6713,Z1579,Z1579⟩,Z2425,Z3649⟩,⟨⟨(R u71 Z748 71),(R (R Z5158 u84 84) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,(R Z6847 u28 28),Z1787,Z1787⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),Z3868⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4762 u76 76) u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1099 u54 54),(R Z5377 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2121 121),Z7154,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3071⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4888 u76 76) u112 112),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1359,(R Z5560 u93 93),Z1359,Z1359⟩,⟨Z2253,(R Z7528 u28 28),Z2253,Z2253⟩,Z3447⟩,⟨⟨Z615,(R Z5058 u84 84),Z615,Z615⟩,⟨Z1638,Z6741,Z1638,Z1638⟩,Z2461,Z3713⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5206 u90 90),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1833,Z6894,Z1833,Z1833⟩,(R u126 (R u117 Z2803 117) 126),(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4192 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,Z5216,Z811,Z811⟩,⟨(R Z1894 u53 53),Z6903,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4784 u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,(R (R Z5383 u90 90) u112 112),Z1109,Z1109⟩,⟨Z2131,Z7188,Z2131,Z2131⟩,(R u116 Z3106 116)⟩,⟨⟨(R u1 Z398 1),(R Z4906 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),(R (R Z5567 u93 93) u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2258,Z7561,Z2258,Z2258⟩,Z3472⟩,⟨⟨Z629,(R (R Z5073 u84 84) u90 90),Z629,Z629⟩,⟨(R (R Z1655 u94 94) u128 128),Z6750,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2507,Z3724⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4283 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,(R (R Z5313 u90 90) u93 93),Z875,Z875⟩,⟨(R u104 Z1952 104),(R Z6961 u28 28),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z289,(R (R Z4806 u76 76) u112 112),Z289,Z289⟩,⟨(R u7 Z1141 7),(R (R Z5415 u90 90) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2185,Z7241,Z2185,Z2185⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z456,(R Z4944 u90 90),Z456,Z456⟩,⟨Z1391,(R (R Z5688 u100 100) u112 112),Z1391,Z1391⟩,⟨(R (R Z2319 u46 46) u61 61),Z7639,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3530⟩,⟨⟨Z683,(R Z5097 u84 84),Z683,Z683⟩,⟨(R u65 Z1703 65),Z6785,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3778⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4396 u93 93) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z938,(R (R Z5335 u90 90) u93 93),Z938,Z938⟩,⟨(R u7 Z1995 7),Z7069,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z320 71),(R (R Z4838 u76 76) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R Z5474 u112 112),Z1182,Z1182⟩,⟨Z2223,Z7300,Z2223,Z2223⟩,Z3359⟩,⟨⟨Z515,(R Z4970 u93 93),Z515,Z515⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5801 u112 112),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2394 126),(R Z7767 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3610⟩,⟨⟨(R u7 Z720 7),(R (R Z5133 u84 84) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,Z6825,Z1758,Z1758⟩,(R u116 Z2647 116),Z3833⟩⟩,⟨⟨⟨Z141,(R Z4743 u76 76),Z141,Z141⟩,⟨Z1044,(R (R Z5361 u90 90) u100 100),Z1044,Z1044⟩,⟨(R (R (R u104 Z2080 104) u112 112) u120 120),Z7103,(R (R (R u104 Z2080 104) u112 112) u120 120),(R (R (R u104 Z2080 104) u112 112) u120 120)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z339 7),(R Z4866 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5529 u93 93) u100 100) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z7489,Z2242,Z2242⟩,Z3424⟩,⟨⟨Z553,Z5016,Z553,Z553⟩,⟨Z1589,Z6719,Z1589,Z1589⟩,Z2440,Z3661⟩,⟨⟨Z770,(R Z5186 u84 84),Z770,Z770⟩,⟨Z1802,Z6878,Z1802,Z1802⟩,(R u117 Z2748 117),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4255 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z5225 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1900 117),Z6913,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2833⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4789 u76 76) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,(R (R Z5390 u90 90) u112 112),Z1118,Z1118⟩,⟨(R (R Z2157 u46 46) u58 58),Z7202,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z421 65),(R Z4915 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,Z5631,Z1373,Z1373⟩,⟨Z2262,Z7584,Z2262,Z2262⟩,Z3500⟩,⟨⟨(R Z649 u93 93),(R (R Z5078 u84 84) u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1663 1),Z6755,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2541 121),Z3737⟩⟩,⟨⟨⟨Z35,(R (R Z4303 u90 90) u120 120),Z35,Z35⟩,⟨Z885,(R (R Z5320 u90 90) u112 112),Z885,Z885⟩,⟨(R u104 Z1961 104),Z7038,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u57 Z2941 57)⟩,⟨⟨Z295,(R (R Z4813 u76 76) u93 93),Z295,Z295⟩,⟨(R u7 Z1148 7),(R Z5436 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,(R Z7250 u28 28),Z2189,Z2189⟩,Z3319⟩,⟨⟨Z473,(R (R Z4949 u90 90) u120 120),Z473,Z473⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5716,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2334,Z7714,Z2334,Z2334⟩,Z3548⟩,⟨⟨(R Z699 u94 94),(R (R Z5105 u84 84) u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1723,Z6795,Z1723,Z1723⟩,(R u116 Z2602 116),Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4412 u93 93) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R (R Z5340 u90 90) u100 100),Z958,Z958⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7078,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z325 71),(R (R Z4843 u76 76) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1195,(R (R Z5509 u93 93) u100 100),Z1195,Z1195⟩,⟨Z2228,Z7309,Z2228,Z2228⟩,Z3376⟩,⟨⟨Z532,(R Z4977 u93 93),Z532,Z532⟩,⟨Z1553,(R Z5818 u112 112),Z1553,Z1553⟩,Z2407,Z3633⟩,⟨⟨(R u71 Z733 71),(R Z5148 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1762 u100 100),Z6835,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2655,Z3858⟩⟩,⟨⟨⟨Z161,(R (R Z4748 u76 76) u120 120),Z161,Z161⟩,⟨(R Z1070 u93 93),(R Z5365 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2086 57),Z7124,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z4873 u76 76) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),(R (R Z5535 u93 93) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2246,Z7497,Z2246,Z2246⟩,Z3430⟩,⟨⟨Z561,Z5030,Z561,Z561⟩,⟨(R Z1602 u93 93),Z6733,(R Z1602 u93 93),(R Z1602 u93 93)⟩,Z2446,Z3670⟩,⟨⟨Z777,(R (R Z5196 u90 90) u100 100),Z777,Z777⟩,⟨(R Z1814 u100 100),Z6887,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u117 Z2761 117),(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4263 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R Z5229 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1914 117),Z6925,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2862 117)⟩,⟨⟨Z247,(R (R Z4793 u76 76) u90 90),Z247,Z247⟩,⟨(R Z1126 u94 94),(R Z5395 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2166,Z7212,Z2166,Z2166⟩,Z3231⟩,⟨⟨(R u65 Z428 65),Z4927,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,(R Z5667 u100 100),Z1378,Z1378⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z7591 u28 28),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3506⟩,⟨⟨Z653,(R (R Z5082 u84 84) u90 90),Z653,Z653⟩,⟨(R u1 Z1675 1),Z6765,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u121 Z2548 121),Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4315 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5326 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1966 104),Z7044,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z305 7),(R (R Z4817 u76 76) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R Z5449 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2200,Z7261,Z2200,Z2200⟩,Z3335⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4957,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5759,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2345 u125 125),(R Z7741 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3569⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5112 u84 84) u93 93) u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1729,Z6799,Z1729,Z1729⟩,(R Z2635 u52 52),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4733 u76 76) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z5352 u90 90) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2018 71),Z7086,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z4856 u76 76) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,(R Z5515 u93 93),Z1210,Z1210⟩,⟨Z2234,Z7400,Z2234,Z2234⟩,Z3384⟩,⟨⟨(R Z541 u76 76),(R (R Z4995 u100 100) u112 112),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1566,(R Z5846 u112 112),Z1566,Z1566⟩,Z2413,Z3644⟩,⟨⟨(R u71 Z742 71),(R Z5152 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1771,(R Z6842 u28 28),Z1771,Z1771⟩,Z2665,Z3862⟩⟩,⟨⟨⟨Z165,(R (R (R Z4754 u76 76) u84 84) u93 93),Z165,Z165⟩,⟨Z1082,(R Z5374 u90 90),Z1082,Z1082⟩,⟨(R u121 Z2115 121),(R Z7134 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z366 71),(R Z4882 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,(R (R Z5552 u93 93) u112 112),Z1341,Z1341⟩,⟨Z2250,Z7513,Z2250,Z2250⟩,Z3443⟩,⟨⟨(R Z572 u28 28),(R Z5044 u120 120),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1614,(R Z6738 u28 28),Z1614,Z1614⟩,(R Z2451 u112 112),Z3708⟩,⟨⟨Z783,(R (R Z5201 u90 90) u112 112),Z783,Z783⟩,⟨Z1820,(R Z6891 u28 28),Z1820,Z1820⟩,(R (R u117 Z2769 117) u125 125),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4275 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z5271,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6938,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u117 Z2866 117)⟩,⟨⟨Z271,(R (R Z4798 u76 76) u90 90),Z271,Z271⟩,⟨(R u7 Z1132 7),(R (R Z5401 u90 90) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2175,Z7227,Z2175,Z2175⟩,Z3254⟩,⟨⟨Z440,(R Z4939 u90 90),Z440,Z440⟩,⟨Z1386,(R Z5678 u100 100),Z1386,Z1386⟩,⟨Z2295,Z7605,Z2295,Z2295⟩,Z3517⟩,⟨⟨(R u30 Z664 30),(R (R Z5088 u84 84) u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1695 65),Z6779,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2570,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4383 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z915 u90 90),(R (R Z5331 u90 90) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1977,Z7060,Z1977,Z1977⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z316 7),(R (R Z4821 u76 76) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z5468,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2217,Z7293,Z2217,Z2217⟩,Z3352⟩,⟨⟨Z493,Z4965,Z493,Z493⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5791,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2382 126),(R Z7750 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3577⟩,⟨⟨(R u7 Z713 7),(R (R Z5127 u84 84) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,Z6810,Z1746,Z1746⟩,(R u116 Z2643 116),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4737 u76 76) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,(R (R (R Z5356 u90 90) u100 100) u112 112),Z976,Z976⟩,⟨(R u71 Z2023 71),(R Z7097 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3030 57)⟩,⟨⟨Z334,(R (R Z4861 u76 76) u112 112),Z334,Z334⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5524 u93 93) u100 100),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2238,Z7419,Z2238,Z2238⟩,Z3390⟩,⟨⟨Z547,(R Z5009 u120 120),Z547,Z547⟩,⟨Z1584,Z6715,Z1584,Z1584⟩,Z2426,Z3651⟩,⟨⟨(R u71 Z749 71),(R Z5160 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,Z6848,Z1788,Z1788⟩,(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),Z3875⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4768 u76 76) u90 90),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1103,(R (R Z5379 u90 90) u120 120),Z1103,Z1103⟩,⟨(R u121 Z2123 121),Z7167,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4896 u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1362 u28 28),(R (R Z5563 u93 93) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2254,Z7535,Z2254,Z2254⟩,Z3449⟩,⟨⟨Z620,(R (R Z5059 u84 84) u93 93),Z620,Z620⟩,⟨Z1640,Z6742,Z1640,Z1640⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z3715⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z5207 u90 90),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6895,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R u126 (R u117 Z2806 117) 126),(R Z4131 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24035 ok24035)
