import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s35158 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375461) (lf 5682272796012252938260) (lf 57349)) (node (lf 11476967587) (lf 126452897923174) (lf 11476967587) (lf 11476967587)) (node (lf 15369609413) (lf 136347495333928) (lf 15369609413) (lf 15369609413)) (node (lf 15369789635) (lf 1117004866230616140) (lf 15369789635) (lf 15369789635))) (node (node (lf 106507) (lf 116553869885451) (lf 6272631657866327261206) (lf 106507)) (node (lf 26941055131685) (lf 1080963973643681816) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 8855301941074556616748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957436039342) (lf 1103503963624030216) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 3422773267) (lf 112155286634507) (lf 96768029491236) (lf 3422773267)) (node (lf 1080961229026328720) (lf 8456044572) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134419) (lf 1035940071326974004) (lf 14430134419) (lf 14430134419)) (node (lf 2007277) (lf 1103490772168654896) (lf 2007277) (lf 2007277))) (node (node (lf 10671579283) (lf 136347495333899) (lf 999907981276201030) (lf 10671579283)) (node (lf 368669) (lf 1035940071326973980) (lf 368669) (lf 368669)) (node (lf 136904298930389) (lf 7527136375461634375738) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244331) (lf 6493992579054663139336) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204359) (lf 3285391) (lf 6125039689778361270292) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 116553869918232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504854511622) (lf 112157300195368) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9003074083391570215076) (lf 1026937271729553492) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552835717) (lf 2684583943) (lf 7969759134248457289750) (lf 112711552835717)) (node (lf 97318390243469) (lf 1080976068271767576) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 9150593961442522431532) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 1103512759985618956) (lf 974899) (lf 974899))) (node (node (lf 46732801155093) (lf 94561490010123) (lf 93469628776486) (lf 46732801155093)) (node (lf 1387137825643986964) (lf 102258474123292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9002984002601856041108) (lf 117654858416180) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3547567) (lf 16443293766) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 1026922976333217803) (lf 130855172161606) (lf 6375612447)) (node (lf 105015911309487) (lf 1080981565829988380) (lf 105015911309487) (lf 105015911309487)) (node (lf 122059885199514) (lf 1116994970223198266) (lf 122059885199514) (lf 122059885199514)) (node (lf 3244351) (lf 891813890416492552) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 8781397857995132813332) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 7113867288) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564237449) (lf 1080990361923141672) (lf 14564237449) (lf 14564237449)) (node (lf 1071983720075411622) (lf 9150666042126304673878) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302663) (lf 116557292929052) (lf 130851950936086) (lf 1302663)) (node (lf 4228243495) (lf 117656200593432) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192721) (lf 1008906378532012084) (lf 62128917192721) (lf 62128917192721)) (node (lf 2040053) (lf 1103472078725873686) (lf 2040053) (lf 2040053))) (node (node (lf 47832447000599) (lf 100064618266676) (lf 118758396592166) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 963870381587218460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976631495) (lf 1080990361923141684) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260687) (lf 5534689829625983565832) (lf 3260687) (lf 3260687))) (node (node (lf 14966841503) (lf 1026932871938015243) (lf 14966841503) (lf 14966841503)) (node (lf 869299194036617376) (lf 1117019159478976540) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025162959) (lf 8855446067257749012544) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162443) (lf 6124985642184786214924) (lf 3162443) (lf 3162443)))) (node (node (node (lf 188423) (lf 1879244807) (lf 7969903248337021779988) (lf 188423)) (node (lf 1333091880732508196) (lf 116553870114840) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535388921925) (lf 1080958476085526572) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 1117019159479009382) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436219409) (lf 9329000476) (lf 104464342564896) (lf 5436219409)) (node (lf 62125695672361) (lf 1117024657037197336) (lf 62125695672361) (lf 62125695672361)) (node (lf 16175079633) (lf 1116994970222805044) (lf 16175079633) (lf 16175079633)) (node (lf 16712130743) (lf 1103478676735262756) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 123151745187851) (lf 1071957878195994672) (lf 13745439023113)) (node (lf 105015911276699) (lf 1080966172666970140) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769431) (lf 8412580088802280210486) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211553) (lf 6272568599774962565128) (lf 3211553) (lf 3211553))) (node (node (lf 123708011454609) (lf 1035945571099918422) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 1035922479140667432) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179345) (lf 8412670172889455689804) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490133) (lf 7969732107153134878732) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286727) (lf 3506533) (lf 6493929535256949604372) (lf 286727)) (node (lf 12013854883) (lf 8456585227) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 918836583665713192) (lf 15369543813) (lf 15369543813)) (node (lf 1035953273856082082) (lf 8855401042256591503444) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1155211) (lf 117653515730955) (lf 90170020102166) (lf 1155211)) (node (lf 24741897609229) (lf 963875879145439256) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 9150503889449974857772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856716849) (lf 1103469879031496716) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161191059) (lf 123154362794024) (lf 7969849213937586257956) (lf 14161191059)) (node (lf 3691421747) (lf 864785690750451740) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369477) (lf 112158642372660) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826438225983) (lf 134702926594110) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236565) (lf 9329164340) (lf 13960151120) (lf 18143888236565)) (node (lf 69823350956087) (lf 112158642372636) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967087259) (lf 7822338323837052616762) (lf 14967087259) (lf 14967087259)) (node (lf 3178801) (lf 90169080578056) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 3457393) (lf 87970862596116) (lf 1335435)) (node (lf 94569074278532) (lf 126450682527768) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503843527) (lf 1008922871206674472) (lf 15503843527) (lf 15503843527)) (node (lf 56631493189671) (lf 1080980466318524500) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 918828891648401546) (lf 94560953008139) (lf 891813891356016662) (lf 918828891648401546)) (node (lf 792728653582860428) (lf 1026937269984591896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 1035922479409578028) (lf 13893198023) (lf 13893198023)) (node (lf 1666396739890462770) (lf 1103473178103300116) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 83418980840616371656237060) (lf 954857684640038923) (lf 96768163708966) (lf 83418980840616371656237060)) (node (lf 11437512784544503578646) (lf 117653515960348) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106587207) (lf 1026943867054456884) (lf 48934106587207) (lf 48934106587207)) (node (lf 3227913) (lf 16443441240) (lf 3227913) (lf 3227913))) (node (node (lf 4228112407) (lf 1080966172666970119) (lf 130855843250256) (lf 4228112407)) (node (lf 864796144299262110) (lf 1035951066443415580) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101305045) (lf 1116994970625966138) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 7969849198544423469064) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 96766955749396) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 918828887084204056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362498449544) (lf 131949851967528) (lf 114362498449544) (lf 114362498449544)) (node (lf 61030076801067) (lf 1026943868799320160) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1695903) (lf 117653515763723) (lf 93468823470106) (lf 1695903)) (node (lf 11879702695) (lf 1080987063388209176) (lf 11879702695) (lf 11879702695)) (node (lf 14027448525) (lf 1080963973643681844) (lf 14027448525) (lf 14027448525)) (node (lf 8523817079) (lf 16442933274) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517546404981246148614) (lf 105557411659787) (lf 7969786166841337839658) (lf 84023517546404981246148614)) (node (lf 136902151184567) (lf 100062672109596) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609976533143) (lf 136347495776308) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162391) (lf 6124985639985762959368) (lf 3162391) (lf 3162391))) (node (node (lf 35736342732825) (lf 112158642372619) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115221553312) (lf 8456585244) (lf 106115221553312) (lf 106115221553312)) (node (lf 1008928926440472734) (lf 8855464081656258527296) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391821) (lf 6124994649384040972300) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1237127) (lf 9060024344) (lf 118757188632596) (lf 1237127)) (node (lf 1400875) (lf 126450682724376) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104516) (lf 8264961094718503436332) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856929871) (lf 136347898544234) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14026940557) (lf 136348502523932) (lf 118757993938976) (lf 14026940557)) (node (lf 91880723694654925561987088) (lf 100059182333980) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728595) (lf 963875879145439284) (lf 1728595) (lf 1728595)) (node (lf 1117028512710705334) (lf 1103500666968145956) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 48929945346057) (lf 126452897726516) (lf 7969930285327948841008) (lf 48929945346057)) (node (lf 104466155454618) (lf 954868679756480540) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287332377) (lf 918834387998048310) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227941) (lf 7305586267904576503816) (lf 3227941) (lf 3227941))) (node (node (lf 1008911880453079184) (lf 1117010364661170262) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55531042021443) (lf 94566456066088) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890896033) (lf 8265105227498765598796) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424599) (lf 93467883945996) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548883) (lf 3424615) (lf 7674521155976508391444) (lf 548883)) (node (lf 8338730055520019054755) (lf 136348771008632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 102261695397928) (lf 125908377182341) (lf 125908377182341)) (node (lf 195719848542244) (lf 8486511196778003169364) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1155085) (lf 9060565016) (lf 7231871356900223533078) (lf 1155085)) (node (lf 3288702989) (lf 1080969471201902616) (lf 3288702989) (lf 3288702989)) (node (lf 6376005711) (lf 8412670155297269645356) (lf 6376005711) (lf 6376005711)) (node (lf 132507191877809) (lf 1103478675124649996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013756563) (lf 126453166161960) (lf 111061680865316) (lf 12013756563)) (node (lf 92484965266054652776169490) (lf 1008900880973791260) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1531272257522516036) (lf 1035944469373550644) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162371) (lf 134704671424600) (lf 3162371) (lf 3162371))) (node (node (lf 2214830101) (lf 963870384875814966) (lf 15973417070) (lf 2214830101)) (node (lf 69823216672815) (lf 1035944469373550620) (lf 69823216672815) (lf 69823216672815)) (node (lf 14967005387) (lf 8855392020763685584954) (lf 14967005387) (lf 14967005387)) (node (lf 3277107) (lf 8191102041038283653128) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1597603) (lf 3391859) (lf 7010501419716539875348) (lf 1597603)) (node (lf 1026915284114751620) (lf 8455946264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027382981) (lf 1008923970718318632) (lf 14027382981) (lf 14027382981)) (node (lf 13208400238163494748198) (lf 1117009264277127252) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1187979) (lf 9328558108) (lf 7305766419586253045782) (lf 1187979)) (node (lf 1062946280693858444) (lf 1117009263874179096) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714439) (lf 94566456573996) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 1103489670777962516) (lf 2007219) (lf 2007219))) (node (node (lf 116558232961156) (lf 1035922481624170540) (lf 12349390886) (lf 116558232961156)) (node (lf 105015777091751) (lf 7113965596) (lf 105015777091751) (lf 105015777091751)) (node (lf 47834326425623) (lf 1117015860944044084) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 5682227753418909384712) (lf 3178765) (lf 3178765))) (node (node (lf 10805829783) (lf 102263037575179) (lf 10805829783) (lf 10805829783)) (node (lf 4362592305) (lf 123153758814236) (lf 4362592305) (lf 4362592305)) (node (lf 69825498701911) (lf 9150503900445091135552) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293509) (lf 7969903241739952013320) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 12349243412) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1026915279751708696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 864785690750517292) (lf 1663051) (lf 1663051)) (node (lf 1630363545428901930) (lf 1080987064327864416) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 2214731789) (lf 125353386082332) (lf 90170691190816) (lf 2214731789)) (node (lf 12819226795) (lf 125351439925272) (lf 12819226795) (lf 12819226795)) (node (lf 16174948559) (lf 918836583665713204) (lf 16174948559) (lf 16174948559)) (node (lf 8523800679) (lf 134702523744288) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782145171) (lf 116557292929076) (lf 7969903260431649685546) (lf 118209782145171)) (node (lf 16644513974) (lf 864793387331960860) (lf 16644513974) (lf 16644513974)) (node (lf 9076798002144061571222) (lf 136347898544180) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293463) (lf 7305577260705321746440) (lf 3293463) (lf 3293463))) (node (node (lf 53328528744465) (lf 1035944471588290644) (lf 53328528744465) (lf 53328528744465)) (node (lf 5033746499) (lf 94561490010152) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 8855473088855513284672) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178833) (lf 82472767504396) (lf 3178833) (lf 3178833)))) (node (node (node (lf 22541666164741) (lf 3489857547) (lf 7969687076654419230742) (lf 22541666164741)) (node (lf 102815948431523) (lf 8456142872) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082885) (lf 819749698637578284) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574799) (lf 1103464381204840456) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879587985) (lf 8455946251) (lf 7305658340891777351716) (lf 11879587985)) (node (lf 132503030849709) (lf 116553870016540) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839151171) (lf 105560230330420) (lf 5839151171) (lf 5839151171)) (node (lf 206716307161176) (lf 1103486373450989606) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48930482233353) (lf 7113965579) (lf 891817192172601406) (lf 48930482233353)) (node (lf 483381) (lf 1035933474257109020) (lf 483381) (lf 483381)) (node (lf 12691900407449987481624) (lf 8412724203990356328502) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3260711) (lf 5903651732698609958920) (lf 3260711) (lf 3260711))) (node (node (lf 2617548835) (lf 1117015860944044043) (lf 2617548835) (lf 2617548835)) (node (lf 11953868503918561476612) (lf 112155286732840) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1013431976446263456) (lf 963882478899740748) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244383) (lf 96766418878476) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 6051225691885624573972) (lf 1138821)) (node (lf 55528357437477) (lf 100059182235672) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687948871) (lf 1008911876090232872) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307497435301) (lf 1008922873220038740) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000834017446539126980612) (lf 131948911722507) (lf 8191102048734865047574) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 963882476215304216) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 8486466138791496826924) (lf 7449731147) (lf 7449731147)) (node (lf 132507124760752) (lf 1103490769752735756) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 46730922074131) (lf 9060728872) (lf 118758262374436) (lf 46730922074131)) (node (lf 12550824099) (lf 1080958476085461020) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 116556688949300) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260675) (lf 1103500668712976446) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 100064014286859) (lf 114362497499206) (lf 1302559)) (node (lf 106115691405487) (lf 116556688949276) (lf 106115691405487) (lf 106115691405487)) (node (lf 122060556353738) (lf 9150593969139103825978) (lf 122060556353738) (lf 122060556353738)) (node (lf 3522869) (lf 828759097586614280) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 90169885884436) (lf 1409359877)) (node (lf 56628003282983) (lf 116553870016536) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027382921) (lf 1035953265466703912) (lf 14027382921) (lf 14027382921)) (node (lf 131407143297191) (lf 8486529212276024311894) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 102258473926667) (lf 114359276273686) (lf 1695889)) (node (lf 7449485359) (lf 1035945568885194776) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192783) (lf 864791188308672564) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859795) (lf 1103503964429336596) (lf 1859795) (lf 1859795))) (node (node (lf 30238247673875) (lf 1116987273641295883) (lf 7969903258232626429990) (lf 30238247673875)) (node (lf 105015642841255) (lf 837769590141796380) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748119) (lf 1080989262411497524) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326221) (lf 6272523563778688778248) (lf 3326221) (lf 3326221))) (node (node (lf 12819095707) (lf 1080969471201902603) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 1117018059967332380) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913288357382309134366) (lf 954868682575216704) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3227975) (lf 118756383326216) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 9059926027) (lf 7969876226739257507860) (lf 13221666949)) (node (lf 26940786663461) (lf 100059182432280) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980291) (lf 1008900880973856812) (lf 13758980291) (lf 13758980291)) (node (lf 16175177933) (lf 1117018059967381604) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473609) (lf 126450682527755) (lf 855785095008075808) (lf 3288473609)) (node (lf 16040583343) (lf 1080990361923141656) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 1026922976333217844) (lf 14027432081) (lf 14027432081)) (node (lf 7986798647) (lf 1103503965234642976) (lf 7986798647) (lf 7986798647))) (node (node (lf 963870385950048390) (lf 117653515960331) (lf 891813893100847152) (lf 963870385950048390)) (node (lf 4228341811) (lf 1008908577555300380) (lf 4228341811) (lf 4228341811)) (node (lf 1777753) (lf 9150422830154240180278) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 5682272789415183171592) (lf 3277083) (lf 3277083))) (node (node (lf 87046201075363972919820304) (lf 1117009265149542484) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235326147) (lf 918828887084204072) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738332016672) (lf 1080969472141819968) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375445) (lf 6051252709085342334988) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740061023700435124228) (lf 105562176487448) (lf 7969714098252183502870) (lf 9740061023700435124228)) (node (lf 837765199746654346) (lf 963870381587218456) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912724033677) (lf 837764095804915756) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192058031) (lf 134702523547656) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675923) (lf 9060122664) (lf 93469494558756) (lf 1543675923)) (node (lf 132503030833297) (lf 126450682626076) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 954875276826345524) (lf 14295916739) (lf 14295916739)) (node (lf 136905708437688) (lf 1103500667370799146) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1269787) (lf 131948911951883) (lf 909834889216999492) (lf 1269787)) (node (lf 532525) (lf 105561572507676) (lf 532525) (lf 532525)) (node (lf 15101272279) (lf 1035927978309894198) (lf 15101272279) (lf 15101272279)) (node (lf 3457321) (lf 7969714090555602108424) (lf 3457321) (lf 3457321))) (node (node (lf 3422871587) (lf 125352782102535) (lf 3422871587) (lf 3422871587)) (node (lf 15369543875) (lf 125351036878888) (lf 15369543875) (lf 15369543875)) (node (lf 7181475939) (lf 8855473095452583051340) (lf 7181475939) (lf 7181475939)) (node (lf 3408225) (lf 12349177868) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 5903633724897170210836) (lf 155653)) (node (lf 12013838499) (lf 131948912394251) (lf 12013838499) (lf 12013838499)) (node (lf 13758931077) (lf 8456142888) (lf 13758931077) (lf 13758931077)) (node (lf 15369789603) (lf 8265105231896812109908) (lf 15369789603) (lf 15369789603))) (node (node (lf 221195) (lf 116557561364504) (lf 6493992586751244533782) (lf 221195)) (node (lf 3288703019) (lf 918836583665713176) (lf 3288703019) (lf 3288703019)) (node (lf 8707800064226900869260) (lf 9150449846254446313516) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080995317645164718) (lf 16442785800) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10134659219) (lf 116553870016519) (lf 855785095276511268) (lf 10134659219)) (node (lf 1080969475564880016) (lf 94561490010140) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1728707) (lf 112157300195380) (lf 1728707) (lf 1728707)) (node (lf 2007261) (lf 1103496269726875696) (lf 2007261) (lf 2007261))) (node (node (lf 12550660251) (lf 136348770959412) (lf 13289062470) (lf 12550660251)) (node (lf 1564735) (lf 112157300195356) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 8412580091001303466042) (lf 16711885013) (lf 16711885013)) (node (lf 3260715) (lf 828752500516749320) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335431) (lf 3375473) (lf 828750302298767380) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 117653515763736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430036163) (lf 1080976068271767592) (lf 14430036163) (lf 14430036163)) (node (lf 1099008066820014244) (lf 1035944469642133588) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 774698310208405636) (lf 9060024348) (lf 7969786155846221561878) (lf 774698310208405636)) (node (lf 130304007577765) (lf 112158642372632) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 1008900882987483180) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 1103464382010146836) (lf 811091) (lf 811091))) (node (node (lf 46732801187861) (lf 94567328546860) (lf 828759099599880230) (lf 46732801187861)) (node (lf 1499191) (lf 105557411659804) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1080981565829988404) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3383707) (lf 16443326538) (lf 3383707) (lf 3383707))) (node (node (lf 2080595991) (lf 1035930175722176519) (lf 118760812511306) (lf 2080595991)) (node (lf 105015911309471) (lf 1117010363385823260) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843421) (lf 102263037968442) (lf 1843421) (lf 1843421)) (node (lf 3277119) (lf 972878683709308936) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 828755799856988180) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 136347495235608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564335753) (lf 131948912394280) (lf 14564335753) (lf 14564335753)) (node (lf 1108012517094375590) (lf 8486529217773582450784) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433735) (lf 116553869918219) (lf 6051252716781923729434) (lf 1433735)) (node (lf 7449468967) (lf 1026943867054456856) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502292496) (lf 1026920777309929524) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007269) (lf 134702523662358) (lf 2007269) (lf 2007269))) (node (node (lf 47832446984211) (lf 102258474123275) (lf 122056931524646) (lf 47832446984211)) (node (lf 9076626847213796245654) (lf 1008906378532012060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631447) (lf 1117019159478976564) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293455) (lf 5682263782215928414216) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 1035940073810214988) (lf 1318945) (lf 1318945)) (node (lf 106115624272048) (lf 126452293746716) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025162911) (lf 9150593972437638709312) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195211) (lf 7969660049559096819724) (lf 3195211) (lf 3195211)))) (node (node (node (lf 319495) (lf 9059926040) (lf 7969930269934786052116) (lf 319495)) (node (lf 1333088032240467976) (lf 117653515960344) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 44535388921869) (lf 1116987273641361452) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 9150666050922397696102) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 131950455947292) (lf 8191246169420499304480) (lf 9731940489)) (node (lf 62126769446957) (lf 131949851967512) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101206673) (lf 102263037575220) (lf 15101206673) (lf 15101206673)) (node (lf 16577781975) (lf 134702523777060) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945346069) (lf 123154631229492) (lf 8191246178216592326704) (lf 48929945346069)) (node (lf 105015911211163) (lf 1116994970222805020) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348761) (lf 9150449851752004452406) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244321) (lf 6493929528659879837704) (lf 3244321) (lf 3244321))) (node (node (lf 105563922088080) (lf 1080981565829988363) (lf 105563922088080) (lf 105563922088080)) (node (lf 15235375299) (lf 94565113888808) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179297) (lf 954875278302806092) (lf 123710025179297) (lf 123710025179297)) (node (lf 3539285) (lf 90169349013516) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 155659) (lf 3539301) (lf 828744804740546580) (lf 155659)) (node (lf 15235080355) (lf 1117024657037197323) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 954865381221548072) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 9150548947436481200212) (lf 1876069) (lf 1876069))) (node (node (lf 1269899) (lf 123154362794008) (lf 8781388851895389683734) (lf 1269899)) (node (lf 3020251149) (lf 1008911876090232856) (lf 3020251149) (lf 3020251149)) (node (lf 1695823) (lf 918828890439909420) (lf 1695823) (lf 1695823)) (node (lf 202317723713616) (lf 1103472078054785036) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10403111059) (lf 123151745089547) (lf 107763145932836) (lf 10403111059)) (node (lf 3557187603) (lf 918828887084204060) (lf 3557187603) (lf 3557187603)) (node (lf 48933972369429) (lf 963886874261880884) (lf 48933972369429) (lf 48933972369429)) (node (lf 1720444884563640414) (lf 134703329247300) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143888236557) (lf 864791193073483830) (lf 999917876880851032) (lf 18143888236557)) (node (lf 69823216705591) (lf 963886874261880860) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832787659) (lf 8486421110491804434490) (lf 14832787659) (lf 14832787659)) (node (lf 3211569) (lf 828753600028393480) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 3482023) (lf 6125057704176870785044) (lf 1597579)) (node (lf 125355869642914) (lf 7113768984) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503909063) (lf 1026937269984591912) (lf 15503909063) (lf 15503909063)) (node (lf 61029808136231) (lf 116556689129556) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 918828891447050372) (lf 94567328481308) (lf 972878684648833046) (lf 918828891447050372)) (node (lf 1062946280693907620) (lf 1035944469373550616) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972619) (lf 1035922480751755308) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 1103478675661520916) (lf 2023669) (lf 2023669))) (node (node (lf 10000416900) (lf 963864884028997643) (lf 891813892429758502) (lf 10000416900)) (node (lf 11437512780695877238806) (lf 123151745187868) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775721031) (lf 1035951066443415604) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260681) (lf 16443490398) (lf 3260681) (lf 3260681))) (node (node (lf 6375596055) (lf 1080966172666970123) (lf 122060286967896) (lf 6375596055)) (node (lf 864796144030826654) (lf 123152416636956) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305037) (lf 8265060184905422045248) (lf 15101305037) (lf 15101305037)) (node (lf 3178821) (lf 7969885227341442498568) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 936849887495585812) (lf 10000343173)) (node (lf 127005875298467) (lf 954857684640038936) (lf 127005875298467) (lf 127005875298467)) (node (lf 118760544960648) (lf 136347898544168) (lf 118760544960648) (lf 118760544960648)) (node (lf 61030076604459) (lf 8855473106447699329120) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 123154362794012) (lf 12349292570) (lf 1695919)) (node (lf 12819243183) (lf 1117015860944044056) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573325) (lf 1116992771199516724) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 1103472079396962336) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279848181766) (lf 112155286732807) (lf 96768432144426) (lf 84023517546408279848181766)) (node (lf 12886417590) (lf 1080963973643681820) (lf 12886417590) (lf 12886417590)) (node (lf 135804653068439) (lf 8456585268) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211543) (lf 6493920521460625080328) (lf 3211543) (lf 3211543))) (node (node (lf 53328528777241) (lf 963886877550231636) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 1117024657037197340) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 9150611986836148224064) (lf 1843297) (lf 1843297)) (node (lf 3440973) (lf 6272568601973985820684) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1368199) (lf 94560952975371) (lf 8781623037976501747732) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 7113965592) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920104460) (lf 8412535047308448284716) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856929839) (lf 1117024657439916144) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10805715081) (lf 136347495137291) (lf 122056528871456) (lf 10805715081)) (node (lf 91882494582086001678942224) (lf 102258474024988) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 1008911876090232884) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 16443015204) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 126450682724363) (lf 8191327243009885143088) (lf 18143619751945)) (node (lf 104466155389082) (lf 963875879145439260) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426865689) (lf 8412679167994082541622) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309861) (lf 7969669054559328321544) (lf 3309861) (lf 3309861))) (node (node (lf 1008911880453079184) (lf 117656804900950) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55531042086981) (lf 100059182432296) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714764496) (lf 8412679180088710447180) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490135) (lf 828759097855049740) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548899) (lf 3457383) (lf 7969669061156398088212) (lf 548899)) (node (lf 1351717) (lf 2684583960) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 1080966172666970152) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603336999258325028) (lf 1008922871877861460) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 42334217805837) (lf 9329000472) (lf 7305658333195195957270) (lf 42334217805837)) (node (lf 3020201997) (lf 1116998268757737496) (lf 3020201997) (lf 3020201997)) (node (lf 7449747535) (lf 954857686116761644) (lf 7449747535) (lf 7449747535)) (node (lf 132507124990160) (lf 134702523580428) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14161240211) (lf 7113867271) (lf 8191291207615796346916) (lf 14161240211)) (node (lf 12550856883) (lf 1026915279751708700) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522515988) (lf 116555346772020) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3187075) (lf 2007224) (lf 3187075) (lf 3187075))) (node (node (lf 2214830093) (lf 1035927978913873974) (lf 118760007204926) (lf 2214830093)) (node (lf 69823216672799) (lf 116555346771996) (lf 69823216672799) (lf 69823216672799)) (node (lf 14967005339) (lf 9150539925943575281722) (lf 14967005339) (lf 14967005339)) (node (lf 3391797) (lf 91268592222216) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 7305649324896429572116) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 94560953106456) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564253893) (lf 1117010363385823272) (lf 14564253893) (lf 14564253893)) (node (lf 13208400242012120989734) (lf 8412724221582542372950) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1187975) (lf 100064618266652) (lf 7969849206241004863510) (lf 1187975)) (node (lf 3288719403) (lf 116556688949272) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 9150666019036560490540) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 1103490770289606676) (lf 2023651) (lf 2023651))) (node (node (lf 116558232961156) (lf 94565113888779) (lf 7969885243834116915238) (lf 116558232961156)) (node (lf 105015777091735) (lf 131948911951900) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641372183) (lf 123153758814260) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 5903588682303826657288) (lf 3195149) (lf 3195149))) (node (node (lf 12819112095) (lf 963875882433953856) (lf 12819112095) (lf 12819112095)) (node (lf 4362592289) (lf 1035953265466703900) (lf 4362592289) (lf 4362592289)) (node (lf 69825498701903) (lf 918839885556187200) (lf 69825498701903) (lf 69825498701903)) (node (lf 3342661) (lf 7969930263337716285448) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 1071957876316946452) (lf 11074117765)) (node (lf 1035927981061849222) (lf 1035922479140667416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175202411205714526218) (lf 918828887084269612) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1630361895557480490) (lf 8855473108646722584676) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288473613) (lf 125351036682251) (lf 7969741125347505913888) (lf 3288473613)) (node (lf 16040452267) (lf 1080989262411497496) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353743) (lf 954865381221548084) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523800663) (lf 1103486373048336416) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782210711) (lf 116553870114827) (lf 111062083518506) (lf 118209782210711)) (node (lf 136352328261814) (lf 918836583665713180) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076770979996205891734) (lf 8412553067204515938358) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3424537) (lf 7969660047360073564168) (lf 3424537) (lf 3424537))) (node (node (lf 53330676293657) (lf 116557561544788) (lf 53330676293657) (lf 53330676293657)) (node (lf 13356277955) (lf 819749693805658152) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 1080969471202246720) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211601) (lf 6051225687487578062860) (lf 3211601) (lf 3211601)))) (node (node (node (lf 22541666230281) (lf 9328558104) (lf 84672461881366) (lf 22541666230281)) (node (lf 102816082649251) (lf 864791188308672536) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510062301387) (lf 7084387488397454164012) (lf 121510062301387) (lf 121510062301387)) (node (lf 69826572574767) (lf 1103472077786349576) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14027071633) (lf 94560953106443) (lf 7969741127546529169444) (lf 14027071633)) (node (lf 132504104607919) (lf 117653515862044) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839151123) (lf 1080969471201902644) (lf 5839151123) (lf 5839151123)) (node (lf 25233924184) (lf 1103496269055787046) (lf 25233924184) (lf 25233924184))) (node (node (lf 10330573015638421454868) (lf 9329000500) (lf 972881985465417790) (lf 10330573015638421454868)) (node (lf 483373) (lf 105560230330396) (lf 483373) (lf 483373)) (node (lf 123709622509781) (lf 8855446061760190873654) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309863) (lf 7969687068957837836296) (lf 3309863) (lf 3309863))) (node (node (lf 2885984291) (lf 123153758814219) (lf 2885984291) (lf 2885984291)) (node (lf 11953940561512599404548) (lf 116553870114856) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1013430876934635680) (lf 8486511192379956658252) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3277151) (lf 882806691430170636) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 6125012668180596998164) (lf 1204357)) (node (lf 55528894308389) (lf 102258473926680) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027664488512300269574) (lf 1026926274868150312) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1099008066820260036) (lf 1026937270387376212) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 81000834017453136196747268) (lf 136348502523928) (lf 91269531746326) (lf 81000834017453136196747268)) (node (lf 130304007577771) (lf 1026932871938015256) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989319) (lf 9150548925446248644652) (lf 6375989319) (lf 6375989319)) (node (lf 132506990543024) (lf 1103496267310956556) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 46732801122323) (lf 8456044555) (lf 8781623046772594769956) (lf 46732801122323)) (node (lf 12550824083) (lf 1116987273641295900) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 1008923970718318644) (lf 119311307415701) (lf 119311307415701)) (node (lf 3318163) (lf 1103503967247908926) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 954865384912748602) (lf 8191327255104513048646) (lf 2214846491)) (node (lf 106115691405471) (lf 1026938369496236060) (lf 106115691405471) (lf 106115691405471)) (node (lf 122060556353690) (lf 1026922978078392378) (lf 122060556353690) (lf 122060556353690)) (node (lf 3359031) (lf 7305703361494888349704) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 6494001592850987663380) (lf 2483101701)) (node (lf 56628540153895) (lf 117653515862040) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564253833) (lf 1117018059967332392) (lf 14564253833) (lf 14564253833)) (node (lf 135805189808295) (lf 8855464093750886432854) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302667) (lf 102263909990428) (lf 8191327228716233981974) (lf 1302667)) (node (lf 3154468903) (lf 117654858416152) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 918834384642424884) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 16442884116) (lf 1859763) (lf 1859763))) (node (node (lf 47830433718291) (lf 1116987274916986924) (lf 7969930279830390702118) (lf 47830433718291)) (node (lf 105015642742935) (lf 864791188308672540) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 1117018059967332404) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162383) (lf 6493884492663606050824) (lf 3162383) (lf 3162383))) (node (node (lf 14966579355) (lf 1116998269764829248) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389089) (lf 125352782102556) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321431) (lf 963875880487796800) (lf 15101321431) (lf 15101321431)) (node (lf 3260743) (lf 122054918258696) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 9060122635) (lf 7969885233938512265236) (lf 13221798021)) (node (lf 22542605918217) (lf 102258474123288) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198019) (lf 1026915279751774252) (lf 13893198019) (lf 13893198019)) (node (lf 16175177901) (lf 9150666049822886068324) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957257) (lf 7113768967) (lf 891813892027105312) (lf 5435957257)) (node (lf 1450033) (lf 126452293746712) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 1035930175722176564) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986667575) (lf 16442982432) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870386419851398) (lf 117657073008692) (lf 936849889374634032) (lf 963870386419851398)) (node (lf 4228341803) (lf 1026922976333217820) (lf 4228341803) (lf 4228341803)) (node (lf 53332287348821) (lf 7822284278442500816950) (lf 53332287348821) (lf 53332287348821)) (node (lf 3391773) (lf 5903633718300100444168) (lf 3391773) (lf 3391773))) (node (node (lf 87046201075363972919787536) (lf 116557293273172) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624729795) (lf 954857684640038952) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401054597152) (lf 1116998269160849472) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391829) (lf 6125039685380314759180) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9740061028098481635332) (lf 112159246352408) (lf 8191075027137100775446) (lf 9740061028098481635332)) (node (lf 837764100167843978) (lf 1008906378532012056) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510062301325) (lf 9150422824656682041388) (lf 121510062301325) (lf 121510062301325)) (node (lf 131957436235982) (lf 1103486371437723656) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1812127763) (lf 3489988619) (lf 828759099465662500) (lf 1812127763)) (node (lf 132504104607889) (lf 7113867292) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 963882476215304244) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521802424) (lf 16443064362) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10404098780955983101962) (lf 131950724382772) (lf 936856486981271620) (lf 10404098780955983101962)) (node (lf 532509) (lf 954875276826345500) (lf 532509) (lf 532509)) (node (lf 136904298930391) (lf 100064014712886) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522857) (lf 8191075019440519381000) (lf 3522857) (lf 3522857))) (node (node (lf 6644097059) (lf 125352782102539) (lf 6644097059) (lf 6644097059)) (node (lf 125907840311491) (lf 126450682724392) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806307) (lf 1035940072937799756) (lf 6778806307) (lf 6778806307)) (node (lf 3440993) (lf 111060070252556) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 6051207677487115059220) (lf 286725)) (node (lf 15235063971) (lf 136348770959466) (lf 15235063971) (lf 15235063971)) (node (lf 15369674949) (lf 1026920777309929512) (lf 15369674949) (lf 15369674949)) (node (lf 15504007363) (lf 8412679184486756958292) (lf 15504007363) (lf 15504007363))) (node (node (lf 352267) (lf 117653515730951) (lf 828752501456273430) (lf 352267)) (node (lf 26941055131661) (lf 1008908577555300376) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 7822338316140471222316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407076245678) (lf 1103463281961631756) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403094675) (lf 116557292929064) (lf 972878685588357156) (lf 10403094675)) (node (lf 1080969475564863632) (lf 819749693805658140) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1728659) (lf 1080976068271767604) (lf 1728659) (lf 1728659)) (node (lf 1941725) (lf 1103500667773452336) (lf 1941725) (lf 1941725))) (node (node (lf 12550627475) (lf 9060728884) (lf 936859785516154954) (lf 12550627475)) (node (lf 35738356244535) (lf 1080976068271767580) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711950553) (lf 8855301948771138011194) (lf 16711950553) (lf 16711950553)) (node (lf 3309867) (lf 7305649318299359805448) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3408241) (lf 7969714097152671875092) (lf 1597575)) (node (lf 125905692565667) (lf 123151744991256) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503777987) (lf 1117004865827602472) (lf 15503777987) (lf 15503777987)) (node (lf 1892455) (lf 8855473099850629562452) (lf 1892455) (lf 1892455))) (node (node (lf 918813498284261508) (lf 2684583947) (lf 96767089967126) (lf 918813498284261508)) (node (lf 130304007577741) (lf 963886874261880856) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 9150611975841031946284) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 1103469879568367636) (lf 811059) (lf 811059))) (node (node (lf 46732801122309) (lf 837764098019508268) (lf 7305703377987562766374) (lf 46732801122309)) (node (lf 34638307581975) (lf 112155286732828) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834291348) (lf 1117010363385823284) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178761) (lf 16443375696) (lf 3178761) (lf 3178761))) (node (node (lf 4228112411) (lf 1035930177937129530) (lf 118761215164496) (lf 4228112411)) (node (lf 864796144299327662) (lf 117656200593436) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1810645) (lf 9150666026733141884986) (lf 1810645) (lf 1810645)) (node (lf 3309887) (lf 999900281473581064) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 828759098391920660) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 8456044568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118761216065732) (lf 136347495776296) (lf 118761216065732) (lf 118761216065732)) (node (lf 1108016365720617126) (lf 8855464099248444571744) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695879) (lf 116557561364508) (lf 6125039693076896153626) (lf 1695879)) (node (lf 7449600047) (lf 1035951066443415576) (lf 7449600047) (lf 7449600047)) (node (lf 12396716465226540220432) (lf 1035927976698888244) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007253) (lf 1103496267982045206) (lf 2007253) (lf 2007253))) (node (node (lf 84022336846697872777953286) (lf 102263909990452) (lf 130853024677926) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 1026920777309929500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 126452293746740) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326223) (lf 5903624711100845686792) (lf 3326223) (lf 3326223))) (node (node (lf 53328528793629) (lf 112157300195339) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115624272032) (lf 131948912394268) (lf 106115624272032) (lf 106115624272032)) (node (lf 14967038159) (lf 1008911878103760960) (lf 14967038159) (lf 14967038159)) (node (lf 3244363) (lf 81373255860236) (lf 3244363) (lf 3244363)))) (node (node (node (lf 581639) (lf 1879244811) (lf 114359142055956) (lf 581639)) (node (lf 1333091880732508168) (lf 123151745187864) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 42336231399437) (lf 94566456131628) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929895) (lf 1117019159881777254) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715085) (lf 131948911755275) (lf 7969903254934091546656) (lf 10805715085)) (node (lf 62126769446953) (lf 94560953106460) (lf 62126769446953) (lf 62126769446953)) (node (lf 16174948497) (lf 918839882200645684) (lf 16174948497) (lf 16174948497)) (node (lf 16577781943) (lf 1103486373316771876) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768329) (lf 125353386082356) (lf 108863462883376) (lf 18143619768329)) (node (lf 102816351084699) (lf 102263037575196) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882073) (lf 7822338321638029361206) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277089) (lf 828744803935240200) (lf 3277089) (lf 3277089))) (node (node (lf 123156108132496) (lf 1117010364392734806) (lf 123156108132496) (lf 123156108132496)) (node (lf 8338874188302428700867) (lf 1080958476085461032) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 9150539935839179931724) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359063) (lf 91268860657676) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548875) (lf 3359079) (lf 7010438369321756573716) (lf 548875)) (node (lf 12013887651) (lf 131949851967499) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 1008908577555300392) (lf 117111747289221) (lf 117111747289221)) (node (lf 55531981545509) (lf 963886876946251860) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1400971) (lf 125353386082328) (lf 6494001593950499291158) (lf 1400971)) (node (lf 3288703013) (lf 1026926274868150296) (lf 3288703013) (lf 3288703013)) (node (lf 5436465227) (lf 7896161321232462676012) (lf 5436465227) (lf 5436465227)) (node (lf 202317723713584) (lf 1103473177566429196) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12013723795) (lf 125353386082344) (lf 7969885242734605287460) (lf 12013723795)) (node (lf 3959873587) (lf 954857684640038940) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 1008922871206674484) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884563640382) (lf 134703463465030) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 15944730714125) (lf 954863185621057590) (lf 14497022040) (lf 15944730714125)) (node (lf 69823216705583) (lf 1008922871206674460) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832787611) (lf 918836585679126586) (lf 14832787611) (lf 14832787611)) (node (lf 3244337) (lf 7305658325498614562824) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 3506545) (lf 6493992585651732906004) (lf 1335443)) (node (lf 1026915284114751620) (lf 131948911755288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023044291) (lf 116555346772008) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400242012121219142) (lf 9150666041026793046100) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 385055) (lf 9060122652) (lf 999900282413105174) (lf 385055)) (node (lf 1062946280693907596) (lf 116555346771992) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714443) (lf 1080958476085968940) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 134702523645972) (lf 2007267) (lf 2007267))) (node (node (lf 116558232961156) (lf 1026915282100977708) (lf 972878685722574886) (lf 116558232961156)) (node (lf 101717107957927) (lf 125351036878876) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775720983) (lf 123152416636980) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293449) (lf 16443621486) (lf 3293449) (lf 3293449))) (node (node (lf 6375858207) (lf 1116994971229945914) (lf 130856380121176) (lf 6375858207)) (node (lf 860289795624386718) (lf 1080987063388209180) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832804045) (lf 918839884214009920) (lf 14832804045) (lf 14832804045)) (node (lf 3195205) (lf 8191246156226359771144) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 972878684514615316) (lf 11074084997)) (node (lf 127005875364007) (lf 963864884028997656) (lf 127005875364007) (lf 127005875364007)) (node (lf 118761216065672) (lf 819749693805723692) (lf 118761216065672) (lf 118761216065672)) (node (lf 1630363545429098570) (lf 1035951068054077536) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7600842271574581133446) (lf 123151744991243) (lf 7969732118148251156512) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 123153758814232) (lf 16040468655) (lf 16040468655)) (node (lf 132505178595533) (lf 100064014286900) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121147479) (lf 1103473178908606496) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279781031942) (lf 112159246352436) (lf 999900283755282474) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 1116992771199516700) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798002144061571270) (lf 1117024657037197364) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227927) (lf 828743704423596040) (lf 3227927) (lf 3227927))) (node (node (lf 53328528777233) (lf 1008922873824018516) (lf 53328528777233) (lf 53328528777233)) (node (lf 4765294659) (lf 131949851967516) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1026926276613275712) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457357) (lf 6493929530858903093260) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1630343) (lf 3489857543) (lf 122055723565076) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 131948911951896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495237412451287052) (lf 819749697295401004) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574823) (lf 1103458883646619656) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879456905) (lf 136348770959388) (lf 828753601907441700) (lf 11879456905)) (node (lf 91882494649641645491159056) (lf 105557411561500) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5704933443) (lf 1026926274868150324) (lf 5704933443) (lf 5704933443)) (node (lf 206716307161176) (lf 1103475378334548006) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48930482233365) (lf 7113965575) (lf 118759067680816) (lf 48930482233365)) (node (lf 102816283967642) (lf 1008911876090232860) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526963769369) (lf 8486466144289054965814) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162407) (lf 8191029983444245594120) (lf 3162407) (lf 3162407))) (node (node (lf 123158188531856) (lf 1026943867054456843) (lf 123158188531856) (lf 123158188531856)) (node (lf 55530505150469) (lf 102258474123304) (lf 55530505150469) (lf 55530505150469)) (node (lf 1013431976714764448) (lf 8486466156383682871372) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227993) (lf 7674638245168773726220) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 8191029990041315360788) (lf 77978150488493595035746308)) (node (lf 55528088969251) (lf 94560953008152) (lf 55528088969251) (lf 55528088969251)) (node (lf 1630279) (lf 954868679756480552) (lf 1630279) (lf 1630279)) (node (lf 195719848296484) (lf 8855446078252865290324) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 80999653353768227677749252) (lf 131948911722503) (lf 7674593214670058078230) (lf 80999653353768227677749252)) (node (lf 11068262641749675245580) (lf 105561572507672) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5302214727) (lf 954857687458938924) (lf 5302214727) (lf 5302214727)) (node (lf 132507124990128) (lf 1103486371706159116) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7748434236364146507923) (lf 136348502523944) (lf 114360215797796) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 1035922479140667420) (lf 12282388643) (lf 12282388643)) (node (lf 12544182333624451366932) (lf 1080980466318344244) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195139) (lf 1103489673596534846) (lf 3195139) (lf 3195139))) (node (node (lf 1946329101) (lf 1116992772206690358) (lf 118760409858116) (lf 1946329101)) (node (lf 96111964126363120197550110) (lf 1080980466318344220) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14966939803) (lf 954865384040333370) (lf 14966939803) (lf 14966939803)) (node (lf 3473717) (lf 6494019600652427411464) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1089541) (lf 3506547) (lf 7674584206371291693076) (lf 1089541)) (node (lf 1368103) (lf 3489988632) (lf 1368103) (lf 1368103)) (node (lf 13356277897) (lf 1026943867054456872) (lf 13356277897) (lf 13356277897)) (node (lf 131407143526567) (lf 9150593984532266614870) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302673) (lf 100059182235659) (lf 8191246163922941165590) (lf 1302673)) (node (lf 3288719399) (lf 1008923970718318616) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1080958477025542188) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 1103496267847827476) (lf 2023635) (lf 2023635))) (node (node (lf 14228299908) (lf 94567328989228) (lf 8191246172719034187814) (lf 14228299908)) (node (lf 101717107859607) (lf 136347495333916) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 1035953265466703924) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 6051162634893771505672) (lf 3244301) (lf 3244301))) (node (node (lf 14966595743) (lf 963875879145439243) (lf 14966595743) (lf 14966595743)) (node (lf 35738356162593) (lf 125351439925276) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701855) (lf 954868681233039424) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162439) (lf 114358336749576) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 7969849205141493235732) (lf 13221601413)) (node (lf 1035927981531652230) (lf 94565113888792) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 954857684640104492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164155175485482) (lf 1035953267077333092) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5435957261) (lf 125353654517788) (lf 91270202834976) (lf 5435957261)) (node (lf 12819226791) (lf 125352782102552) (lf 12819226791) (lf 12819226791)) (node (lf 15101206733) (lf 963872580610506804) (lf 15101206733) (lf 15101206733)) (node (lf 8523800631) (lf 1103496268653133856) (lf 8523800631) (lf 8523800631))) (node (node (lf 819742003734659206) (lf 116557561364532) (lf 118758665027626) (lf 819742003734659206)) (node (lf 16644571321) (lf 954865381221548060) (lf 16644571321) (lf 16644571321)) (node (lf 9076798002144061472918) (lf 837769593363054646) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3490073) (lf 8191020976244990836744) (lf 3490073) (lf 3490073))) (node (node (lf 87045020344130017658339344) (lf 1080980466318344203) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13624713411) (lf 837764092583575592) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 105561572851776) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244369) (lf 6125012663782550487052) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79790579942186610048679940) (lf 100064618266648) (lf 6125039690877872898070) (lf 79790579942186610048679940)) (node (lf 6862972516324592599178) (lf 918834384642424856) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 8264979109117012951084) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324327) (lf 1103473177297993736) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14027202705) (lf 94567328481320) (lf 91270471270436) (lf 14027202705)) (node (lf 106114751766673) (lf 123151745089564) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 1116998268757737524) (lf 14430150867) (lf 14430150867)) (node (lf 136905775325369) (lf 16443031590) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10330573011789929414664) (lf 131948911951879) (lf 999903583229689918) (lf 10330573011789929414664)) (node (lf 483357) (lf 1080969471201902620) (lf 483357) (lf 483357)) (node (lf 14564384981) (lf 1026920779055136822) (lf 14564384981) (lf 14564384981)) (node (lf 3326247) (lf 6125039683181291503624) (lf 3326247) (lf 3326247))) (node (node (lf 3422855203) (lf 1080989262411497479) (lf 3422855203) (lf 3422855203)) (node (lf 13758931139) (lf 117653515960360) (lf 13758931139) (lf 13758931139)) (node (lf 1859683) (lf 9150593979034708475980) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 909828289194442764) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3506539) (lf 7969687075554907602964) (lf 1335429)) (node (lf 55528894341157) (lf 105557411463192) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 105560230330408) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099008066820260004) (lf 8855464092651374805076) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 95117487743109) (lf 9060728856) (lf 8781397859094644441110) (lf 95117487743109)) (node (lf 95119232770189) (lf 1035940071326973976) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 963864886713696300) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 1103503963892465676) (lf 974947) (lf 974947))) (node (node (lf 29139004497941) (lf 94561490010119) (lf 122056797306916) (lf 29139004497941)) (node (lf 3557187605) (lf 94566456066076) (lf 3557187605) (lf 3557187605)) (node (lf 9003002018649834406084) (lf 1026938369496236084) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3482023) (lf 16443228222) (lf 3482023) (lf 3482023))) (node (node (lf 2214846487) (lf 963872584167505978) (lf 118760544075846) (lf 2214846487)) (node (lf 106115691372719) (lf 1035945568885194780) (lf 106115691372719) (lf 106115691372719)) (node (lf 122060556288154) (lf 8855473085556978401338) (lf 122060556288154) (lf 122060556288154)) (node (lf 3424567) (lf 7969786148149640167432) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 7969741118750436147220) (lf 4630585349)) (node (lf 56628540137507) (lf 123151745089560) (lf 56628540137507) (lf 56628540137507)) (node (lf 14564335813) (lf 125352782102568) (lf 14564335813) (lf 14564335813)) (node (lf 1108016365720846534) (lf 9150611998930776129622) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433739) (lf 105562176487452) (lf 118757322850326) (lf 1433739)) (node (lf 4228243499) (lf 1080981565829988376) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395921) (lf 954863182198259764) (lf 53331750395921) (lf 53331750395921)) (node (lf 1728691) (lf 1103512760522489876) (lf 1728691) (lf 1728691))) (node (node (lf 30238650343447) (lf 94567329153068) (lf 114360350015526) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 918834384642424860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 125352782102580) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211535) (lf 7674476113383164837896) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 105562176995392) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 126450951569436) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321423) (lf 8412724209487914467392) (lf 15101321423) (lf 15101321423)) (node (lf 3293511) (lf 130851011411976) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 100064618266635) (lf 8191246162823429537812) (lf 1105927)) (node (lf 26940786663433) (lf 105557411659800) (lf 26940786663433) (lf 26940786663433)) (node (lf 927853687049044106) (lf 1035922479140732972) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676941) (lf 1080989263351119972) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288604689) (lf 9060565020) (lf 972878685319921696) (lf 3288604689)) (node (lf 62125695688745) (lf 131948912394264) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085556881) (lf 102261695397940) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130791) (lf 1103512761327796256) (lf 16712130791) (lf 16712130791))) (node (node (lf 7896026205551422750854) (lf 123151745187847) (lf 972878686393663536) (lf 7896026205551422750854)) (node (lf 34638576115755) (lf 1035930175722176540) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426882133) (lf 7896071254737473241142) (lf 66526426882133) (lf 66526426882133)) (node (lf 3440925) (lf 6051207670890045292552) (lf 3440925) (lf 3440925))) (node (node (lf 87046201075363972785569808) (lf 116556688949259) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 14161600707) (lf 1008900880973791272) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212113) (lf 7896161338824648720460) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424597) (lf 7969714092754625363980) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79174032212100) (lf 116553869885447) (lf 87970996813846) (lf 79174032212100)) (node (lf 837765199679471754) (lf 1026920777309929496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121509793800333) (lf 837764097147093036) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436235950) (lf 1103489669972656136) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3422740499) (lf 100064618266664) (lf 7305703376888051138596) (lf 3422740499)) (node (lf 864788446912544912) (lf 131948911853596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761491) (lf 1008918473160097844) (lf 1761491) (lf 1761491)) (node (lf 1121531563521802424) (lf 1103486374122078256) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10404224882845061103626) (lf 136347495333895) (lf 13154844740) (lf 10404224882845061103626)) (node (lf 434221) (lf 963882476215304220) (lf 434221) (lf 434221)) (node (lf 16711885015) (lf 1080963974583681078) (lf 16711885015) (lf 16711885015)) (node (lf 3162411) (lf 87970057289736) (lf 3162411) (lf 3162411))) (node (node (lf 3422904355) (lf 126453166194790) (lf 3422904355) (lf 3422904355)) (node (lf 125908377182403) (lf 7113965608) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 1117004865827848268) (lf 7181492323) (lf 7181492323)) (node (lf 3490145) (lf 118756651761676) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 6124994653782087483412) (lf 548869)) (node (lf 11476983971) (lf 8456585223) (lf 11476983971) (lf 11476983971)) (node (lf 14295801989) (lf 1116992771199516712) (lf 14295801989) (lf 14295801989)) (node (lf 15504007331) (lf 963886875604074580) (lf 15504007331) (lf 15504007331))) (node (node (lf 614411) (lf 117656804573208) (lf 7969732112650693017622) (lf 614411)) (node (lf 3020251173) (lf 918839882200645656) (lf 3020251173) (lf 3020251173)) (node (lf 8707854107422429315212) (lf 8855355984270085161004) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 1103464381473275916) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 117656804573224) (lf 12349374500) (lf 12013707411)) (node (lf 1466419) (lf 837764092583575580) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1117004865827602484) (lf 1744981) (lf 1744981)) (node (lf 16376496348) (lf 16443113520) (lf 16376496348) (lf 16376496348))) (node (node (lf 837756402512576650) (lf 8456142859) (lf 13557497930) (lf 837756402512576650)) (node (lf 69823350956091) (lf 1117004865827602460) (lf 69823350956091) (lf 69823350956091)) (node (lf 1117015867454570708) (lf 9150449853951027707962) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3522861) (lf 7969732104954111623176) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204363) (lf 3441009) (lf 8191075026037589147668) (lf 1204363)) (node (lf 125905692565637) (lf 125351036682264) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430101703) (lf 963886874261880872) (lf 14430101703) (lf 14430101703)) (node (lf 61029808365639) (lf 1035944470984310868) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7527046280383705464964) (lf 94567060045852) (lf 855785094336987158) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 1008922871206674456) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 1026915281496997932) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 1103472078591655956) (lf 679987) (lf 679987))) (node (node (lf 83417800140907063963435012) (lf 918828887084204043) (lf 7969786164642314584102) (lf 83417800140907063963435012)) (node (lf 11437512784544503578662) (lf 116553870114844) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761367) (lf 117656200593460) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 1103503968992739416) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 102263910383674) (lf 122059750096976) (lf 6375596059)) (node (lf 864796144299327646) (lf 1026943867054456860) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810637) (lf 1080966173606936634) (lf 1810637) (lf 1810637)) (node (lf 3350935) (lf 12349145096) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 7969786154746709934100) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 94561490010136) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 972891882010476680) (lf 1117024657037197352) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 9076870067985174806694) (lf 9150612004428334268512) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433759) (lf 117656804573212) (lf 7969714100451206758426) (lf 1433759)) (node (lf 11879702699) (lf 123152416636952) (lf 11879702699) (lf 11879702699)) (node (lf 12396716473473078771728) (lf 100062672109620) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023543) (lf 16442900502) (lf 2023543) (lf 2023543))) (node (node (lf 84023517438318590189256710) (lf 105562176487476) (lf 828759099868315690) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 1035927976698888220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 131948912394292) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227925) (lf 6051198663690790535176) (lf 3227925) (lf 3227925))) (node (node (lf 53328528793625) (lf 1117004867103031372) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115624206496) (lf 136347495776284) (lf 106115624206496) (lf 106115624206496)) (node (lf 14967038111) (lf 1026926275271098432) (lf 14967038111) (lf 14967038111)) (node (lf 3375437) (lf 6051207673089068548108) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1122439) (lf 9328361496) (lf 8191327227616722354196) (lf 1122439)) (node (lf 1333091880732491784) (lf 125351036878872) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 44535388872717) (lf 6863008545114027376684) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574827) (lf 1117024657037197418) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11879456909) (lf 136347495137287) (lf 114359947362336) (lf 11879456909)) (node (lf 62125695639569) (lf 3489988636) (lf 62125695639569) (lf 62125695639569)) (node (lf 8855446076609906966672) (lf 954868679756480564) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16577650871) (lf 1103489671851704356) (lf 16577650871) (lf 16577650871))) (node (node (lf 48930482233367) (lf 125351036878859) (lf 7969903263730184568880) (lf 48930482233367)) (node (lf 104466155454634) (lf 918839882200645660) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769429) (lf 9150503894947532996662) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195173) (lf 7010438362724686807048) (lf 3195173) (lf 3195173))) (node (node (lf 123158188531870) (lf 1117010363385823243) (lf 123158188531870) (lf 123158188531870)) (node (lf 1613893) (lf 1116987273641295912) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 954875279644983372) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408215) (lf 7969759128750899150860) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286739) (lf 3408231) (lf 7305586274501646270484) (lf 286739)) (node (lf 15235113123) (lf 136348502573176) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 1035930175722176552) (lf 125907840311429) (lf 125907840311429)) (node (lf 195719848542276) (lf 8412724220483030745172) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1663115) (lf 126452897726488) (lf 828753600967917590) (lf 1663115)) (node (lf 26941055082509) (lf 105560230330392) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 8265096202707324796972) (lf 5436465223) (lf 5436465223)) (node (lf 202317723467824) (lf 1103475376589717516) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14161207443) (lf 125353654517800) (lf 108862657576996) (lf 14161207443)) (node (lf 3691405347) (lf 963864884028997660) (lf 3691405347) (lf 3691405347)) (node (lf 48933972254741) (lf 1026937269984591924) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563509310) (lf 134704134553680) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 18143888187405) (lf 954863185889493046) (lf 14899675230) (lf 18143888187405)) (node (lf 69823216705567) (lf 1026937269984591900) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832722075) (lf 9150503897146556252218) (lf 14832722075) (lf 14832722075)) (node (lf 3309873) (lf 7969741112153366380552) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3359091) (lf 828752501322055700) (lf 1597587)) (node (lf 125355399856260) (lf 136347495137304) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486466157489704943750) (lf 1117009263874179112) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400242012121219110) (lf 1080980467258097748) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81605370723245044590002182) (lf 3489890315) (lf 12349259798) (lf 81605370723245044590002182)) (node (lf 1062944631225090188) (lf 1080980466318344216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972615) (lf 1116987273641803820) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 1103486372243030036) (lf 2007251) (lf 2007251))) (node (node (lf 14228299922) (lf 1026915279751708683) (lf 999900283486847014) (lf 14228299922)) (node (lf 101717107957911) (lf 126450682724380) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 1080987063388209204) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 5460866824533992112136) (lf 3326217) (lf 3326217))) (node (node (lf 10805829787) (lf 102263642112058) (lf 130856782774366) (lf 10805829787)) (node (lf 1581121) (lf 1117015860944044060) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 8855355995265201438784) (lf 1826911) (lf 1826911)) (node (lf 3227973) (lf 108860778528776) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 999900282278887444) (lf 13221568645)) (node (lf 819750800901554310) (lf 1008900880973791256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118761216049288) (lf 837764092583641132) (lf 118761216049288) (lf 118761216049288)) (node (lf 1630363545429098538) (lf 1080987063388291168) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1140957193) (lf 125351036682247) (lf 8191093047033168429088) (lf 1140957193)) (node (lf 11745452199) (lf 1035953265466703896) (lf 11745452199) (lf 11745452199)) (node (lf 15101206735) (lf 864793387331960884) (lf 15101206735) (lf 15101206735)) (node (lf 8121147447) (lf 1103478676466827296) (lf 8121147447) (lf 8121147447))) (node (node (lf 118208171532435) (lf 112155286732811) (lf 12349423658) (lf 118208171532435)) (node (lf 136352328261814) (lf 100064014286876) (lf 136352328261814) (lf 136352328261814)) (node (lf 8191327264458147414166) (lf 131949851967540) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3277079) (lf 7010429355525432049672) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293661) (lf 1008922871206674443) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 136347898544156) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 1035933474525855808) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490125) (lf 828744804203675660) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 9060122648) (lf 130851816718356) (lf 1122313)) (node (lf 102816082665643) (lf 136347495333912) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920055308) (lf 8855256905078282829868) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856897103) (lf 1103463281693196296) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14026940553) (lf 9060728860) (lf 7010510435711887654948) (lf 14026940553)) (node (lf 106114751783085) (lf 112155286634524) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933395) (lf 1035933474257109044) (lf 5704933395) (lf 5704933395)) (node (lf 25233924214) (lf 1103478676869480486) (lf 25233924214) (lf 25233924214))) (node (node (lf 48929945329673) (lf 9060565044) (lf 130853695766576) (lf 48929945329673)) (node (lf 532539) (lf 1026926274868150300) (lf 532539) (lf 532539)) (node (lf 12691792317210438565912) (lf 8855401025763917086774) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3227943) (lf 82472499068936) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 1117015861950873696) (lf 1335331) (lf 1335331)) (node (lf 55531042021381) (lf 105557411659816) (lf 55531042021381) (lf 55531042021381)) (node (lf 1013431976714698912) (lf 9150548943038434689100) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277145) (lf 7969786150348663422988) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1106053) (lf 3391851) (lf 82473304375316) (lf 1106053)) (node (lf 29140078370853) (lf 3489890328) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687883331) (lf 963875879145439272) (lf 56630687883331) (lf 56630687883331)) (node (lf 125909316706469) (lf 9150593983432754987092) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000833945388945089052676) (lf 131950455947288) (lf 7969741119849947774998) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 954875276826345496) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 8412679162496524402732) (lf 6375989323) (lf 6375989323)) (node (lf 1085498367919390896) (lf 1103489670241091596) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1220629) (lf 136348770959400) (lf 8191327236412815376420) (lf 1220629)) (node (lf 12282388627) (lf 94565113888796) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 1117009263874179124) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 1103496270666399806) (lf 3227907) (lf 3227907))) (node (node (lf 10477894764999764770828) (lf 100064618856502) (lf 130855037943876) (lf 10477894764999764770828)) (node (lf 106115691405495) (lf 1117009263874179100) (lf 106115691405495) (lf 106115691405495)) (node (lf 14161633435) (lf 9150548933142830039098) (lf 14161633435) (lf 14161633435)) (node (lf 3506485) (lf 7969759126551875895304) (lf 3506485) (lf 3506485)))) (node (node (node (lf 872488965) (lf 3252619) (lf 7969732111551181389844) (lf 872488965)) (node (lf 56627600613411) (lf 105557411561496) (lf 56627600613411) (lf 56627600613411)) (node (lf 14564335815) (lf 1117015860944044072) (lf 14564335815) (lf 14564335815)) (node (lf 127008828350631) (lf 1008923972731666518) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433745) (lf 102263641554972) (lf 7969903249436533407766) (lf 1433745)) (node (lf 4228259887) (lf 1026938369496236056) (lf 4228259887) (lf 4228259887)) (node (lf 62127843434573) (lf 1116987274044571692) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 1103500665894404116) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1080958476085461003) (lf 108862791794726) (lf 1237015)) (node (lf 135802102669479) (lf 8456142876) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 125351439925300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260685) (lf 6124949611188743929864) (lf 3260685) (lf 3260685))) (node (node (lf 10671579287) (lf 1008911876090232843) (lf 10671579287) (lf 10671579287)) (node (lf 4362477601) (lf 1080989262411497500) (lf 4362477601) (lf 4362477601)) (node (lf 12913153249393488019486) (lf 8855392024062220468288) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211591) (lf 8191327221019652587528) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 8781505944386189901844) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 94566456066072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893214411) (lf 963864884029063212) (lf 13893214411) (lf 13893214411)) (node (lf 16175177957) (lf 1080989262411546724) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731785) (lf 126452897726492) (lf 96767761055776) (lf 2214731785)) (node (lf 16040452263) (lf 126450951569432) (lf 16040452263) (lf 16040452263)) (node (lf 16174948557) (lf 1008908577555300404) (lf 16174948557) (lf 16174948557)) (node (lf 7986798679) (lf 1103500666699710496) (lf 7986798679) (lf 7986798679))) (node (node (lf 963857191810515078) (lf 117656804573236) (lf 130853293113386) (lf 963857191810515078)) (node (lf 1531963) (lf 963872580610506780) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 8855274924974350483510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522841) (lf 81372987424776) (lf 3522841) (lf 3522841))) (node (node (lf 87046200935750735069642768) (lf 1117009264881107028) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161584323) (lf 864785690750451752) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315872) (lf 9150666030031676768320) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342673) (lf 7969687071156861091852) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9739988966106397196292) (lf 102263641554968) (lf 828750302432985110) (lf 9739988966106397196292)) (node (lf 783720904639398026) (lf 954863182198259736) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 8486340038001930223660) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324303) (lf 1103478674856214536) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1204243) (lf 3489988615) (lf 7969759141945038684196) (lf 1204243)) (node (lf 132504104607917) (lf 125351036780572) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745107) (lf 105561572507700) (lf 1745107) (lf 1745107)) (node (lf 136905708437720) (lf 1103478677137915946) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10330573015638421438472) (lf 131950455947316) (lf 12752191550) (lf 10330573015638421438472)) (node (lf 532533) (lf 1116998268757737500) (lf 532533) (lf 532533)) (node (lf 136903762043093) (lf 8855473083357955145782) (lf 136903762043093) (lf 136903762043093)) (node (lf 3408169) (lf 828750301493461000) (lf 3408169) (lf 3408169))) (node (node (lf 2886000675) (lf 1080989262411497483) (lf 2886000675) (lf 2886000675)) (node (lf 14295802051) (lf 123151745187880) (lf 14295802051) (lf 14295802051)) (node (lf 6913040483) (lf 1026932873683042380) (lf 6913040483) (lf 6913040483)) (node (lf 3375457) (lf 936849886958714892) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3539307) (lf 6051252713483388846100) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 112155286536216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736550504384708614) (lf 1116998268757737512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1099004218327990436) (lf 9150611997831264501844) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112711552868493) (lf 8455913483) (lf 6494019608349008805910) (lf 112711552868493)) (node (lf 130303739125925) (lf 112157300195352) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 8412724198492798189612) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 16442818572) (lf 974931) (lf 974931))) (node (node (lf 46731190542357) (lf 94567060111404) (lf 130852890460196) (lf 46731190542357)) (node (lf 3557072917) (lf 100059182432284) (lf 3557072917) (lf 3557072917)) (node (lf 9003002018649834406036) (lf 1035945568885194804) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3514795) (lf 16443277380) (lf 3514795) (lf 3514795))) (node (node (lf 4228128799) (lf 1026922976333217799) (lf 122059079008326) (lf 4228128799)) (node (lf 106115691372703) (lf 117654858416156) (lf 106115691372703) (lf 106115691372703)) (node (lf 120960373571738) (lf 1080966172667363386) (lf 120960373571738) (lf 120960373571738)) (node (lf 3522871) (lf 96766150443016) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 91269397528596) (lf 1409392645)) (node (lf 56628540203047) (lf 125351036780568) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027366537) (lf 126450951569448) (lf 14027366537) (lf 14027366537)) (node (lf 1108016365720846502) (lf 1035945570495938646) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695883) (lf 105557411463179) (lf 122055857782806) (lf 1695883)) (node (lf 7449468971) (lf 1117010363385823256) (lf 7449468971) (lf 7449468971)) (node (lf 62127843418129) (lf 963870381587218484) (lf 62127843418129) (lf 62127843418129)) (node (lf 1108019663920054450) (lf 1103469879702585366) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47830836387863) (lf 100059182432263) (lf 8191327237512327004198) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 954863182198259740) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 126450951569460) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244303) (lf 76974940848136) (lf 3244303) (lf 3244303))) (node (node (lf 14966579351) (lf 105561572507659) (lf 14966579351) (lf 14966579351)) (node (lf 106115288670369) (lf 1080990361923141660) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321375) (lf 1008911876761583680) (lf 15101321375) (lf 15101321375)) (node (lf 3342663) (lf 6051198665889813790732) (lf 3342663) (lf 3342663)))) (node (node (node (lf 73735) (lf 136348502523915) (lf 108861583835156) (lf 73735)) (node (lf 26940786647049) (lf 112155286732824) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 94565113954348) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 1117018060370149476) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436088337) (lf 7113768971) (lf 12349341728) (lf 5436088337)) (node (lf 35737416605737) (lf 8456585240) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178579089) (lf 1080966172666970164) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130775) (lf 1103475378200330276) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143619768341) (lf 123154362794036) (lf 12349472816) (lf 18143619768341)) (node (lf 105015911276715) (lf 102261695397916) (lf 105015911276715) (lf 105015911276715)) (node (lf 48934106603545) (lf 8265006136212335362102) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178785) (lf 6124994647185017716744) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454623) (lf 1008923973335646294) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 1026915279751708712) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212065) (lf 8265096220299510841420) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473749) (lf 828752500785184780) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1138699) (lf 116557292929048) (lf 6125057705276382412822) (lf 1138699)) (node (lf 1417261) (lf 1035927976698888216) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 8412580083304722071596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080995317645164718) (lf 1103490769484300296) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5570224147) (lf 112155286634503) (lf 7969786163542802956324) (lf 5570224147)) (node (lf 1080969475564880044) (lf 136347495235612) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430134467) (lf 1026932871938015284) (lf 14430134467) (lf 14430134467)) (node (lf 136905573990584) (lf 1103489672657010736) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 102815008776339) (lf 136348502523956) (lf 972886383511928902) (lf 102815008776339)) (node (lf 434205) (lf 1026932871938015260) (lf 434205) (lf 434205)) (node (lf 15101272277) (lf 1116992771602710582) (lf 15101272277) (lf 15101272277)) (node (lf 3195179) (lf 6272631650169745866760) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 1117019160485757030) (lf 11208532131) (lf 11208532131)) (node (lf 14295867589) (lf 131948911951912) (lf 14295867589) (lf 14295867589)) (node (lf 15504023779) (lf 9150666036628746534988) (lf 15504023779) (lf 15504023779)) (node (lf 3514795) (lf 130851279847436) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p35158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39404480a5014647040f2530b80d206c40aa53098cc20aaa983c50f14ed1e2e15b80dd076a0ba23bfc78b0efd4c16330847e885f01b421753038b9213f42cf47a58fea1e92980c08101a60a3c0208094a5ff03e40af8144a5fb00bc20952fb8436471a97cc1b101994bde0188412a5eb07fc117422d83fe08b2979c42b0aa51dce2588772a5e30b4c3424741895e191a057c741015d4bbe02491d6a4bb0124033925ca5db01348eb52eb809a47ba974c0f509460332973c0f525cb1294066407d81da008c00e807ca4db49b404c52e389c217ca970c4e10d354b7e20a863ca5bb1ed439252db8c5a20c44075249857649223e1c8490f8549be04682c70199312617c80cc988702bc937814698833104621867518914b6603582c901991dce16b8772a5af136c34d400f864a003a96ac4d901994b4e05c8302a5a300dc04c52cf8e521e023e8c48d00be0f4420e473b815e1cec42387d109894b36073869aa597137c06652c985a6190c34252c7886e154203bc05f000e01da3a2c745015d4b1602f8165028d131e2e884c6a5871cec05752c1815e1cec423872500f120c642588310d514afe02b812a80eb017c12d803b00e949d6394878ca4b3017c03b47738c721a123a8c3b505d9003e02f87510fea1dcc120800f000a49623a8c05f0e5a1d4493a47a390421e8a39ec015015e1cf438a47858fea1e12930c08d24c14af61dc8354a5770b3434247af906e1eba95cc20105591efe3d387bea4db49b405752b780a60a7495ac2010451473e1df8354898f02bc26391cf0e754ace1668692a5630ee41a3526783fe499a957c6eb06a14aae02f80cf25554ab63758354a557025403b92a98e521cd2921c06b248509ae042826aa54f4a4c130877910814a966a383711b3d4a8e66e836f19e148f6033804b247947b6033804b23d91f5e17b82288e731f5c3d38738a4f70dc45af42a18112039c150927aa5434a745358d13253f047c598529da53a04740908b92a53b2ab40918a2aa5370b24127477990561de294cc0b5018249c294bc42b0aad1c7e38f87e0a4870b249215295a3ea175a949c6c90ddd4a462eb91f50de120f641f883c8e871d0c05747eb8fd61ffc42b47db90961f6a947c6d30b621c3a946c1b9075949a60729268909b213c426922ea517129c066476d81c61db2583c371160d491605a80bb248931ee1ba8c7aa5131a6c340423380d206f4119477d908e1df2943c37118c91dbe41b876ea50b1d8c394c8370e514a0e0b281d4a5030184057926f02991cce4248732a4ff46dc400527d8c22494e3549253100149ee02980a2a4f3018c93c526d8e76211c398476d81120124051471b8cce2f0a389c76d0ee61c4c38d87250f7a49b239fc73f015d49b693680788f7320dc3dc527983ee090a93bc463154149d603a8003028949ce04a82e90e661e2e424878aa4e3012c03e474d906e1d32937c74d106e1cfa3c7c71b0f1d49b6003841ca4d719d462e5269811249123a4c8470e91499e16a806b0662093a3acc8210eb11d7e3da875ea4ab49543b6526585aa0d0a931c8470ed94986100827c8f6b211c3da473d90921cf2923c0dd03aa02bc923875ea4bf02d417e525d81c601f292dc10302a91d3e3a788210ee149660a2807524af1d2492ac8470e49494e427882ea4a31c6c3b9524f8c9a493642888179096205a925c0df03a908ce1998154845708ac00e8232a49307dc120478985d202bc3c49247908e1cea922c0510145490e0ff824e905301ac16a81ff04a11c7638e8828a4831b24391870ca47f007c0188228a47b03ac03e523b896a11fa8ddc6c923750e9e26a8692874b0e9c06383a48f3f1b141ff85ad0a391c86390879ea473082410586bea46f08ec84b46f78d82160c37b52358a2648ce3f086f10e3f1c7c42147238e462132918c1cb0bad48be364870ea45b20ec3c9c84b0f251c8e39188390de148ae06585c8a4531b8436083490df5489e36486f0a44b478401952238bae13ac3fd87dd0a25488636a870e8f37213c3cd521f8baa48763ed884b0ff1486e1bb8c5aa43312d4349521786fe2c4a90ac5a70e0d0ca60a08328a4272c4c1bf8c5aa4231b7c360857d0ded20ce41986a88fbb20fc3ee47558e3e1d52907c0f105f9483636086f6a41714d4904c7d90fcb213c3f2520786d20dac18c8276a40b480435f520385f60bcc0665201805a00bc30451ff841e0b4c13b51fd8db6158c0a0853684eb0b4413a51fb859e09da8fcc70b0d1621344278822a3ef17548fac83d107e1fea8f9c6c30c361c1428e51f189d614428f7c06723db03b403e51eb820e04aa8f4c12b005a08ba8f3c0b9019207928f2c8210e9d478e05f80c50065478610182050d7d477e03686f70dba1b7c21751dd8d261a6c16691db8966033282ed067202a14bc82e46fd8dba1bf28ecc1b103c9475e07591d580ce01f20f6c5ab0911079e0f680b503cd1bfe2c286fea3a7198438351d18d821bfa8e7c8470fa1155616686828a9f155435a854e8bd317a438345dd8bba1c1a8e6c4310a9d472e367856d0de147261038274a38f1bbc30891c59076200e4258802a3871abc8e0c661237f16ac38351bd899e138c06651bb8dde1c348dcc839236f213c42651b58d9a159437851b38d721ad4321863d05ae093a8d8c6cf0de113e627c84fb0065095e10382cf04ad) (ReplayFast.packedGroup 6 0x20629aed35d083550b6036854ea857123c9b38420a85300dc2318096a84f015c09854258eb21cdc04b542385960bf2a10d2a90129507e04682d10199507616a824ea8371c543934c4380c2310aa0cc05b0065505e0f9828904d5505630294138dca1afaa08c2f50cc2503e04f82ac8eff0acc174877f04d509b615981f3050209b2a06c1b70216057213ac36304e9502e327940987060c16134836685ff0c1405b82fea80f0e5ca02c31306cd500e2598554a8034fdc2d887d927ff46dc38553fd99c60df463e53fb8ab6488a9fcc5f70c214fde275855b0a254fd62958512a7e718bc9f8c7b310014fa627593e8a4fb17dc93e53ef8ab64fb62d8928f0bae4fae3fe8856a7d3156c947851327cf1f7442953e58b5214729f1c6e10df14f8627e859a826b04140c3412f826a006c09753df8cce1c329eec6b90c354f6e27b879ea7b313dc28e53d78b024f229eac0e909cd4f4e30793d18ffe20629e7c6570d354f3607480a6a7974834359861ca793169427b851ea78f1f6c401860f0d4614429e2c4eb0fb614429e1c4f70a454f062d193bf8d861c1a9dec6e70aad4eee3738340a77310149dbc4f50a414ed62d885610bad4ece2028524a76316bc38553af8fba14429d6c4f50a3d4eae2058620a753157491a53a78cce19429d2c6b10e0d4e8e2b39226a7431fcc3e3539f8ff217528f9c40523e54e7627b85a50a394e6e1f987d38f221f4a9ccc83b0de14e5e2d393958d864c3a9c9c7f90ff61f6c41e85130d3e1bc29c8c6030c0200ca9c7c4f70b3131261788c48a71b1aac383538b81e2078a9c4c57f0bd525ae17b83c691b323641bf896aa70f0bdc34b5385840209da9c1c08701024df29c0c087010a4dda9bfc83d10314df625d846aa6f7070c1e35379907a1bc29bbc5f90ca54a36168836325194dd604480e501994dce00d8228a6e3169c2cf536f80aa02929b6c057045d07a607981e8a6d71ccc3db4fed81b6033c06c8feca6d310749b3d2dd00f14b960da80f325c94d963a48730a6c7063c04a53618d8608ba9afc2b7076a1d0c3d28394a6bb4b7492c535b809202929acc2cd0d224d5e253867ea6ab171427e8598a6a706dc0858186a6a302e405b8680a69f06dc0aa534d83520c940a2534b89fa168c2dd8598a69304140d78186a68f0354021846701314d163928078a687179c3835341807601e299fc6090d7d4cf62d6933b8d8a1c1a99cc3df07ba1afa99bc5ab08fd4cd616580f1077a0bf203ac1f100ea49541205333895e10ba998c069037a0332997d2a9012d4cb60df8154a6570b3417e52f980d24be20f4c5e503d14ca632c8706a64f0c4c1b6532587360332973c2cb03824b9a8edc1c123b54c8e2ba84f50f3d4c861e6841aa62706f40349312a63f12cc97f51db85b2476a98ec37d01291d3e3a78248a63711ec05253198c321c1a986c6c10e0d4bfe16c8682a5d30f4c21752d180f2492692a9248a59f1ca403c434f8d820d3a962c04d23a94b0e1e6841ca557128c217527389ae1a6a938c02d046149b60748479014d47a607981e487b34b3c03c43d787b20f5c35f51df80964752427c7fd0ba9211e0698041051e211a425c34502ad2126028930c868b1b9c19f433d867a1adc1a247838f061e8c1ca4847810249ca41fc08124d91c4e03287128ea30adc3a8483781024aaa41ac6c123bd20ce02b91e8905f067497f482b80da4ba2410c19d2589206e04092d08dff1b0437f407980be01e203dc05f00f5090603182408133020404c409b8102026a136c08504d905ee041817a82fb020c0be441f80ca107a20ec06508390256040809488ab021c22a441b80ca106a210c0650841091603182448493018c124424380c6090a123c063048d0536030814c828f01840a3414980c205220a5c06102950516030814488a7021c22940978102025a40ac4bb08d1204e0349270902320fc4194805907e20423f4c83f0fd11e7641f879c8ea720fc3a947ff907e20123e4c84b0f911d6e425875a8e2f20dc38b47ed906e1fb23b4c8370ed11d1e41b87468f83211c9614711908e1c423d4c8470f811e663d487988f0f1ea43c3477b8f521dea3abc7a90ead1ff63ff87fc8fc31ffc3f047cf8ffe1f3a406c82b1035201e41588128f9b20ac3e647f59056201a38cc84f0e311fce42788148f67213c40647a78f4e1eca3b5c7f50ed50c4641083108fdf20843f947ad90421fba3b2c8210ec91c5642487148f2321243d6476790921d9a354c8350d511c6641786a886231e4418840158e32005238bc71700291c5638a80148e231c4400a524980c6492294dc06b25354c5e36e86f6a3ff02348ff51fb811a47ea13ac08d04e91bf636086fca3d7015c8f540ab811202aa053c089014d1876361861c849f01ac127445d811e1172129c06b04a50946035825084ab01ac12a427d811a09f213bc08d04ed09e60468278a39302348e4427b811a09ea28fc6c50a3d0556034815482b701a40ad415d80d20572052c0890149028e04480a281530224054415980d205620abc06902ad186e361861a8c471b0c311461f8d86187a310c6c30c41149636285248a431b14290451d8d8a1472291c6c50a451be636086f88df71b0437d41878116061a98ac6dd2419095e0358256a6270b6494553118ec607520ebc17103ad496e0d8806924b54c3e32e8706a61b)) (q (ReplayFast.packedGroup 6 0x3dba483c021002e04c4034825d10ba429480b83bf02d641f247ec90911fa241ca86890490bb008400b813100da019ca78885d20be05847d754f180d6019c81f81611f252176a7c8021002e04c4033802310ba53c411795271eae3e240af82591efa0efc7cf552782c2096c81c485d891e53e401080170262019c02e95152a4e050409f813b10ba26344c98121047208dc20b8f5701b601c6038873caa631be4910918eaa5f1b841a486f8aa5b08bca95c65f0e0d54a64d984b500da019c226551782421462892c3092a2d41fe297907ea1e343c412f912493170ddc4c55527928208ec4b4527584b2096c7ce42eba4ea0baaa92c0c5018201b4034919f0b91548e8438f8702ca4332a90c25d02de40b2a8fcf6302c63d2aa8ed09702ca434aa8cc06b00d2019ca8c8f5f2a3705bc803551980d6019c0b481631e91545e2fb93f90db2494aa62c16920fd51a6036806909ea154a4e8c9d104762632910c0c501821b7c2e449b39366488406280c10b9201a403686df233f13f42a949b3a44246ac4d98069217d3db643494c510e926ce4d9852f00da467a4f0c06d00d2019c7db8f6d0a5e3eb24d9d22128d2545c034806d0a9e26cc1a48907132208ec98a89e0936701a4910806d0a9e26cc1bb8956aa2f01a4036854f00d6019c89f8f91213205a44435469a44251a4034806d0a9e01ac8c59181215a44bc29786fb0dba1b84a8ac9e1132208ec4835469818a0304a3485c8aa2341dca888f4d00d2019ca89c15f1ec95446034907700ce3dda83bd07702ca05ac8055077a046058483b550f8042005c0984f5580d2019c7b68f551ef5488691080c5018201a42be85830b92543c0338fbaaa13030406285c90042005c098806900ce54247b68f5582be3d52a84c0692a1205ac80a550faa1242faa86d20911f1542e0908956aa1305840108017026241b2a83d1432a03467c31591aea7ff4ffc3fb54fd80da4602910c55911162274a7e93e310ea5404a8383832441541e06080b303ca0f12a80c875111622742ac887907124886a819220a9fb227444586f50ab253f443c834910ea1b54a8095058e16540e4278856aa0301b403586630c8a223c33a8890a9ff09647cf50e1864a4382a62c23b111d21de437837110ed24b6a6194c4921b243448f8217043624b2a7ec37710dd53ee18983468faf005c01187d70695436e036806900ce42a47d0816521b553e64348907028223f2a7bc25d04b643eaa7ac65f0c4553ce12d8fb4a9e301b403594ef8bfe190a8acc06d00ce3e8412e9158a9db005ca75c023045d482627594e9241247f290ac661242953a609093f6a9cf475400e824e80ef1cac3dd807708351c4e3898242a9cb09f4a71c31306d153861618242a59f130c96787d4a9bf007c012802b006213e429047c5891a118422983f10f5f1ebc3e250d7a1ae097486a54dd817202dc34254dba472093a0a6c1a301f60532a6cc4ff07c61afaa6bc01d0255535615d8248a9a7169c22b9354a9a30ddc66f54cf8af217aca1691bca99b078426e85eea99712b41f1845ca993055c1a354c7a98e53245138121171d532608e81231551531e5338b2d023e343aa62c86310fe048c43754c3a98622b409088c0a987047c08e8950921b530c486821712c9530e10e821911f1530681990370a5e4012a5fc83b1006183aa5ec6cb0dd952ee27a94b98dce1afa955c44b2556113aa5bc5830f3d52d63528320a96717e4307522da9661fd4308869d0d4a1bbc9168320a9671e5442083210d421bbaa58c1b3283d52be10d83210f2a1e5c3fa87e10c221a8c289450d8d46143430954ad8bfe186aa55c7cf101152a6373854ca94f199c2fc93d3a7a61932a52c6672872528e2fc88010fe61932a50c6650bfa1932a4fc3f9081200ca97ec01b25f9527602a80aaa9371ffc4134945847644c2492c037107d248e4918945124952668a78ff9050a457aa4bc7d90fca14daa4ac11f28f5524e10c8614a9231b7437c548f828242b2491c3731245523626a85f2a91746dc38654898d52521e3f08510a90b198c386492386e2248aa41c08900320234014822f055d5206044808d055a0aa432f941aa8ff15fc28e546f8112023417b946ea8eb1c14156494586fa2512979c6e325e551b62d4857327593efe80f818b1f7d25561c591ba918b0864458c5f90c21220e047808b0b4a51d2433c867116221cc09188829163047c08e895490cf219c458812111895196a32946d117551961ba9464a8fb51f40b48325207951f67a7816920a90ca636d8328a8f713ac2af8512a8f31b6c0a0855f023e14dc9048512a8ef1e643f1547589ee167aa39c019005208a2a38d361055d51be32d82aca8370064014822e908b0f44a0d47218e422112a36c371116151ae01380bb02a951a636f86faa8cf02f40588300a8cb0dfc4a24fdd831a3f72a31c2cf040e0942a30c2c928b1517e02a80a6a8bb083410786bea8b702141598742a8b307fc12854578b9202d4273545581ea139aa29c06303e21c42a28c0f1077e0bf2a27c2c1035a1cfaa26c1b906c6061aa25c6d10e1951260d980cca88f03c4a22c1b50199510e1638276a8833fe401f9050909b213441c543f8bf2471aa1ed1c50ddd50ee2118032a85b01a4a1654398bf2184aa1bd41f019a022c1b65435a6fe193aa19c68d28631c74420542f8fba) (q (ReplayFast.packedGroup 6 0x7c495c27701961172494c5fd0ca51c4e315871290d7166c35e836c88d71c149c4429588d621ac14a48f389660b4c066486b86fa24cc4798705010e02044da89370cae24bc9c08819103a20f43e7846d07ce0fac49484f70a3a21ac2ba8583125646d449c49b591e61c1404380810cbe196c4fb93811032207441e87cf08da0f9c1f589d509ee147444c85750b06278c8da8a0a9267280c32d8932924f12ec2ea490b86c60f1a235c29508d622a61bf88de88d723cc382808701020df41bf88a90cbe279c40c881d107a1f3c9c1846d08d60f9c25a890b11a60fac4da89f3139e4f642ac8927244e27c24dac70511e217ac2ac8585244e23aa485c8f306fa0dfc1bb88a90cbe279c40e87cf2706203442a85af121626fc333870b136e1b4c2dd89b493cf021c0429381274e27ea485c8f306fa0dfc454865f010e020440c881d101a1ffc3e78855270611b4485866711e1242e4f389ed0bf21f1c48549e78b5e23c438592950daa1b4c4f38927245222d24f3c5bb13cd27162bf85f2938320f4377494f83fe093a493c58513da0fac2c189ce91e723cc32f865d124d23ce47989c10cc20df4497492786fa249a479c37d11e619844e293810bf220643ff87c7120123ce49993810bf220643ff87c711e52486189833e903f0484a3d47c78436184214ad58512f20a543e3894f0cc256323e3c81f2b1e259c043808108d61f1c3f9958a903f563c4b3958512f2021c0408921129e12ec4b0881f0f9a11b41f383eb0f0e254a490c2950cc224844b893810bf2206414687ff0c21207e42a8841052a56144bc8689096a1c1440f558fab0a25e414a865f2b1b248417088fa903f56342f585590b0a15e440f558d8b5e16ec4c389590da61c2aac5d38112e156262ba851cab0b1c144b8865712ce4e0440e87cf010e020432c894f08da0fac4a983e7103220f427b851d0ab2160c2ba881f930254c44ac47878afe562214ac081010a56144bc865b0cae24844b889672702207c3c38295043223eaac3c6b5241956164b889870cce5614ac38920ab1313dc9f25587870222baac2c65f0cb6259c4bc89712702560e40b88250d1956061648254aaff08643bbc26327f2200c3bb557d805a006c117557b865a094aabcc1ff04a555de9bf86f0aaeb1aec32155738d1e50c437945d98386176292bd25724b1107e1e6841eaae303a4054556f85021e2aab6c4ad10f30b4c33f471390f21c4aa6ac1f729a955ae8c391910c96453a863c3eb28713f761bf838118c53f5e7eb8fdd218d55a62d4851eaacf1b5c36686d31cc955965698aa107d62abaab1c6e50bfe18f2ab0c0ed0605557e0f882c104814d6e071935aaabb2c2c58983eb1619556e27b859aaab306ec09a55478c0e00ca391c6c90e450eb61b683aca3f7081c8fd50f1a1e20974aa3467d8cfa5564581821b1625556610b8219165919f65728af7043a2b9a33dc67b019619f23cec66d0e1a214c3ce8805064e1a9431753f38bee4fe433693f2aaaf0b2412854bf80aa028a3e9c4670086035424783cd0fa64c843db87b90f221f541f8856909851f4e233804301aa157c2b183f10fa6130a70bc55f0ac6159470b49df879a123c2338043268e20fc39a813f0f72106a4e6c6cb0bee52fc377488b911627342b089ca9117159c2ae89de8a9f222c03680690ab6159c443889b0a9e16bc3eb54e18c565382aaac5ad0a45554e35786ab0aad1c8e391870aa8b708a4310478584d61e14a2d4fd7831e06247eb55518fae226aaa7c1c30bb555361928990835706ac2998146801f06a4007554b86f60ba2aa4c5a70909551e12d90fcaa8b063c0688096a65316ac99455438c361ae429155418b5a13d4291553f80da01ac3718642aa7b50c4345553b851e0262a9cc8410de554de0f88240aa6b19b431655338d6e155aa98c6cd0de154a6a189292aa4f0dfc4635279857649e203ac25b00e926b6426929292bf196c38348cb86e226b20fdc8cb06fe257a0fcc1fb03f21c62005c7bb0f72479439f800b028d54462ff861caa1b1ae43598552a9ff53fc7c9400f8582003aa84c97f0c8b0dfc47446418c8a1acc320536988fa1c1a94ac6c90e153dc694a86f290d3031401288689e870f442294f318b4a1c1a797cf311e8a3cbc799c18b1e853cc67988f33031a3dc2798c18f03123cc27bdc15f0bad26ce42181c310eb1ff42eb48698cb2117242ec58302611f5ea94857d2a52160c43a885d10d205840b280c10fae02cc0f58021002e04c48144879802600149b4487590d203043eb80b310ba07aca9480c500d221d42e4907a90eb01a4010801702d6160c098901690d303043eb80b303d603140338f7b10ba54a42c1950890bb54a43eb8559136612d40368067111621e42be85830892221c43f83e709d614443ed87f90bae073c43147d7aa5215644d984b500da019c012801710ba54c41a4888b10d221bc43a83090afa160c224888710fe0f9c27586db0a221f643f187992a1a21ec20984bb112e195c34d87d70c3a17d438c550d90de1004446821b125a0c82a78c6570c3527461f987910e4d24262fb860e920f0bdc1e4490580d2019ca8848fd93a2241209cc13d02721cf242ed529136601ac034952f0afa160ca9886f511fa217484d48fdaa5e54a42be8583136654c447e86f5120e24227bdc5c91ef52426034806710ba) (ReplayFast.packedGroup 6 0x1f844219226ab471354ad0c5850bd54ea609193a8ab3f46dca9d55978b4e56162cd94cd8d5e1c1aa52c66724814ea636693a8a7df2ccc1bd8cf29e4f203478bc8550e193ae66968b311a26352c75c8d209d7b33ac5918ce91d734fa40c893ee94372cdc1bd8cf692ef103c474c2270c41026e41f809a91bb20f4949483f9e4e237450d883f0b4e115ca52808f12ee565cac787070d861b041b8837f16b62d7c5b28b630bf2238c364831f238d238e75c8eaf0e123af246ec45708b2023c46e884f04e206142d38f1691bb0d8c2d387070d560d94793859708ae09a40478451299a5644034806b00da0d1c2ab92c70d861b04ac6837f11ba234447788e311d2231c45985f9274e1b2427583091023204440c553b8cda512aa52c97709b617bc0d78187005a008413e926f28f30b4c34b537f835e0332793c08f08ae3c9c4bb95971d1a4d4c2d3826908a21c1c36086b10d865514a73953b0bf2561432989c193822062963c2f713e13c9e2cb85a708ae1164134808f08a2061413887071e4e3c5eac8803309ba027c2f7848901e23c5a793c6c30d561b04034806d12ca25bc4bf8951130a155c2fc86c912ae194c2ae957685f3137c17c8f1b89123c5e02d82b09dbb060476cc37f06ee2db20c0cb2b06f633aa04dc09b0302567276bcd0d06fe2e320c0c09b08ae023c0c081fb09b256420c0c271030a026c0c085a708b2023c24481fb080600ca76ac12102462892769c37f17253b369e886109d8b1b248e34eb3a7321f6c40b85110d46194a5a8cb511db93ac69bf93a69d4b33b41bd8b2c9cff39fc74cc37f06ee2da273fcb2706f6339a45ecb3106f633c2427c8bd28f1026e4279599109e25dc50d809b030239fa743c1d3142d3a1616986949cff023c22b89772b2e165c2d38e7f271a4c349df93531d0a09a42288b511d0d3a3610382cf04f93a1ea9a8f269d0b4b1c2ab4e7f943625dc9a987070d821ac435586c31cfe0b1c13e8023040e49bc1a381af1d030d441e24e7199be0dd45994a1b803a006c13e80c7030d25de05b80b504fa00b40c3409b8b4e4efc04d483f820a04ca04dc4570302169c244884f08be026a41bc56115491cd61b88a1a8137023c1f38707107e2d54acb935304fe39fc163827d004600b410380cd026606bc7368e85007e0484091811b106e026c39a874d12ee39c476b4e7f856208041174e718866110473f8e81035639c24bbcef31e2e4d34762483f811e1c1c228827f107e0b1c158869b12ee084c6878d131a32529468a483f8d561ac4acb935304fa008c0168207019a04cc1a38199035e3a14736803f107e063c59b8b21163e0e2c78b85d11e3520fe76a8ed91da63afc76680d509220184160883e92ef023cacb826908a20ac4100827d018e25da427c1810b2e169c22b845904d2023c13f818506ca0d8c1388707109e564401984d908061222742ceb91d6a17447524e6d9d363a742e88e88924b3b6c79585d11e49213e36186ab0d82114422f801700d201ac0368133068e155c49284b508e2213c7368e7586fe2302736c06d00d6019c02e8e6d1d0a530c0918e749d0b3ae47578eb11d523acc73781ad00860b0424d80cf107d39b603580691d2a3a147438e8d02460c94459484f92a225944c2953512de255c2fc86530b62213c40e492580da01ac034806700ba117c24483e72b3e39b449294c306fe39d6035806900ce20dc4598e7b1cea0c9473849259d723ad47578ea91cde124406a81ad05822492736ce951cda3a1474c8e9b1d3a3a1c74681ad02c2036c24d80f90a660b04621559f8d861b044a889652a6a25bc4ab85f90ca613ac9d7d3af103106062d3845708b2023c23b84750142027c0c081fb2b225676acd8b5986fe0dc45ac559b99ae0dd4595559184de060c066418183025644accd59516ab0dc41bf8b549daf3b5c2e685d31db1565e168944d037200840665595964e0dd46695591811e061413880332b1b23041bf895083034efc0c04947a04a418c2e8906683030a644a3958d004206140c0941f25122d4293dc37f24f522f61bf837711795636ac6959116a30ddc1bf837116a1564e1bb837f16e55646047826f03060334033806d0891563e1698680ab1b5134a3f83c6928f0a641348451128e00840c28181283e25daac5c6c90d9e3332ac2c6c90d9e1b1c1a38ccc92ef1c1c3608977251307941e3494785324a244a354e799b20dd45964edd9dba539aa9ac5670ab634924a3c7070d2e51fc360944d04d2023c22883c7128e00cc138897792ee3c9ea9a8edd86f60dbc5904ed79dae174479349778ace54ea4a3c8ad12de251c4bb8985039e199c76e528985320b4c944557b869a3c42aa2ccdd06ea2cc2a9dcb3506ea3382a9accf519e233b467b92270bf24dfc32954e796460dd466754bb8ace15a4537547f835e0792a3cc8ad06f6251a967c0db259d51c63809470a8af1b44a9a407781b601da3e2c3cf0f89513e031944e83af035c0eb54018da65002a15c4a528ad4d8e06d942aa69f0104a9d531b8592539a0bec1a702f9472636294ba941713aca3c4a03807e4d8a4f8c65924e51d4606e8750906f00dc41b49ed8b5251fa104c2092af5279e01f9544939f06c40ab49b782164d3a0f4c1b503d126d6072931a905f0184417481b819e206a49cc2cf239124de22e84f712670f54291492f803a)))) (q (q (ReplayFast.packedGroup 6 0x2e6c38686df0aae0e0ca638a27026e0f1c2b481c302e54b2673692c89d73250c4a682f704d2026c736845106fe2ee45dd86c91d722ecc98585590aba503c5cd530b8de220ec40b937b0ca13ae63648655103220f4378856725c22e9a69ac37f16fd25364a182f704e209bc134809b1cda114469a894d1a2634649bb880d10aa3ae468b930d0b46162c2c78d0d2c0e4c2c9bdc6630d294c2e65e86d50e1a1c2c1c185b1078e0da49d78d0a9d7311441348d1326ee203442a895105ee09bc736808f0d924b8434d86951a1a1284272866308ba0334ac8870b07c20e6c2d883c72b7a342a4a6c27104de026c736894d1662352c68183eb26f6352498685a30b16163c696960726163ae469f92c98dba4b24af4530bac6a156c36f8d209d7334b46818d4b16620bdc7368451032a1fe44288eb9078e0da40e186b70636175c98585b10aae348275ccd4b1cda0e0c1cd944b1d72198c9c394d92823128422e537b87d61b244e68d3f26f615642ae8d21281f13f4b15537b88a24e640cac7c90fb606524a6c2f704d211449bb8819103a1ffc3e7894d24470fac863846d04260244158494d88a209a49bb880d10aa0bdc138826f1cda34244a68d07261a168c2c5858f19fa488ca088d00a44709c413786750da2512c38583830b620f1ca728369275e33ea4a6c45126ee20743fe894d011e4b8434d8cfd096a12842728567019a176c1cd937a9a6b114404d894305ee09c41378e6d1a1e34f49118d3b261a168c2c5858f1a52503c69a94118dba57a4a9792c9895a532c12792c8a81f34dc138826f04d219d432a86d1101a2154a25870b070616c41e394e506d234749d7c6b706364c2c2ab52239a7a34dc17b82690d92114497086951a52198c2b395770ca13c6e34d869509424bc24a1ce7f128609a404d84512b260ddc1bf8b6f16ce4ddc40c87ff218e3ace10d8aec9d3b16c49114a1b9c8e156c71e494384d2026c73684511cfe250c986858b0b1e579cac98a1b1d4a4ddc40c880d0fba215474e8559262a587c33a86d10e1a0e0c1b486b724193a7674e837b19ca26fc6744e9d964a2ca44dfc3eb23e1250e228809b04d239fc137808f2c163a742d18943137e060ca6795931e360dec6728ced1d6633a278dcb25165a2ca4759c3eb26ee13ac2ae93ae9d432c94596865387d6194a74ec451013609a4b058e7f1d3a33946768ceb164633c41f593770ace206440e87dd0f9e065628c819508d93a76b05959314360dec3648b25165a2cac1f585671d653a5618994149d13584c6a54e6d87b612a422e49bf8b361af41b4494386c6561245cc445009e113217cc2f9037206f4a99836c85f30d9c1b586b7036e155a04dc5a7277e023c04d845908ae169c43588b9030606144278c4905f2250c15582ad040611d41b382d90d2d250e624803301420ab245cc5a708ae023c38382f728221abc35882ab055a166c1b380a103060e64a7580cc85f33124a0780cc81370be404d88a991520dfc1b888b8915322bc1ba8942907f22a44b842f985f220fcacb485987c6186a17cd59706c606142d3845708b209c404d8081011e39b423a87071d3a3a5442c884f0066564417c80f301ea563c7448e911d420ed438489be90b30d8c22b808f10b2564407980f5078d39b6acb81850b4e115c22c82710136023c78d884f00665644050848900b60ac40788707010239b476e4f1bab2e06142d3845708b209c404d808f10b200ccac880a105ea3c6a42cc85b06fe21629ecc5ad08e24f62b21c6e30c8d5836b06960a9267023c019812b126558fe00f83d52c7d4de63649378ac8320643ff94b2ac7f148cb1ec105025558ee2d683ff0256148a6c2c3711b0958e6163827cac6f06e41d456358ab215a42ad854d157558ce1848320ac630d54771562f8daa0e24386562d805e007c098562b8dc61532408c5fd0da22042b14c5172c4f1f84404562587c60f5430d5623841e080430e56218d9655dca50561f965e0dec677561dabe2237646e8852ac3717fcb0cc6e30c79585e35c86b30a993c5e40683831e2d585620094acac270e24663561187ce52b2b07c6a70a2558361bf837716ed582e59a837b19e95786af093eeac130dfc5ca5607872e5392b02c4ad0d01580e1bf8bc6ac0320ec37755ff90761bcaa17d42f0a2557f6aee8a1aabf717fcaf155f986fe2edaafbc37f178557d6412868aabe70dfc5e655f18da219b438555e9aa5e57a2af7c37f177557b62fc87c6abd74fe434682590c5d577eaef8e28abd3093c32055e78dbe15f42a655e581ea0c0aaf1c6dd0c79564eac988bcabc30dfc1bb8b74abbf19b471155dd86fe0ddc5bc55db84760caaaecc37f1791575e30d822eabab199c33a8e4aaba7199c33a8e24aba30dfc5cc55cf8246048451854d987c200bc36086df0aae53641898154ab9b199c33a8d40ab9712b434955c980660c6cae3c5010d7d194e2fc86530c1d57169e3883aab87048c0908a1cab83016c11755bf86fe2dbaadec26f019a52c40d8953306d156ee1bf8b3a8e77038439d55b98bf24bea9d4c4eb275156de00f822eab6b0bdc34d55b3895a1a5a919d2330a3156c62b38518ab5f176c8fad1f50de556b61b78ce28ca74f44329481190221952ad5c6651c4d213642686f08cab17f433a8654ab5316c42eb55a78402188204dc09b2b2d49ee93d9544ab4b) (ReplayFast.packedGroup 6 0xe64965869aac970df463f564786ee49cead081952c8e49cab24c69b03be480a939c5a708ae023c4568b230e0e1abc2cd8183240649cab23d5a101360de45815437873250dab22d1fb1241586e0978ea6ab43026c0ca837f2b41581e26d85eeabb71f8c3ab8176ab43169c22b808f070224ac383891f0d5e166c0c1920313e152ae0a087e30eae05caa07c6e308561532935c4d70d25493e9358c64a40f0df45844ea196060de459146538b0a48322c5c6cb0ddd065604d81952b22065404d858a8157014c055458b86fe194a0cac09b032a3a84985809b249e162a589c37d1635162e04d858b032a3a84736940f1d4239b41be8b0b16262c6c58e8377261a2c242c79407240e0db41b58b0510a21aec1c186d50e1a198c33a95e31629503e1be8b0b16262c74aae86c9139a2c54903883b0de215642ae940f161d481e401958c9d4339b40478451166e2c0c5988ea10d86192422e80cb094212b4ad08b2f0cea2cec406885528960e0c903858f0e0d3a862288b31164a2cb41f585f91d42183c14594aa832b026c0ca95b386fe3af2ad0d5110c821a64ab19242832b0dfc0ca54eb89c25682719c55d0ace38ca0cac09b032a493e324845d095a53aa324c031003e192259dc5fd0cea19320cac58b1cda026c22881951676163c1b5836d07061aec18995970bf20e047ee8c65189a1b5492794858cc619d4af18c5c9677065404d930d1fb91f2e07a82fc832b162c04d84512b66168c2c7836b0706565c2fc8b3b07d60e046328c590d921f2c2b38469032a12d442894850d2556ce2c5809b08a21c1c35883672b66565aaebc4e10d2556ce2fc838316760fac1c08c650d921f2c23484b52b66493e927870cab67198c34947cb8f961ffc30755978702316a59dc38118a524ae1bd8b3a8b17026c2c5892b2b232c9ca2dc37d161924ae1bf809b0b16194e1c08c548b17026c495858b04d2114432993a328b645349bb881906fa1ffc585958d8cfa431aa2dcb2516062cb41f593770527206440e87ff0f9e431c149846ca7472cc4985c37d162d478e8a6937706fa206458e8b11107a4e8a8a6c37d1625194e04d892b0b1609a4228837f0ca53c6e189839706d1194e3298ebd8702317a329c38118b6194c6294b3b87023142495c02d005e24aa2c5c92f0b1600c4324c3e307aa516a2c5c45d2c46478a17cc0530149026e04d858b05f24c342c7836b06da1aec18c83130c924534b2283aa8c9302d4064845d003e0f5405295d7055d0be617c809b0b16591473f42f985f2026c2c596452b250be617c809b0b165914b0d8e6d0c922cec5bc8b7716ce2db491186ab0d862dbc2fc83eb2b0a15642ae854d16d52ceeb0392230d561b0c1bb8b352b1a15642ae854d1651192604d858b2c8a4534b0d8e6d06f619242d1922310d61ac4361818306ce0eac1bf8cf52b2e15642ae94a919d119261bd82f90136162cb2295e685f3026c2c596452b26162c04d96450b9656448a6961b1cda3af4ad98b7916ee2c8c57686c90ace1bc441c91b70f363c6c59d834d061219245b582f907560d9c35b83190636155c98581372bb62dc28a6c0b701960bc422e82ad003e0292324d1b70d9213ac2d88719252a19248a6564585ee58d615582ad00a60294074869aac371af42cb836c9e372ddc364831306da0d9c2cb8383251e1c345b586630cea3c6c5b855b3ab660ddc59a55b38ace0ddcad9561389fa4ef2ad9cb370d921bc441c91b72b662c7c1c4962f251e198c33a8b292c362cbaad9c31306da0d9c2cb8383251e1c3459486630cea3c6c5974ebd8b16564404d8e6d06f656cc1bf85670d86114467b8ce517de3af465c834d236220ec0ca83e7295a188cb0f957912893af62b38ebd2c174de44294ebd8d920c4c1b683670b2e0e0c75e870d0cea33baac8d5911db9581e5b695e986ee2caaaf3c37f19d55646ac995912c1956ce1bf8cf4ab23026c2b395b32b2256365968b372b1a2c92adec0e9014956ce2b3837b06fe565e67b8ced2b1a339290cc663243156461bb8b6f16f22d9cac6c5f907d6561630791c5244d55de3f08518aa67431ca55d4ab08d93af618986e506ce1afc1c194cb1d7a3c6e3728557067619022c5c58b04e2026c78d54d99da6344a78dd4d91e360a5c30e83e329961174a75c4a10d2553669859511005e0a5c4a6845ca75f0ddc5b8530b8bfe187430d822707aa478c22e52c9964a0dec67252238b461c1a75cd62508b9253625095b29287527c30d48118a0a06142cd458b84e209bc04d894305ee20442c5465584364fe22c5c09b0caa56342c58943129a3b4c17b826f04d239b4047845126ee0dfc4068b99172e215436492e10d361a545c684a109ca198c22e80cd2b221c2c1f0839b0b620f1cade8b8a8cab250c17b827104de026c32a8811a61a163cb0392c91e3519562c58943129a0bdc134809b1cda114432a875307d620445e38bc90d9227345de8eb90de220ec3ed8519063e143275cc5590aba503c5cf450d8de220ec40187db0a1a1442408c37f12991d4e1bf8b828cab4ddc1bf8819103a1ffc3e79223107a2e1c5c486c90de215ac50f458b929a162c1bf8bb48b1725342c5837f171d162e4a1894d05ee09c41378269013639b42288eb9261a168c2c5858f2c0e4b241bf8bbb174e2d145d983090daa19d432a881110322034275875310aa)) (q (ReplayFast.packedGroup 6 0x5b0e05c85c8ad830b94ab956bf821e0562b5ec0c909cd48ee228923aad7719b492d4f7ba8f63dec29b52198ff2214490c56b98d1a2094b578822ad6f13fc35f56b585c255cab59c6672ccd5ac622883e708fd5abe40b91b72815486636985b124315ab62d895f09bf719946fd56aba3f65aa61988366ad4f102430f56a58cca3932b51c6670daa1c2ab50c4ab08b95a7eb32943129795a7642088070c5d5a562ff9694ad1f1b8cb475619ac325a6e16b824ead3310ac226478183e61c5c3c0826a8f570804a2147118e221eac1f956978bfe187ab4ac42b2c315a4e32b9510ad23195c311568f8856190a8fbd1f70de15a3625d968b8cce1a2aa09c6c30bfe504aa1ac5af26353276a1a86ee9857327461556899c3215b4559525b85c2599a3cec6d50f39473692d91ccad0f1b2c6a2568589561722b41d1a521d217448d55681ace20d9a904c5b1241135e636486cf0d9635e2b3fc5fd0cca193ab3ec6670daa47e2b3dcbef06f22f42b3bd67714ca159468d567998c20de467956778ada1584531567586d20dac0469670ace7022c046836aace30c6418d8032acdf032c05c8300acdb0f5422e566b8cce4a52a9ed53d244d502e2fe86752816512ab34c5b10ac2540c94a558989ea5622a64c39706265322b33d43325255996336868aa77f195c9df56158cba5852b31c65d0816186ab30d1e104513a762ad8e9cac8b501c1cb9644acbb16c49184d7b8d921b3c6bd5577aaee3af2b2dc659261958fe04d85a508d61b14383865b2c7e3af675e8b30ac7f1b142d287070cb655da235c09b09ee16942cd846b2cb639b4b1f845d094212b4b2e565f86fa2c3ab2ec583279211348f68698acb7453404d4bdd843a086c5ee4cf585921a52615cc2b19e9596610e821b17cd2f061bf8bc0ab2f31941c08b36aa6747ec1b3524f86da0da41688276a29b196499e4b1386264722235c09b0d8a1694383865b08d62c4c7eecfdd16692c4e235809b0b4a1b14383865b13830dfc589446b813613dc2d286c50e0e196473686570cb611448a69533165a2c0c59b89c1165e11ac595924f0ab21584b158b28aa67453404d85a50d8a1c1ca99838101361b142d287070cb6195c27b959708d6316436496590a3a0f9ca1e56598ab215d49138a4718ae210c0e585b110e954ce32d9532a7a70864601514d81361b142d287070cae196c1bf93d30d9245342fc837d25f62b929e9c5a50d8a1c1c32d93d2acaf4714376446b89c211aab2ac6572959594e37186be986b085c61a565186260e841b3564f8b4a13dc02d80570a45192632b8648ac9b195c3495437a86e09dab24c21d125d4e1e32d938693831b244e08b3aab6747dc913543da87a52ca926cb3b249a4c6aad3d4b3290f521c404492ba40e24aa750c21d04362f5a495c92b1d41481e1bb837f240d56361bf914caaef0df41bf8b16aa670e0463254858242144aa1bc6032b4d486638592190ba932761bb8c9ca7a70df458e53a386fa2c4298dc6750da21c2a929c3eb278d493e2fc92271076200c40b8611050e4dda90bc219238d32761be8c8298570de46314b09803e4752435cc71193a050452b4869823e29c2145c6ab0d5a18f204dc86901360a2c435865b28b524be10b8c2a90d70dfc434c09b0cb60a2c234cc5507022c9a149c0ed26350a2e04d865b05164e8c32d95b285170a2c1be828b0136196c149886b125e485c58e83eb0136195c32d846916364c542ac867d142a431c090850daaee2022234c09b0cb61c0443486590e0a20441bb8b0908d22c1436a830907d617e4736850d249e200440487190fc213a42758519161e1564b15524f8136196c32b958c8a1b0fac2fc831f0a1a431c2859252a42f0dfc145492f8136196c32c83e1051521ae04d865b0516195c90b42938cae196c228829310d60dfc58a892f16393a5610d8be890d7196432d83e186fe2c2a149c6570cb6485a145c09b0cae11441f094eb10d60fac149937705160a1ca99429387d60a4a497cb3b10321ffcac6486b8cb20e0459247cd87022c7a234c6e5011e3c6ca038597125e517474a803287c3026c32d86591cda195c2288c5b18a631941f08b030bf20fac191924f10d6318c98a8559148e047c28c87df0f9a2034234864d096a198ca4286990c82181c94d486b8136196c22886570cb22c0c62d8c530bf20dec628832307d621ac33193d290d7196c32b8c5b0cb217e473688690e0a19048fd886b0b2e060cb248699094211741f1863d0d6e0d9c2729436ac93196c32b8c5b0cb2314c1f5870105e6536c3718c570aba5612b23c5b10e1553ae1c08b2ca9971c14a7543e18cb2195c32d870108a2316c6298c4d07d60c4c92786e52c8e12b4a65845d07c21afab23c6591cda196c320964723f6501ab23c6e50cb239b432d863d0c820f8c126845d0172128417e8698a49f196c32b8c5b0bf2493c9e955a18f6620e20cac5f70d96471a04dd5a1032a026cac8530b84322fca959d2b30d354aee95d869aa3c71b7c9064195832a169c9df91e2a59713f4a5451e3a3c656840ca809b0b4e4b2c1be930d16354b2e9868b34a4e70ddc59651e3ab42026c939930b24e656840ca85a708ae026c047964723c6136c2f7837d114e592458451e3ac8e49ccad081950136169c22b808f08a20df44538b090e0e1abc358859b0306480c8f1826906ce) (q (ReplayFast.packedGroup 6 0x19c4eb950f113615a409cc1e52e9d04ce36f95090ab21b8c37386c7026625044c289690de220ec42187db0eaa1ff40108017026221bc0fd895110b60304059806b03ca24b445685132b6248c40e584ed0b66176c0b98177204200f406d823f047a04e2099c6df0dce0dfc01080170266030405981e510c60d4448248d786fe235aa34c57528d150c6a1886eeaf0f01b4035912b0a6644babc2c16102be3df2a29c6bb0d660d0a9a2c03b28a64d12bc1c803102e4fe4bc0d6d5042609a415557698cb60bdc34a561380d201b4b095665a44e4f1441d55eb85b60f0aad1c5f710a2214c42a8803100a1c74af541f78cda1b2ca5085fd0c9e5994b3384970c5e07dc0708784aa43195c4f7c4052959222e293888b13ae156c4f7547d8c72361a9f9c5ab2b454f8636893f290931c0442444dd8b5613724bbc66112ed4eae32e93aaa69f034c9a74a0381a2280a9afc5a327c14d7632f9768939f040c4e749df80c2277a09cc061027120860b0947c8907067c9af400b80c2002a240c25b2a4101de24187050901000e0b2807723ca2084008800326b95dfe17a82ef01995df64018614aef715fc2f65447859a511abbcc1e1078d4aee95d86929f4741347d1816121555ddea038397052e0f1abbac089011e121abb9c08b011e167abb8c1512a195dbe0a88342ae7749b4b9d576d8d6a1adc08a40a781c6029abb5c6bb0d660d02bb0c6e50c85446e884976122355da630182250c39588eb11827c9bb719e413e4d7f9afe376abb3c60322915ade1bb8cbcaacf1b9cb5b4e3faace38fabb2d1191f72096c8a0551386de313a9f0c5bb27c141de8838ff90512453a7bbd0771eee544c7a6576388161222ae3c6e32b8d5d4e045808d06d9452632b861ca1ef537434c4fef811e5d4a7f3c1c106d13f867f091491fde0a2487f4fe19fc20a041478fe69fc33f8414290f6aec31c2488b575fa4da52e2baec4a50b910bf605880bd05f952e627e94b8aeb74c0c2ce537381964dcabacc38323755d5e0db8156aeab016c30d525f818e497ab62d4dd26554dce05c82fc84f7080413d51678d76080cb625139805a4dca7d8d1391f6209748b3575387aa00ca63ac37d18e94a1e1b99286ae9f5d3c8128f5302ca404aba8c2f705615d3e7bc8f6b02d641e27bcc15f02c23de2ba6cf1b06a15d2e168827cae930d0c19f81bd02ad45767d1915d04ba44b2ba3c2d504a15a16b42859eae8b0b643424d7f9b520e146bf574388b211fa425c84b067953deb50859e9f533ea482a4d638dca49b435f4d599ab2358a7ccc03924b13e0e7cc8f8329ee43b2ba0c343021e1afab9dc6e72b8d49b618a97408a7f015493645398a7e14e435f4c7586e231d27ccd73b1f31464e8d691930e1246aaba0c31700655cfe3428698ae7b3dbc2998fae9b0f0b5c1284d639b0e0e2c6b1573b84be09647c55739a3a25cde370834aae6b276c2ad89eaae673e9c8af825d22615cc63738501062e1afab96cc0106ee307a891c3771a113656b968d949f5342cc0b08fa89f33448ca7b8f98ae5f01640984d5987120e1c6ac572d86e234629dec1532779041e08381090d7d5cae0da85c8ae530d5419f49a586e22692b93c37713795c961b78cde875301a406083a9067938fe3658e3ead0f1bbc94996869b5f0ddc6d748dd91ba4a52992c39926495c8e1638300acf359e49ef5721895e1132b8fd71f0aba15ac55d4e418aca2aba570ce2d15c2157c720571f9c0e1594556532d8aa64cb42a6571d889a5c6e45c91d4ae331b243678d7cae2f02dc05a83aaae2b17e4326571389c21132b88c14121555c3e215857908955c3616583aaacf35024b6a4c81acf23202b85c6e50c7d5c063339433244d36d6b808db4ae130d2c37c55f5900657d22bdc6df0af64832b83c37d1a114c2e9858c54ae0b1b8432957038da61fac385570186ee344aa46c6dd0ca513762c2948c8997137426580ccadff3dec8da56fd8ac23812b7dc42d0c795be637186bf2a8f1814aa34e378aba38da3f5c7eb0a6d5bde46e966a97af0ddc1be8bd69d9b199c7664f7b907620e442187db0fca1ff47bd56f59d021bc290bc5f9242d3a0641c8843236e1ff491785d70706070c740484d8d922132a9cd5390c215bce15b80e10f11582eb05928eade315d49d64be998060df45f456ef86fa3462935c65924d55bb632c8488add7199cb7155398fea54e2766cecd104a200c40b88b1050e5b52b20d6412da947168e286f28f0b0acc3c256e98dda47168e288b0956b15ac2ae8ab48d531b6c18486a8adcf589c863548ba916208ab72c25b02e95a9605787ef0b6d54ce1899533124157561be8d329ca35754b528e50adc70864458949b1d995b86653837d1a795b7e18d924ea4e3015c93856dd8cce1c2c9e9d27f11613a5674a837d27a53a5674a8c64adb7156c4df56d9822e05ca766c5f90d1a0a0c1468ecd2da929162fc87c714895b5e0b090a2acf30ddcb3c4c81990233ca9ffc6d30cce4ffc2eb4f279e4e5b562fc864eada75734b68c6651a895b3e10c8a3499030df464056cd847655fab65c5fd0db21994b64c23b0c5d4b5626492d4a437486cb25d64b19d9290610d8a40a4370de490d53398d364bac22450b7a67210ba830d0b720c1569eb138614a1cb0facad350b7a16e057c87256c785ae536ab62c61b00b608a2a4bc4eb292d) (ReplayFast.packedGroup 6 0x46dc09c89850b624a3c39183830cc603144a083470d76191c4b4931b12dd031609c81fb018a03042e4813300e624544c285592a6220e48db81eb027d04e60fc805d026601cc48a81390ab207eca988839236e1bac060806d00d601a4010835506a2532446b85b1251e1c8c1c18663068e1aec32389a4847b101432f94ac83f301740998073122a04e40fd86eb018a03042e4806b00420d541a894c911ae1564a988839236e1b34036806b00d216c494787230706198c1a383072a0207e211cc0d7105e00e492b41f980da01ac03491352132189c298871883d701cc19192ae827315640fd9531107246dc06280c10b9204e409f889d0282234209cc559027207ec06280c10b9201ac01081eb132e532446b41ebaa6220e48db806d00d601a42d8928f0e46460489783830cc6106419e8641132504e606280c10b9204e44c581fb2a6220e48db9727027f01ac2d88239251d04e6061806b00d204e41d44073826601cc4f2813f0042005c42e413f80e6221c03989e512ae04cc09f81210b06272a09fc073018202cc0f281fb2052072c463407383f601cc09f897e80e707e4039813300ba07ec036806b00d207ac36d8309028208f43eb85b10b06276c275812129d2403c80387d90e3217d43148643140108f603981eb0282031406085c903f601a411f8645215907ae0fc80730266031406085c900ba07ec11e823f132a07ac2a7806b00d21d3c1dd86fb068d153e0348f550a9e409c0b290148a9f05840b5907a83d707ec06080b300d207ac4dd8f5503a6409c0b0907a847b03040fd80b30fae16c411e854f03d626f40e990290b0604844ed454f83f61f5c2d883490a9d07e609981fb0042005c09881f90b0608fa0fcc073018a03042e4805d0fae25fc3a78645132a232c060806b004253240fc474f80d21d3ca4789948e9f25fc035806906861bee18988ca8a9f01ac03483430626235a0fcc377137504e6189834280e701cc0fd4133818a03042e4805d03f601a40338919026604e40fc854f00e7226c03987d68a9f158c7d141f98df6279209cc06900ce04e4443856d1f4504e603480670ac23e8c039918a8267246406280c10b9207ec036806b00d226442a786c90266489c41c91b7027216c494789e1233644fc85d905d0ebe0b04298841901f206a40b0814503f21d3a124d251049104e60998919018202cc03480670272221a099c1330a9f07ec4c889af0a9e16c42b195508a9f26bc0fd89192792272c2b4854e935f264448c80c5018217240348067135e255c4f293c91396221c09090132e9e0304059806b110e07ac09083bb06924154aa6903c935f07ec03680690b621f5c4f090bb20ba058444d4991923201744c289eb03f622742b1920d141e54c441d87db29d24f244ed4239847244ba48cc021002e04aa48ad52712ad017602e884e90bf03e4279853683ab0dc41ca4133923207ea02ec1fb00ba04cc48c81d48ebf01ac034913f064a42ea0eac0c5026603042e486b503aa16942cc80250042005cb1d845c83ab031409980c10b92245442f81fb00ba1d7c0ea86e50dd601b4035806900ce008400b81310b0e44fc85d8fb72336419c0b08419111d075673a95270dd61ba431283af0d8e1bc4275883b1072210c7bd87db236e1f943fe93f723e248bc94a85350baa175c09183cd033e12740ea475f8d8e27ac4c889da83ab037c0ea875f0839264627596ff113925461be837f114d22de1b8837f116d03fe07f80f90a2524662b0856d110d245609989152a4e217a48ac1fb0b62217c1bf88ee91a31584a9888430eaa234408e88ee91af0dc44d748d182e6072c477430d861a0c9a445c4eb0a69217e0fd813312ae0314060806d00d601a403385c9130a16c442f90b51f5a44d443794fd02ca438c47c83bf04ba458a42fc1fb0266255c4c285b100ba158442f922710861ff40fd8957130a16c40358069018a03042e4909900ce3e4443781650bad217e036806b083225a432086630e4510663158722847301a419290ac80bb04cc0fd805d12fe255c09fc7d70b622612038c0d703aa4a1492c405d8266017403881fb047e031406085c913ca222c4eb8021002e226c09885870242419a038c13303f603040598021002e1f5c03886f5026201cc09dc1e5120901ce44e85b1110d01c6370823d0dba01ac010801700e2272ca8a8131110e15a4090903c80e301ac03485b100e25cd450092371231017635a805d244252dc35a80c5004a169422e859880e301b403585b10a6614b45008919047644ca02ec133018a0304035806913ca01cc02e908f0b925e1a02ec073122a226c0998069215e279442f81fb018a0304036806700ba050409d813f132a1b944ff85c9047e08dc11c8fa500e24602039c13303f60314060806b00e6172411f914280e704cc0fd80c50186030403683510dca27fc2e4823f0d0a5402038c417083201cc038464586460d4211fca0f0b62279211ec9910b62265a099c6df026625fc36f8644826704cc36f86e30dce08f446b81330dbe1b9c11e8575273a0f9c20289cd06fe234211ec1fb130a2504437856d239615d4a1685af1d0104ce09981fb047a08fca1685af0dce1b7c363887f113a159cb7a485b8ace4a4211fc1fb047a04cca1685af0d8e01a40338021002e15b409886f113665d3a11ec0c102661b7c0fd80b300d2))))) (q (q (q (ReplayFast.packedGroup 6 0x4cee3608d250d821b1499d8e0aa88f1c0434992b326ca1aac35791dd019a12c42a6543181921c0425291dca82f1aac35781b5036215422e0c5c1299d3846708856d15554f5636086c51a2e2ac408e8b96a7a7159c2b58ac4a79b2e5c0908b3490cf1b14433536d8ace15ac56453658d561abc034806d0aa54d16258844ca1934324349533b82422afa99bc56b156d4c76272869aa5831aac356842b0c7a1abc2a684b30aa606fc380867925824c72071c0e901c6113298ec0690d8a219c06652c189ca1a6c076844ca55f1b1494aca631446048c55252858dca0d1a92bc42b2c8548be9e993dea4431b64b64520b991e560434a4c9d8bfa199464e49858cca2614a5051f985b623428e5d0150c8d466e9e39398a3171afc32392392315293e1be8a4ea3170b5419c824ea303197c15851718cbe18728b1c0eb03c944a6512837f14c92a165328371150943d6b9d8032a19312cca23472187161b3c186872125253f9e0dd8fe6a167169c2cc430d84760c32851d0a329fe3e22851d0a304ba096c88050a3a1ea097c89450a18afe104a798c05f00c201947b44847876a0adc42347eb83fe4db23d7c6c51e61115627586d3251e16c42ad87ea814f0f3c22a87af07e5012602480a6a0f7014c9e65071a8da16a42b9901d80b2147280dd1f109d6482a800c6670c9d3f5636786ee9f87015c8f5812b030a0da27e0c65d0c453e7623a805127993e5e08281090b353dce33686d123f13d8626d93369eb3063c0c48fd498d711641f249d1810a020c8644713893a1c4a4e2c03d079e11944e888ab819e01e2453c19f01be1d123f6c2d304f91df6883915f04b244c23b0c5ad0a491cc63988fc08e6f3f0c80e818b20491cc680d818b2041077661d8c01043a2f9a0ecc217043234ea0c9d4310d1d04a60948cc3042e31aa094c21b04323132056c25d1fc9025616c8680808341ec094851b138a07742d48193075e172c362876104fe1c1c32f8041106604fa020c0d10082025439887370efa1d940ec8199015a067c0cd819d1eb2041409a8357282e1fb40b890a106c642ca3f6cf67289a3d823b0d07b0252146c4e281dd0ec23e7409f47618b960ebc83d81930252146c0e185a90be617b44e281dd0ec201043f6828901ea4b8c453816502ce5c8c7cb48a7914e5c8c7b048a782e242f23f6c0d1114e22ac04a92e70e6e1d940ec819f033a3d9c0b890b28ec307744e281290a36064c83d83af0b961fb43b08f9d027e3dcc12f8f6e9f3b04a402c8f528ec3034483d81290a3627140ee805903260ebc2e5819d03b21d843999301027e3d4e89c812a8fdb1fb40b8816521451fb67a98f62827f1fb40b8813e9ee7034498088470e6e02b43b281d89ea7059c7ce47ed9f0e059c7ae433784aa094419b92388adf00b4095414781f6051a0eec3af0b96064c06881dd0ec61ca44e281c30b5204a428d85f320f610c487185070b960ebc0ee87630fda3dbc7dc856f1f5d3d462d4933a938b16a4094851b038617b40df81030b76055a094d07b038616a44e2812902da15fc2f985ed20e25d3a094c0d10326271401f85070b960ebc0ee87630ec21d1c399931d025127160e185a9138a41ec0c981c31ea216a401b977b075e3d4c0e185e120e23dcc809900102e2066c0384f53833a05940384f51a8da070c8b185e120e23d4c2188f50a2c716a4bbd4f539ea63d040b3852f144541c6a3685a90bc206fc28f84fb02ad41b6836853320bd3dce2d491629eb33d647b9816520e1458e2f685930a3d15be297856ea26b0f4424a841ca1c700dc92c4f5982e2059c7ac50bb894259b285bc1bb030d37c60df815a8eff07cc140877e90d721ac0498d69154605046f8507b838616a483d50b5887e17ca84cd12b064a45c283dc43f088217ca833c04d045e08a482ec65f0c35409e5328a630b6229c280ac207059e093a7f7c94f009a3eb605b91d49f4b042cbab44a989520f6c2174a898b622a240e981cf14452a2654481cb16d53e4624f84930ba93dee030806306553d5632d82aa9d0319c42d9870a9ceb040c0ac4c8f85ae0952507c1bd02b528063ed881e93ff0b6c34742eb81b20bac03c471fa3e21c7ca9849eb891a13124f3c05b0461278636f85772419276e0908a4893af1584b0549bd823e14624ddc4eb0aba569428949b3936e155a4d7c6cb0cea1c2a4d2d5db0a31265e4cb8a4f0ace292a4cbc56d0ad6323a4cac66d12a9264e33395f511612646345949b0c1d25a68dd89692ccd262e333943d2e2a2616230868a92d30e0caf549198b5a122248ac491035a5bca47ac80710a91e0e331938686bb14042a9426baa7649fc9fc41f78cce1b242fe92932376237492d883b108206b440b88070e3a193c316806506b607da0fec35d03fa1e0c13548d781c212443c448d18bf21fd440697810c21232e3339759078e0b6cb3348c780b63fba42ec47527a91f5e2ae96648ebf01a4b3a810b00651d3e31591828df7200c3ed8615063e145a00ac3cf008e0052314c05f2581189e91c82528a9f023404482a911e914c6104842f216e00c419b82528833023416780cc875312541e8841a83af173c0d081d6847f128423a80a5003e11720fcc9e726ca20ba0f5c5a52ab504fe0b290868273036403c413384b64d12062c1d30bad01ce02e81fb00da01ac03481330ab201cc48a95311072) (ReplayFast.packedGroup 6 0x21d636996472e06500442b815f10e95a9e25d868aa96b200c3c994b50c2156d68a2911f04b63ef2a79d4f321a244742e89114a9e753ccada825b21aa17448a155b59efa17447dd54f3a9e644f2aaac65b2b6951161f5860e881b1034aaa53d38bfe5a9a87cc6f302e61d54421500b8c0a5bea7f8c69f0a253fa621594ee9f4700bc00f812a9c2f047c0908b2a9c07380c08f81211665380e5ca811d1a2932266598ca10976322255fce17157e15ac2b68e029c234f4c7084f65811e12aca224e35a1f23fc47f182811fd12afe70b8e351c2e15a47054ab5835e458a41bc83715962ac42ad8abe954f3e8c553900b02de3d92553c16902c63d3241bc837156a2a9a41bc567106d2a0e1b88a82af6b479c2e457b385ee0f0a4c8c5f713215ec61ff8760af5f197c31057ad8d661ad48f957ab86e6335abd4c43f25d61a6abd3c1c10b915e8635d86b3067d512616c9448a2970374bd04847831e211a87cd0f922960a2488050f9851e0a1487c57998b4e1222bc5c03d2f15495616397988ed7405492182ae8443096c0f8803b2f1608843b5872c848b091401d9254af4b48e412857a3809e4752bd0c2b90e7d4b0e25682cd2f211dd624792c28c7703d43ba407b8ec61ca403d41118222044c31d47ef84ba4a2c00282408b731fbc2dc579f88ba169c2cd579d86d209f231dc6370c761afa0bec17d06ae09f2263c1a1098d5e6e24e862b08394a2e12e81388eeb0b34945407b81ae05c492c40078eea498c3df8725083a001c03d400b8016106abccc29706015e5e258842ea5f303c497c579585ae12c433f473b8d121cea92ad25500f1131e24884c6af27517413e579180ce03b4066578f810a0af439f541987ae5062bc6c1b327155e2e06d8078a17711c485d427985a209fc13c50cf8ba617348675283944228942b38a2e9b0715ac2b68e0e9aff31cc1b98379199d358612f9118870b35d46e683851b35354e6a98d610716360a6a9c389070e354a6accd591afd400e0b4816f02e2400a7e6c0d725053f1e7e3828905023f327e3cfc7050a420abc4c86915654eee93693ba961b1b9c2a84a4b94965e24586812116055e2608e811f18a9292e5258a150246291a639c37706fa0dc463940a788c2029abc3c6c325e95e067968f210c563bd2bbdc05b08253a4e36083551d2511de02a86c30d8a0f5423b56318d8258c24f5c46113d54bde36186c5003a4bdabadc6c5025d52ee36094baaaf71b04abd57578d820d54756573b8d820bdca5dc3551e254cee36086c5267652ec2ad85611a2d52ee99d86c12e7652ea99dc6c30d824ceca5d855d1c8e086c61b533b8d861b04362855b0ac24ceab9dc55d1a615cd639c84c4ae4f0d549dd57238d820d5473c56ff88ea39b2b7ac6c1069a3c4a621cc4300160046008841aade7441c898825b1f4d5b261b681b906cd59965148b9102422cba056cff1015a3cfa86bd0d71ef921a6ae78869166d595e8b3822aac93110c8514a3dac9228f2870d07d21c24352b24d64903a6072c57656499832072457a4a3d947a28dc0e78a129fb33f640665643a0923d5c12e903e9faf04440c34c1b97de3a8460d49c39fae270a79cc01900523ce4ba9560b89ea594ab00c4310c35520e32d9482abd712ec2ed55db89d615742894fd789ae3f6a39bcfd70e6d4f7620293dd13d94ece2029588a18716a42bf93b2a09715fcab45043a09640bc8229043203303843bf4fdb811e022420080769fb302fc05d808f01165d6a7dfc6b70d7618f27c0cfbf203106367ec90c3031a407a79dc18d1fb53ce611486bb0c393cce7998f449e6b3ce47c08f3505023cea7c0c28505123e02abac65f05594c9e35b95749f2b168c2cf4f7f811a022c9934f399e723dfc1478f94ab4b13f42d0525b8cce496aaadc65d0c35554659187c715d95536b2b94b2aa7754ac1389680aa5700cc0c296749217242c15648e98cbe10444745527855e543e07380a4aa031b0ca9554ff87d652caa38d4711a2d53f652c8a7702462862a67c1ff28f951c61f58d0692471ac4014808d00320224ba9947112454f5606d80d91e05052607c8148848b07c412d8244a6cb533c687533b9c3e086c61752c19776086c58052af86f62ca261acbf71a52086462c4bdd97ba30d464f486784362bfa2e0c8670d861b142e08bda90cf1b0c36296488b83086c648450b8a1605b476d85590a164b042b593650ada219c36186c50e024f5492e92ed01d64ceca5d94c7255e505c2e081e3019653f4bbf82b0a9fb1b0c362867d023a4c2aa67c21918a952ee36186c51c1e30a410d8d0ca7ab142c0b78e82a6774bb477552c1a6764f52285c50b0d8229bc3628ab1024628ba285c5590d821b142858a612976298ca7e8a648a17156435586c50d5e53fc2858a39154a086c9608aaf032a2aac215854d0b5e2acc36296f715594b063628a3904364b040ca8aaaa5831564960450ba9fe5404285850f299e2b02a80c56729fe5404566850b0a1e533aa80c55929fb143ca7e54ff8ab21b0c3628ab71552143c2b38ac329fb16ec38186ab0d5e1534a2685eaa99f1b2437d9600a96f038417453658d8a4d944e545c18e061704066533b8d8215ac090811f16694abe36292af267615ac5c5811d1a15526e0f88243856a090aa47d2dd00f511de23b841281c7112c22680e308f24dbaa26c4311e3d)) (q (ReplayFast.packedGroup 6 0x46d442187fd0ecf48c4598428d9a961c8c331828c84cf026c6968a6b0ac6149c6a58d130b0e1cf46a38267013634b45358cf103a64a7c74e473d813634b453585630e7a17543fc87db253e4fda39ec09b1a5a12ec681873d013634b425d8d030b4e4c3239ec6611d791b7e04d8d2d0ac254c442187fd0baa026c69685612a6220e43f287230ce619b433889d712da25c425d8d0327b6344c27587d710b614d445387bf0ee9087e10f8a6a851b5da475e42679d7a5da4aaa8663096a541210fc21f013634b46a582671d7a196cbb495550cc612d438587af10ae344c3fe85690ba9099e6908cf11a96026c69692111a920d542b68267135a463478983831d1214ecbb5828c8bb34e1c4b584b50bb1099e3758d4b19e226b41c18e89070e1b9c66e831306ce518c1aa8920843f348410f8d37242235246a38d4b013634b41338d3f0cda1c8c319c56d14d5099e371842b0bfe53bc133863c851b1b8c6a48d4b19e223744d686631d120e1c31e8cdd0a820c4c35f426785ae5f1210fcd211a8e087c69f8bfd04ce344c04d8d2d1a964c8c68184bb051a026c6968a6b0ada4c5c6a444cb84960842133c09b1a5a351c6a58633097213044b68971099648446a4884d0e46489c33986891076210442187db278e1de43fe83e907de175c0cf8b310e7e072c0c887290a264964277826504ce07c439e44cb8136132c6964633813634b414684cb8ad229aa146c09b1a5a56cca65421f813634b46a595f10cda317c2fb8f7311ea214442988550972200c402871d27f2183c317868d008e4c840f887b70ece0a3410f409b917a3524329809b1a8e132c2d788bd1a92352c36e8d3f2be2214c402866d0cf61b7c4dd8d210dc2331c363858517fa08ec31990c10a5e46b262fc66d2b4657c24ddd593099606fc0ad8fa51e3649ea45ec8bd1a95238ea1986ee917b551445e84cb0b5e26b41c1896f12e62cc41c08c5f137606d447183c30b7a5dfa4ddcb310702317c26585af135a0e0c4b78973078e16f42df977e91c72cc41c08c5f0dd6132c4b78973036a07841a8940704de16f406644cb97fa5c4469b89bb0136351c6a592350ab2581c6a4922710765ad462f88e31a06198426591be91c7156492991cc89972cc4b038d4914d65c4469b809b1a8e352c4dd92350ab2489c420871d0d16198c41d96c119e225bc4b986c51a2604bc929811f1a063ad475688e309960d42b88d7e516615b0604d8d472c0e35244dd92350ab25b02b03c585246b29ac04d8b31246a3524b8885a91a2604bc08f96070abe15ec6905711afc233c491a8d4924522cc453585ed03be5c44689812f023e15ecbf45607a91a581abf4ccc714d634840ad81410abe404ab88d7df0bd548d65988d4b0b4617acbf28d372fbe1b245988a6b1a2604bc2b5811f244e3adc91a971110761a8c681880328895f9e08f9234afcb1b0c1c08c5f2fc7197c9115737a3a25cdc90657e1875e564a265c39f073a132a4ffc9ff07915b06b608bfcafbf4e7485d938e937712d44dd8d13271316a49c4571196620e04383866118bd26ee25a89bb1cd5581e6a58d471a7e19ec336906aa99b17dc91054cba4223522a24c11f0702144c28c8c5f09d20f9c330859b091205e40488196937729ac2c285791a9234845988d4b023e26ea8e6c57f1a253d8625394489cd31594b8845c3a39a4f9204dc5c301363522731c3eb137e589c30745c38b86532c734409b9cc613842e1896f12e63d8497086932566156404d85a30bde03c406684ad254753342cc4f6189c2170c735c5a30bd539a627085c30b0a1bfc97085f1077e564a04dc09b1a2616a42e18e6909c217ba734c1df2b25026e06485c30a0e39ac1f396071a0619647348f6103be026c951560787ce0fac69b84e10cae595495d4e6b9a961b2459886f110761f6c28c811f14d539a62d596068b87138473186931cd235242d786630b8639ac2ac97de8b8712cc3318e691a9216a468985c31a4215746a485af2fbf1c8c6a545c39cc625bc4b985c30d36480cac94e6b9cc625bc4b990810be539a62c293151cc613843498e6789664aea731c65b1d7939867308e630cea399a730c6670cda3982732ce651cd61994734484b8dc6154a0aac84b02a95f762fe86750c5d5f6e0d0819f10995f662708586abeb1004a784ac19c1a15ac56048f58bee57c447a9456a917199cafa94b2a193522c34549918cda2642840d0c90d353f2e2d6851c9f8f42047e38fcaa39b17ac8e685ecaca717fcb29532d8aa6040c99657d782820caabeac25505aa0d9abe9c58127395e961a0834305aa5e92acfd59f10015f46172915eaf9f0ddc52357cd904e201491057cb8f320c82be4c12119215f1e2b096e8a2235e8431f5103845608bc32d92b883f340e48688fe32112444488a846303f143b68769103064a4212be2c4b30d015f0e27586cd24695f0625997448007123c00157bf8a7637c2bdec6bb062e0c54a4f94f0a9af04740908b68a9533e8c304920129ad50ee2008fc0961b2c34a548151287531ee1c08c7aa13f061c0dd8598a10302447e39081051e427ab32d6652f7a047c0918a68af7b2aac08e8d10af77039405441d78cce5b5203dc07b03ad4d9e0bc85af0b410ea69b383a8af734bc4ba28366af6f196c3d756fb80a256f2a12c0e502f7014405240d1808603440c5942502f5) (q (ReplayFast.packedGroup 6 0x1adc35e86432d8e3efa738c2d11ce1550e63383811671541632e840b0b5a550a9bfc4012ab543ae90686b30c3d1936326868a9fa71acc35a858323e53e0608f95da9887180c0ff861c9037118c40d4c3597ba30d20c4c1891f011d2e3808692831b022c9bf4189831a063c0c48fd28e731c0c2f545d39ff2063c86f400da1d6174c8d3400b9886003400544c38dce154ca8686bd20cd12363a5879107e50b7e16f82e519650266246846309861ce404c54cb8cb64b82a5fc57f22a316a429250f589f2148a833d56721e920de55f88369fdf1b34be346378d7e18d62828503006504462128111006508b602691d5016e516411681ff0c6e18d483346378c6e3fbc02691d5016e4544a2c4637809a475405b9459045a07fc31b90669b6f36dc1bb8d14986315742b38c30a2a307fcab1822e983f0214043915085c7311c5f382e3183d08b602681ff045e08b47ebc04d1f5b02c48ea422d8c3208b416b894f03fe0134033900b07f20b5c7eb422d809a07fc7f7822d1f5951fe1ea840108b94bd624680ae9f5b3eb4128422d8dca51fc2208435009a558c97a863d045a1c1433086b90c0a147c209547f9fde51fc084831703fe01348ea80b7297e5162a3fc04d23aa01340ff8067016251faa5fd413045d51fea4f822ea5eb51fc02692f4a8ff558c21a94aca89317cc0da85ea9fe31f6c7f854338dde20ec40b88e30502193a9f2c47d26dd32763658c9ca593014c1174b67a5920ddc5b353cd86ea0dc459a53bb9c8a38ec2d88e5ca7735cf47dd50d382d2434a9c7c079115600e47e2536b9ca2393a720c55d1c813f5e035803304a2093c28294129aff35fc9b5934691e7023447941478a5a051a1b0c1b906c23f5a326c4610c9946e68d891b92c5d4de6b1f8d02a63b4c7487385cd2d054c762e79682a6230f1c4954b0786fe0df458352e98432086c63252c389fa154294fd1910e9e44c2940cd270aba3462932ce03145a048c536523586fe2c3a63dcc7b16c60dcc58d473b89261cea912c1bd03620f1492f4e6587ea2ff2730ce611cc943e632f90f926ba527a286c3eb0a1a51128fac485297e11fa49bcfa3126d473627d812aa36b12ec347519b8aea04ba806c5fd24413d3e7a7816920193d060b38f40a2070944a3182c9055143e687c861a90d321a4bc48b99023a346208ac151022943e69c882270c45250e9ae8942a1c702f493690e2892f020c24b96a4a1c71b9c93293ba8933126494050c189ea4f92558cab1279a047c08e8d1695632ac4517812314dd427e33696a6a0f346dca255071a0525e1483e500b8d760c5c4a14fcd8552518c8514b6786fe2d9a6e4c43d086254326a9cdc906ee34e21c2cd53070939c635b86b10d7a5e4a5b0ce7106e20dfc5b04e8d8d761adc35e945d1d1a1fb431f4f79a13e167a7b0cf6119ab33541ba8b289ec30dfc1b88b569eab1694bef4f4381e63d8275ec6d12fb901ee01e807a9d6b1b4cb234e898d8a582a0cec19d1f9908fe074823e9c7f12547a14d7f891e4c826a5c6e32015352631c97949a8f023c9614d3f84fe35fa69bc0cf21c534b617b8f54915700dc455485d8942217220cc06b083134862ba93b896631bac5984d138cb65d42681c5a5271d33c627a907099bb0c5cba0482180de2082241c0dd0905331e0b18f7897fb169cba14b318d9238fa535c22b045e0804a3a49bb80ae48924b9c12b025e01649ce41478346051a4b8c5ab0be5018603081a90e851d9e0dc941e8b0316a42c085ea8e7b0b5412a46df87d6159c8cd46338ada47d491843b7876e56ba133d5c50de503162fb96db2c4e511204dd593013634b43198d210e7a03146a38d4b0ece352404d8d2d0c6634842d886d304ce1b7a3b3c9711a9618cc69080c51a8e026c69685b10ece340c25d85d50fee46dcb568d3f0ff61fa453591fd09d64c5c689476794d61d9c4b8ccc7245218cc6908d4b0da6026c69685b104cd1d9e3198d210ece13ac3eb8d128ecf18cc690809b1a5a352c2d891fd0fd21fec3b3496f828243e2319c09b1a5a25bc4b886331a9125c64b7855923c50c3636c830c92df2cc46a5896f29964de43fd496f813634b453581cb018a351c2eb85db0b5e12d425d8d030b4e4c8c68992111a921b24376883b0eb61f6ca24496d84a25184301861c8eeb0bec3a3c6572639031604d80c51a4234b4598874701363af44b697b312d6070c0628d210eea34b42eb87fb107a54c46a48349198e29ac50597b71a2525b60628d210eea026c69683831662352c2d8928f10ae1ff49188a6a91eb196c17b91032ea103169088d4901363af44b789732ed2555425384e5018a49ec992963f12d651fcad248bd8dba57eca77951110bf0b5c4a747478b62352a093c4eb0d9a159c378885b107620e442187db0fca1ff4aed91f10a6e217c2ea8045033a057c09380df0e8e4c42062c5af1a961b2406248a7889e4ba422647d78b064f6a3bac09b1a5a1cf62b18a6a843f1a8c29b40c58136087c2938d4b1a5a25bc4b98267018a351c36f8d490e7a344c27b85a527924e749ed805907ee340cb5084bb0b3e3dcc0dd81051a7e1724aa384b3095e578a062c21f0136149c1338d2d14d6158c0628d49241a1b846638df102822cc40e59079051b06d4bda40c5813634b42b191b5051a210c67887fd0189099e04d8d2d14d6158c13385831a92) (ReplayFast.packedGroup 6 0x17ca054c0e70151005e00b90f491e7005c479418d802e0632261c017098518de00b86368223005c0884635802e18d27b2c01720cd26ee00b89ba9e97005c87c4f43802e438a4a1c01712853cce00b900a9d53005c7a14767802e1d9a737c0172101358e00b97bc9893005c7b24b0d802e551a4ffc0172df1279600b8b0c9397005ca0c48c7802e231a31dc0170c75263600b953a92ff005c6b1496f802e54aa4b2c0172721255e00b8fd892a3005cae44941802e50c2499c0172d0124b600b977e923f005cbaf490d802e4c92482c01724d923f600b92d491f3005cb3848ef802e59d2460c017126522de00b949e9167005ca5848ad802e49ba451c017283d227600b8c48912f005c9ba488f802e4b92446c01723b5221e00b92e690ff005c901487b802e4772066c017019921de00b91bc8067005c01944f9802e13e2437c0172365218e40b880e909f3e941a0484da0da405a3cec333141d1c3e35194448d3f1984986464587d61b7c34e869f290e183a283d253273101b62b5806c8277086c89240738e3a47e4346406da4a657fa035c5a30bd901a6b1389be80cf19640f6405da84a04ac09781090f3d00961de978c8047092cb8540218206055a00bc073004a15ec0398025109e01ac03486450692005c443948d1eda0084011852f2135008e42780250c8a0d2400b8073291a3db409d806b22810086036806b226d005e09d884f004a19141a48021002e483436e805d026223f401189572a2a0484a8c405d804a04ec90686b500e6008400b812b2ad1008e09d884f004a19141a4802300d601a40338021002e141c2af813100ba428c49694f92025191609d91d1004904eeaf1802480e701cc0124023804a008c039d21100e504b6a3b96328047168c01140c18aca25ba02ec84f00d2019c55383bf2e9d009601288f9004a0172059c8d70d1501761bf88a2804b02cc012805d00e60d44a348025025a584a059c02500ba03040598021002e1c3c0399469026204ea276c30f106107ee88b8fb704b644fa0c3c25d213504f69df822a825b02cc06081e50b5e07eca9285592a1224b409e8021002e04b4460887f039640a209ec06b00d24e4c09e88ad11de213445b838329f504f61bf923110dd030e11d879c8047005c01186450451009642780c309c255542d180c309c201b403380250042005c01182290256581c224857f125a4efc48690a11d4e4ca2061c5a3027a01ac0338023002e08a406180b30602428a09ec13d109e13b4035806900ce19140c387070d621aac1a383b92145061e427813d030e218c14d9407116e22b2431c64500d6019c8514645802e008c9b0952c89db13b409e818710c6225c43d44ed818602cc0358067002e008c18082291f0504f609e88b3030f04f40c3888c854b15ac08f850c830f0a943228877109e223c44d8017004204ac0348067113a061c27690051e8e0efc0b2901e913b530c08e857f0b524eb4a5f897f12ca255c1f386cd112350f404d4187802e008409580b300d6019c2d18187014a19843838e6f04b63aa20c3c84f0042168c060806b00ce22744488187280e0a6c8514891802e213c010812b1f8a030c035806700463c6c13e889105512276427806b00d21c1c15886b10d564ac2448c3bf1121226e36197e291231cc412d8f32911f005c322802326c25f8c1174877909e01ac0348891067a0e5c43b888f0c8a225e011801726c201a40338021025608bc7bb8aa70cbe4d0a448c13d1119223e09e887b111b0dfc4a0487bab8a019c035884f00d2008400b833d077a0e5c0958f7710ed19164a88381123d13b6035806720563d1c12e902c832740ec7a5825b205904f63228069032615e42bf870f10f604f427689e490f7008400b85e30262241209ec559236215fc2bc8069027a13b60a090ae827b210c3aa883b0fb6172c0368069139621eca85813d09da42a4192888c827b04f485681a102e513b62e58021002e13b4096904e911b213c86d90b1077a456243dc06d00d601a4033908f22563e2c897813d02c213b624d84ec8e1f218c152c37f10dd064e44d960b112e064ca16889d0b5e5874a9f888e8327225c7ea8839236e210438e86cf00da01ac034888703260a944c690ab225a45fc19285330e1e2272152c84f0b5217cc25a89fe8327221c035806722ba263436285a92c5e22340c994ed1f05064e44b86cf109e030c059806905b60c041de8707032619841529099112221ec7e7846728794576427806b00d2019c8ae90ab077a4262b17c021002e04ac861489b9136582e00b806900ce2a9c010812aa14f1614914498da14e221c2ae887e91fb23f44e5960b1319546603595192079582e03580690042005c0a09097025654629e1c5a527853f86b6b90469f8f3d7c12c8f5c9e6b096c84647f19e6a3f840b48fc68b6f43447be825b21a914569318725251513b62db87f10f724c8420d84ed0a2954fe03680692a1a54fab03c06d00ce5c4aafdc6cb0cca238a38fc55d0e3d45ce2c390dca14f15ac2b289ca8a37146cb975099a14e01b40359099064a14bc89650a780d242c4853852f22e542c6036806b00d242c2af1c57d0b0a01ca858d0992161571603580671f0556be2708696ab1b17dcb4e55458cca1a2aa75c25f1f1d316eac694eb18b54d4e9a9810b281a06dca644b1996320dfc6304fbf8d76)))) (q (q (ReplayFast.packedGroup 6 0x4d9e22893668e770ae439d49df81aa277a4b6c2c912d91fbe15a87ee848b096c122496face625ba389c2c30e250056043801483fb0af40fe475face61d7a4c6d6731319250605f8940926759cc499575186de296aba4c1af112d5d0e7438b2314ba072c6754e8786f63a1c595543fa87e026aba0c37516094e4632e861ca64b4e4422e80c9026a4c92b9ec05908255ba694990811081452ebed914aad37084cb74568182c242f2b3dc5590be620da556ce0702822ab26c8cd1506e236425ebcbd72cf5327e5d38381193d53464db836a9b0b53446c28cf2a9a30dbca68540f976a2eec635c6671d691816302842507ea140c6354e418af239028dcc66723713d567f4969b2d29078e2dd934b1eaa078c22e44fb82b239d427d95689c8313f42dd940e9c133904704856b15792c86b408b2116055c4e2d38661091211fc050809f08ae24344c65711a3e22e82590c37316415c2e1bf8af0a8b70dfca2d53a386fe4e8aaa7d6951fd20b5caa756fd8ace157468d567186fe59c458256f99a46159453656df86fe2e82b6bc37f14595b1e1bf8b4aad87072c2ed56c186fe2d12b0fc37b168939563338e54a75f587c1bf93aead6b16a469f561988564d742ff96191fd15a7687a927316dd553e2538680aa2715d49db53fd880a5a42175c2b505d5149620380570a493f0eb27822e802f04ac01983f7002d38de7e193c290df10ac4374e199c32159c71b534383064e62862c183218a167435e8fe6a18b060c2cf417f805e006c49988ef04de05fc066486f90de3efe3588fbe90df1b8c7f396c904e221bc2ab81bd136e0da27acc4e526853cee2a884330aad1cc63988f591e764312719d54f078d383e7198e0ea77b39b485d844a9c4f389c2b58ada98ef4ef458a837518ed4ef61c0837316b94cb671385671c994a1e0c296de95cb4a1c572837d15cd4a1e1bf838117a143de02990f69b07360c9de5243a50e4ff269fc6e3085615d427a932d2de11906921864098e731cc69f951318a12e362b58b8cad030e041ba8c4eaceb0fac6d94fe98dc63fa2024d571009159c61be87cc8b8716ec2e15469a8d20aaab31d36d2a8d591e07282acac5f59ac9d3912f8b5e44ba9c9d391279124de49b93932791584e330933cac1f17fcb31503b8d8a40eab05c0e905f124de0c285a909ee07ac2cf85bd126d581e364870cab8331bc1b98d56aa772c64ae0953aabff2fbc1bf8aecabc70e041be8b20ab932f7c1be8bf8ab8b2fe41bf8af683c7078c2f854b1a8c652c2ab3c92d2ef1104601989652acd0ff61fe8410ab830df458c55598626502aaa3cc5d07022cba9b6c37d06fe2c5270ad36d1c2a15b4557553fa47a17cc27191deaa770e0459946f18de220ec3ed87932a5b583c190552b86fe0df457250b18c3e188c35c90b09287197c4a15505880a5422a61d55b29865412180c0c7016a0c02a61c6b30d761ae436197a50206055c06381bd298554961bf8bbea96352c41285519859203d41804bd586ce2f52961cbff06fe2bf2618c0b70196139a613cc31184d49be937861e882317fc20892c2aa2b0934340550b8cae4aea9e0c657278154262d29588a9f7372434c4de98ace15746f454f98172229a871cfa521c553b6a43971c995732ac1be8d44a99312c4b8e4cf584a2361c67a54c38c060944bd054b185920aaaa4fc6e50cf2093431f4e199c32158470650f781460a8487b5487af2e1a4aa3bd6a12c7d51a617c82aca8630e0c1dc937b2481506635d9418a2cf1aec8b354198d6650628b3d1670c3950b6bb495551d525ecaa0cc34328320d0219bc2c9066d507e26f84cd019950666219746a66f48040835111a2224cdc7024049a93a012422753c58aea43729decac30ace2aa29d6c97327914e6631a85a08d23129c34884e5031a0f1a992d32503d54e4e80e812aa72313dc2d293759ef204142cf534385f61a6a992c4ab09ee1694aac859e8b8f13f42e393bc97ab4c941b8837d17a94c965f6837317a14b9e05a96c2a5cb3c6c0c194c8a5af2c041bf8c02a5ab1b1427b86bea5871b1427c897ea4df08b4224526d89a213940665231a78a2142901c66324d547e61f391f0a3bb166438186bea3b7060c1b44e0fadfa383a613cc270ac230a2669c36f19a50e8e1d083a3019946f6380869aa36717240dd859e909f0c4c427518585564b24156517fae76497a1d3c659074d45ee0a8812aa03b407428f51798e0a1a528aed15d14c21594685515d8aba15ac5314ac1958245662ae8565156544be2288d02a25b0704066512b87ee00ca7b6c8771eda0332093c5b1024d130e0a884c2a24b16ec96551118aca157455442cd8dca0b2c1669110909f213c1b450f986260da47d283468497092cbb050f586f60dfc67650e382061cda86dccdd2e9143062d885610e4542c6382851c93ff13fc4ff4d619f725d946b0929b22d942b61bf809aa15715acbf350a98cc65d62850c65925ad170e27a85a90b8542661f385738ae643022e1d46d0ae6170a847c5bb258542063338072926f24dcb50506d911e39ba833c0e5078d413e40087f32da940ee27a89fea05b1c141584f979f2e25ca7fbc7ed05593fd60d8815a83c702e406481e29fe73fdc7fa846308c23fca7fad17908ce3fd27fbcff7230a11948bd500b81ce0c0a7ecd1e12b813f3e33080729f17028c03b4f6d83c2) (ReplayFast.packedGroup 6 0x10b47df4fb9a0d25a047dc51a3a346528c8aa4f2f8592536a0c4c1891e5d53aea91825b2a3941c6838816b02ca405aa6bc23b145127feae389ff00653d1e7a382591e913aa61e48ea907851cc6bc28f6e8313062412d8730867b3e9419e542da85a241a243c5ad090d50768c4917d08ce3fe294dd0e91f72059485e527585e60ee413b8366a24f4a6ca0e83c69f0f449c93a8f8704ba43fa893d12729d643ca7f0d4d704ba3f82a6bd03d02c2425a8f4c5e923d150b6a37942c88e711cca0854a38c9646b20f2c0b7018e07923d5c2970f555126a5188b0a7df12942f650d7a1ae010405650c98cce432299ec65d26794f768d6916d0d12469238dc6650e354e2e2d88c5ea65b5d1c1a15265af9a5a9a923c11f0bee1432910c4e125c651249c550ad9006205ca5996b12e29426627b822107aa167a7e5d415161a25fa76ec6cb0d924cb2752c3ff278535762dd934b09fa357243bc26f10ed377e35185168e1f1c3c37d4dcf89765a9caf589270d1e3e4415c81a1248d36fe2ae85069b77023404482ae9b0313d47e54d5f8bfa19d49104d5d9cda58aa3c0c3711b010afe9c0971526ee0afc3c04d5b9bbe15846ee4bfdadfa342c2b08d0c96e712a42234b69832257aa51bc37f16d1273645b97ae844313dca7b81ea83c7078c5b981e3044215ac6da8a37044215b40f18bfd1ab615cc1f385a92d6a4ecc93289cd06f62ed26add0ad17552ff60f18dbf2d6a16a42b98dcf27660f9c4e68dc6946f08842b281e32fc236ea320d0ad173d078e0f18641146d078e32082210ad6078cb5b8d5a83c708842b685650c82078c6ae8bfd1d663a926aecd5d1abe3ace2d493b283c708842b685650c8215640f18bfd1d4a15cc1f396b51af250f4b0f4ea586f62d0a5fec56517f9078e6ae8d5f0ae64c8c1fb81e297fb0ddc65f464192561904110856b1cfe3acc110856517fa3a9432f93dc9d4b1b3c377883b10063b742b983e729663a9276ec377255d2ff675982210aca2ff42d493b316d52ff675982210aca1b3c5b58bfd2b7d3ace110856d1db933be1bd95e89973579c5b64c1594c2159c5324bfda13250f25b9d7e1151d08865fe8221215a2dca5fec2212fc129ce32e83fb17f928de539837714b1088651b82212f1928de11095bb197108861108641a78a3052110c92b19de088451b865f0d9e1bb4420871d100e1bac1a9957b05ca5b2c1bd868d0cc63acca569511231a5f442198640a4e70ddc5734eb386ee2cba677c92b044228dc36786ed1082201c93986cf0dda2104403883b0fb657fcb658cef025e1bac1a9961920a22daca6b8eb2a4e757fcb65823d19dd3a262ff8e8884430884af051b986f25f3a86ecac509762a7251bca372d3933a61bd9272946f1b3c67493c5146d33a61108ce906ee4fbc8dc95fc99d358e436786ed1076200c45890dd0fb63a842fc86eb06a65544759812f19ce33a408f8579209928de376883b100628dab1cc6cf0dda4374aedc83b100652cc1f38786946f5e5451b5379855e58e415850dd8dd60d4c9bc86cf0dda20ec40190dd2f2a4f161bb964aa1bb1bac1a9937903ce1b3c376883b100643749e283772e854f1609781e72b7e5de42fc95512bda072c673811f2045437686e969d0dd60d4c0f386cf0dda20ec40194b306ee0f9c74393c52bb54de60f38a3d21bd43760f386eb0d9e1bb441d880306a656fcaff85f92aa252ccbbc83e7039643742ba937916d55e5654695ed14b95de66de95ed19d5570eae18e7eaaf70ddc628c37b15cd305650e837f14b9088660a93c1182a24ac375835303ce437c51e918d044255ec62883771d0d55eea9096190b0d314637583532af22514677422184fe5a4cbb382530c164634b4891072262110421e8fa704424622175c25d05d5305660a8c511d4b0ddc752532986fe19f28b9c37d14a1314660a86eb06a631448b986eb0d9e0ddcbbc837b1cfe141c59285792af64ca2bbcc35303ce5d0e74390dea2e71b3c376883b100652cc1f3857306ee079c74393c498a31b3c376883b100622c460a974318a20dec33e4c518d9e1bb441d880311620ddc109837b18a22ca40a08a1698a31bac1a9917306f639fc628850726522c928b9c1e71d0e45caba1c6cf0dda20ec40194b307ce1b141bb95db0b52257c49555dbabb6592e1bd8a16abb73a1c957937981824a4608b93c298a3196c761973b2ef20aaa60ac6cf0dda20ec40186eb06a656fc4588c1518a204bc7508b2314ba339c7c0c11f20a1314636786ed1076200c62895bf1162196c7a881e71d422c8c52e8ceb199f072c9e24c158d9e1bb441d8b6b0fb6200c4588ccf182a3ace5918a5d1f02339a667c6cf0dda20ec4018c510cb63d4436786ed1076200c4588ea116465d0c67583752522333c2d793789d430dfc7594c51ac9622c460bcea1183608646284c1584360c7c60a95db182d5e361bd8377163d5e263339701294a59ac48ac9150d1549961bd8bbc9c0749947018aaeaeff1994b534dd1a8163742adfd5bf19d95de60ac815b281a283c086802d018e5e72bb5c37d0f1133be677837f16e12dae674837f16d55d9668e975f86fe2e6abacc37f1a01578e8568bb482ff009c0bf42cd85920b32322c5670c893a363588e8c98bf1b4462f400381ae000a738c3732bc5008e303802280cf136c0334941817225021afc35f1ce1)) (q (ReplayFast.packedGroup 6 0x73604d96930cae1384b4881cd0d260f9c2bc866323e2347c8068bf491f723ec05981e3130a1b3c376837f1082201cb4987752d224dbc689837d2aee54ac9b68d5f163926162b387752d224dbc68993a291f74f0405948a58ab20736b49865709c21dd495995d70d0a1384a6440b381665b1c1f080b3039a582468a41cd8166073438fc6c32fc654ea0e6c0b3039a0dfc04d8bff1a5e159ca9d91b10cbe210440395112df5073636780b3178a2bf437788412a76201cbe381c5977e357c5e640b3816607140e6837f11365e520e6cb1f113659c20e2c0b307c20714bcf8cbc838b0714059837f1982026c58c8cbb0ace1bcc420871d1076205c32f81cd130a544466241c581662d2459e8b430ace12ec3798b191082197c38e95452a222d1a059c0b306fe078c0e28afb05722c020e2c0b306fe0714361837d0e3e5f8c58b471f81661b3c377837f1082201c0f196cb05722f0c0f182b901660df41bf85ff22e22c7215cc6eb0cce071e1a88968838b1b3c05981c506fe0f843778841100e2e4cac897c72505071605986cf0dde0dfc4208807038a2bbc5c1837d2d962c2cbe38b80838b02cc36786ef06fe0c2441c879b1ef6210c3fe88410e3a078c1d781c5114a5e142b396a7236a57ac4938dcf093e0ae406e81c72ed5071605986cf0dde20ec1bf830910721e6c7bd88430ffa210438e88070fb6078c1d7837d038a0f9c47d96cb0e3e17fca889171052a5e3458848fb9756237cbc6471f97522364bc641c58d9e1bbc1bf88410e3a201cb4b81c517562ef42b384bb2d3e2f220e2d6cb17521c6cb5340b38d9e1bbc420871d013602cc0e28b2516565a3459b41c58136078c1d786cf0dde5ed405981c51826210438e83810e3e0f9cb4b8d2b1a025a346a2471f8136304c38f88fb039a314c680961919f523ee04d96c921a2586468d41cd90861ff441d87db0ace2da4ad841c58136210c3fe88410e3a23dc47d8ae72f0a2fc41c085672d4e46d4af586690cd607340e287888167026c0f196990166304cbde9697165d5ef636183812d2e5ef2be3c65f2a215a660f197b5013602cc6099699165e544432f8b0324b62cdab4cc3e70e3e0e04be395110e0a197c62b85791fd25a5416b96990d015f1e36197bdafc63172059c6cf0dde20e48db88410e3a0ebc47b88fb15ce0e0460193df2d465acc3338391072602cabdac3e101362fcca2d8c130cbe544468856c7ad8e3322bcfc37f167d5e561c08c4caf1b159ca8b8dce9b130dc46c4577f8ad65d0652d8375142d2ce61bf8371167142c65738bed86ea2fb21f0c40507c2156485843e1880a53d41f056fb9a82357c6a750d19a5e304c6954bfb97e22ffc04d977f17f50f86ba0840527fa2c64572969703c61bac1f0835121a21df258cd6710f9b1f3462643e185b61b3c37688410e3a5becbc6837d16321a3c25d83e0af1b026ca9d8c132a8d5e16bbc8bf6970b0dfc5c24bad86fe2eb27c1c3511f055e0e1bf8aeeaef30dfc57a574386a25bcaba0c4050afe42c2b64d6c916555c8650a856b28b7516c2344a15adfa0dfc1be8a14adfb291c1c08a16adf75b24588837d16555b261c0837f18b15af63a9809aad6f0e041bf809b130a3172b58c38106fe314ab54c37f18c95a6625384b30bd55a160dd80ccad031b8c4a855bb8ace56eab2ed7b9113a1a6213ecdc302f602dc13e564baa9e5a62b1ccc1318e158aea3196a8ac53510c1dc8366854b0a942b5869d0a0d56862b1965ca67f0fac64b42e3816a5af216fc2df05c5290e61b8a430ad230ba85ac8fd0911082e1058965017a09422a7c08d011238d4851854e9f37195c9704f8da4ba4bac1564e13af7655c42f9404f809e475c85a4d998b0e5c72641d0f11f1a09647cd42df85be375c16f8c829b27413c4584c11a3c24cfa607cd991b26156c6cb4c0dab020f1a605cc111816303c60688270ace20f4a5e4de39c2612ec6f155438e3a1ff46e7528395e22e44b658b3e971b4a0c2b68b8c95ef2bdc57a8af10c8a2bba872d54306e65d02641c2e119050b4632d80b705e20b44a3482ad08f61a5a431d4a110c65b2a609cfd52b425b2a608cc13181a3044607977f1811387e275855b21c906c6507815b036225aa6f7cdef1be9286e50d8e1eac3f1f643cd832aabff2f9caf4c38115fd4346ac0825505aa579a7c4d0d1211205947c44dcb9c8e2ee40e78dca984f309c61b8c330ab630ba0f4c1e91cdd37be2ad8dee91c70b8447155e783ca0f1aaefd721114d4dd69ba845d2d42032409a859aaba70f9c4f655cb82f65bec05c95e6867b0cf41b4531b811e02c426b91f4a477551491d962096e72dcc23f4a939f2216cc39141c983922a4c0e98bae96ef4c6c33a978310a12a4e54981c916ed56ae32c84d712330ffc48c5019a0321a32838c3eb2c525112704c3672d920eaa570ce0915c12b2e5658a2e8e6341c43988f56aa4f1a1434b4a7f936e5efc0f540c594f229dc53f8a7514fa031453d4e2b9c56574caef4683816e02e43414e2b9c5e56ac7154dc3aa4e0aaa239c59b0b421c1423995cb2f3d07260e581c91b852b2e56581cf152537e630a93f907d637e2af3c42f088d571e6578381178d32ce6598381179556ee2b58acc9cab199472a557bad0a166a890c283224155467d390df02ca42ba94bc6b70d7a4a5aa8ecd790ddd53de1448c88a947) (q (ReplayFast.packedGroup 6 0x484a27dc4fb15c92f6e949883b100657245ec837d17e62fc4a7f809a97b3200c5ec8bd117b61c3e1f5870e8df71a8c37d44fba01a13ec375904706a24ba42d48e150afe384c7ef837d1c21411e27d80a92dc1403627d80a92dc2385480696ef07d65c1a806c0a92dc2385497486150fea2104377837d2b153856b548b1c89f70cf470a84fb0d9202a47fecc5b1bf70df47bd44fba52620ec0548c5b0afe2854375835101525ad427d8dfb210a44142b28163296a315a6fdc129043637ea70ac0a91c29212e215857910953e961f586149c2b4a4c41d88030d923b749098e152d62516cb9085069dbb4a4c41d880318b60df4a49838128b60fac5924e158cfa557430a433d95ca02a470a8d792526210440380a918b60cf476e8f7ba42e026a19ed2931076200c10d819511620cf276ecc5d189a357c04d4e15adc24ba40ca8caa9c232cdc0498d089bf739a462b4dd987ce52fa6e9c0a918b537461a883c297772eec1bf8d3c99533bac77a825b1d05302e52583810cf902ce00e8252815302ccbe380a897f7220c27b897e815302a44954bcd9ba637446ec4ba982a25e9204cc0d501312da69f785f296630dbc6724b2189ee16949e49155273a4074585812a84fb014413e47cda52620ec41c959316a25abc9d740b3816602a4afe40b3816602a43e64b0b8b4a2ad60c29098902316bc40847cda52620ec41c8817236e564cafe8b512ab24eba3c3c37f1751188627b93c3269255ea19ec37d195102a6059833d072e02a42ff9171160d02a6054840529ea1e1a054c33d0c420ef416d80b3072e02a43e68bcd16622ad23e6c33d0c420ee40598397073a195c3e682f72c462da255ac6ed10821c745b0927b2b3a1a3446591b51bf51e1e05991e906791886059833d072e2c1c32f82ab2e96180c8b8433d8f0e1014059833d29ea4034583433d8f0e1014a7a8787080a4ff4054833d01660c04b378b07062658a49ce80310aea3dea19ec787080a5a5c05480b3156a188419e4ab58f0e101405486c3160e197c15597af0d721accaf397928c431014b4b83131e3658ac9ce85751f4a0d1c35a86b30c421c141e3852323ce06bc7d18f7a8f0f02a437587870ab22ad4b4991b1106d2ad605487871c221bac5c680b3156a3854585833d06ea0dfc93d8c0b03ee338a585c0a90ab202ccb908b0b05b6411c5e64b0b9dba1bbc420871d1076205c32f8e151c220aac134967f17f52ad63c387cd1a265c823c3c0b30d862c843c38b0b15690cf6189940728c62484373833c96170b6c05486f310821c745fd80b31616197c7fe8f7f280e3c6c1388185116e188a823c65f0d860c4c7bf94071e3658ac1388707030a060c2c488b7125a188435992e5084e4b2a55ac3c3016602a43c38b0b0cbe0aaca31948105621bac55a85870dce45c435d834702a2054c4b2809d25112fee04d837f178a2f245d58bbd213e2e0a585c6f31076205c58394072a7655dc134967f2cc52ad605487870de6210438e883b102e2ad432f82b105564d6c13494631f0e5e145fd837f15fa2becb3f8af8956b02a40598b0706263c6cb158ae51f0e2ad41e34787815202cc361865722921f34bb387870d76344c583927516153ff6ace8b61236a1a34b808dfa9edb19b45e447878cae4524bb38cf52f4102a605485590f0e10149ce4b218bfe45c45904bcda4f62d84b5995fb1c4d2da609790771ff91e1e44d9721015302a4202878681531b0cbf180a896631b2436582c7abee3512054c2c7166202a2163c0b30cae4524aeb91ff280e2c1a054cb69015202cc5e68b071efe501c163966f0602168c7b64bcd8cae4524aeb91ff17992da636197e316d13ff6525905096d33e6c7fe8b318af202cc3618b69166254eca2d9577160e28543799407107621041348c9d0fb6205c38e966528f648cc5ce96b71bd93ff636197e3016647a47cd812f208e5a5ca4e916d223241a47fe828f1495411e0598323160e0f0c1e386f30626501cb1581c32f76210c1348755025e54ecabb8a15193a59947e29047206e40f40bb80d3048947a61cb8b06a3635a54b2593d326a247528aad39327924e741ea9324a1a316a478d84f72ad24074b1e500d86260e5ca998f830d6647227c1c313072e501c8fd833c9ef7172422e8d02979b04bc8aa91191ffa41a41448a4a96d317fc590cb69160f2c1c59044cb862a132a216c9ff00661af42168556978740e4824825f1ead2da63728313072e501c78d91fb29722d0e9a9928496331724bae84b30d2d2c2e1cb8f1b078e06bc8f481e523ce549a47dc3972e952296a0c861c87c354a4b4641cdaf563162059c0b307c20734bb381e31616344c9ad88fb2d26078c4528af091f70dfc47d48a585ee2292585c3e1039a516a47dc0b307c20734bb381e317e623eca2d47cd8eea4dbcb4841cd8f9a073405996932ece094c0f186eb16160bdc689935b06fe3e0c5744b0b8f9a0734b3847cd839a02cc5f5976703c61f3447dcd1326b60bdcb4988a584a61bac7c141cd91f6026c36781e301665a4cbb38253039a22943768839236e2104403883b22921dd4b4886bb26de344c5858b2f15ce357c59b4b0b8136205c1c095471642502c63248a5ad26159c5958cfd17ee34ac3ba969104764dbc6898fe5012631620e6c8fb0d9e02cc0f188a50dda20ec42087db100e07324c2d35b1f05) (ReplayFast.packedGroup 6 0x79c1aa8cce97d305e4ac995fd0d9250f41f383eb0ae639fa5edca5d0ada33aa5dac3eb0a2d2e9e2ac93b696572cac2b68a16973319b4a664b8982f2078a5b2c7352e812d6e593864516492bf6533837f144d2bde5d3837f1a512a0e36f959693b7198cbb4498babe214aca2b493798ae0e0459442a5854a539a48ac21d120f024c7f141cd98ea0732480c5a5213108862d282208997181c26548c59fa61bda3c1c40b298504460458110892f02c4ab341a7834e125a263c0df098d1d4e05d934280bb014402e46fb8b5e4c720cdc3151e6503460cd80d08a3316947cb93c883d706bc0f544fb89ee169449b433d86fe077e1b88aea82f30cf40ef81790a3202a4af7821b06fe2ec45e485f92a7215b4518433d867a077c0bc84fb0a32086c1bf8bc90bf248b48e381170d9a51b45d244fb867a077c27d81788a330dfc58044fb97120dfc5cc806d14610cf60ef8179015257ba15cc37f06e22d920efc2b903be4a4c41d880302f20cf413f83af0ea614641bf870f09f62e0caf6890089f70dfc94988410e3a13ec37d47538572077c94988410e3a05e4054837f17d22dfa37dd7852d1a2bea28cd2931076200c054837f15ee086c458861517260fac5c142b983be05e419e80a90dd634b4689851906a20ae415297b70f062a0a15cc26f0571146648397b323ce039445942b9872e3c6c4b591e72e91077e949883b100605e419e827f075e02a40ef82b90df60a94462890106e2086c4588d8c8573077c949883b100605e419e827f075e02a428c82b9118a240410d88b10ea524069498839236e210438e86c91846308448088ff27be5accb7b86671229231694988410e3a20ec40b86c906fe1c3c462898b15f51c3e3648afd2b722f1215cc9db057114660ef92931076200c0bc85190e1e5e0c10d88b1253a52d2387c17903be1464949883b10060dfc3268af12bda2e4a326c8030e1d14660548d350152531c94988410e3a20ec40b87db06fe289c5c78bb70ad6146428986a30c9a2ed237dc2a50df62a0e1b8837f16a51bee949883b10060dfc1b88b5515d61f1c1f586fa89a7086cbbe42b986fe2ed415c8bb683bf05e419e865b1a5a344c0ef84d316b63d443648a831b1215ac09083710de2086c6044b5b89a60cf40bc8d2d1a26077c32d8f510f072d54036873586fe1cd2269c33d02f234b468981df01520a961b8837f16b5077e17b865b0dd609bc0ef8351072e3c6c4b581af112e168c4a6895f0b7a1abc2cc41df920e5ecc0ef88970706134c3c191ba82f305e40548d3d1a120cf459b82a51a6629c42b681cb0de6210442187fd2bd6176c6a784b50136196c17b93870cc62342152c1791a122cdc054809b130a34f459b8a71054a34644ed8a710dd6562c6668351287a0f9c2b98d27297e15fc73a8e68930b0dd467145659fce1722283ca2b0aca2e7a0bcc1790a0e0cf24a5c3510791141e94988430ffa20e48db88410e3a20ec40b88030d9209fc2838985013622c45ed8c5317e2252c5928cfd1a0a08541ba96f703ae5acc7408c5898a7200c04d94b307ce17e440b864d1a5e2ccc2d2958914da56846914bdba5262f6c4204a9399b60dd459749858a0e4a4c42187fd10821c7441d8817100609fc04d88b118a626146828bf112962c9467c8cfd2dee075cb598375042a159c5498c598b6a0b9c3c24c5397b6026a4c2d4ff130a5a346864bdb8cb60bdc9bd88d0930b34bc3228d148a0f141c4c2809a8c9b199c3264985abb64a4a283cbdb252620ec40b880318b2141ca0382690136075c6294507930a1b24aca977f0a0d31665ed92931076200c04d82b918a73414a7f8d1497b70bdc32d92931082026c46886632b5d2616592837519a11d6e17b94ca82f30cf44c28179015233fc94988410e3a2cb43ad8bdb1a511d6e3629293107246dc41d88170b52026c1ba8cd9280e257c134962f1a7105e60548b2d252620ec40b875b02f20dd466c4179965a343c364940704d2026c0bc8d3920021a8c8558a6682f33c6c0bc83971a2625ac04881c3298e065a5f4cba7176e5a345da4bdbaf6e34e45ecd68d0135261619e80a90dd6261469c82b9013526165fc82f71a5a344c80a8984867b0cf436f833d2b2d2e261bf8b888dbf0df41bf8b1c867b374c36f833d15ca13ee10d84fb25252316401821b296a185408b8dd8867b1b7c19e8dd317b24a4c41d8803118a2b925eccbd92526210c3fe8c59160e3c6c5238c690aea06149d64bd9960e276e2bf90d08dbf374c05486df06fa4a4c41d880317b6086c45894b50c2a324c1f589da8dbf1b7c949883b10062f6c462c8c501351b7e3648c5318aa141c2b58a46867b2b9405486df18b60cf49748bd906fa562c7bd4bd998e2319436786ef09f713ec41d433d81520cf43648ffc89f752d45ec977c867b02a419e84fb0dbe2fa462d4c61843631825f4cbe92526210c3fe86eb06a228542d28d3f1c2a31a658195a118ad2fa6949883b0f26200c61a8c5918d21854b198bd987ce4a4236fc4fb01521b7c5f492932b9220ec5ec837d17e22fdc3228bf28dbf13ec05486df2dc2322cb7797070c8a5752645cca31916191464a46df815213ec3648e111bf61b7a642c2e123691b7e05492931076200c36486eb06a21b7c6428c531492086c09094b48dbf1b7c62a8e158436441a36fc6df07d630d430a4e119dba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57c22ddc3eb218e084caaa97691a5a344c25a866304d20244b6a93a108dd14d6358836c891b0faca45441789d61b442d8855b1d6a2e24b81885110a6215c3ed87e90ffa4fdc29a85d7008a20bc20b848c8a97156c2d884eb10e9151e3618cda8a8717dc31845418ab201ac283855900d61bac1bf8b8c80d716ec03542a78a86152c8f041ab8a8e15048f0417da0f60a9c2ee4015802a1d640be40118e921ed4299849b002206aa66cc15902b6006c05a91d4990733646e98dd704b2320c2978f5e9baf3e142978f5c9ba743c412f825d20fd12060b7848102d2401a181c0c70605331eba790031ba6331c0b68f5a9ba7400c7a08f449b7f445c8b58259227d30a62af85631851336666c852f21063cd47b14d898a663eda181c0b50605356e80a90a29a7f032c9694d35a9ae2862677ccef1f51343688e8fbb04b6450a677cf4f02de058c7b34cebac863ee40b1816f1edd33a680a95810551338607883028a43561c2904cdb8cba46fa66ccc8321f9333e02f80651f4132e618b92049927102c7e0474189661d02645ce0310d219b4b324c75811e31c6046956b1409132e13884ca91d310241fc88e9116d31a64828f6498c31b0c35c860117531b9c4828ba9006523a60a8838f1e86094227cc6b911d213e262cd64728d1314e2d3869e871f1b9c1c74115862e0452611d3fd1a4244e495f4c17820a3c6a60ac6ed10821c7491d4c098cea026a5f4c4f70d8a593cb30440f8b6217549f595f087f70fec207890497c74fdc90e95a09467026c10d8a3297b72f6c6308be497b7086410e8bfe9467026c10e8be292eb25d4519821b148d185633a86152812364a135d3f90cda09ac9f0880110060b048db88252be21a2c34685b511ad2f26b2286e71f050e3e18b976e83d70a340f5438d871a0e3c46b4b99ab3e24225b1d3cd19c20dfc5b14b89a4623ad25afc4eb0dae52225add27f12112cf66eb83771a99280669895351a2d26ee7308fff22ae0a148b749858b4a26124c5d45d1b8526268679112930b13dcabd4975843a5b3a4aacde91ab523861898fca91bf182c60b48dbab9a026a08ac501022913fe27f803291a3100cb8947cd818e0324342477f901e21444c5470f8f3e4734bd8468f887a4632320d5bb2d1118ce9ee91a32d06393a289c4d91375141e60a856b0ada343226cc0312b6d132642187fd10821c7441d87c92706373a15cc22b02f101ce03981e282eb13542d583ff271215fc4f694bf0be61644934807681830ae40ba40738a0e18cc1f680c10a0e2a0c33085130bf2562c4c491c70dde50f4109884107ce1c742798d4f00e619946a286610c0a5c4c25a84d909921a3c48682db131a0284158463381820dfc5a785f90d9e182c96091c68a27144c06082b88a2703040ba450781360304aec42bf86fe2d3a0bac985166d03063bf83ed2c260fb494988410efe030441d88031162141c279835702ea1b24a1e80470cc2420413f88170fb619041bf8d2f1a2a0fa42d38d150ace25d45368e030c66144c2d784e909de0afc2cc4641a52603043bf83ed0b5619843838841210213cc37587cc89e31984278884082eb0304949877f10820fb4330908109e605d2283c77f252621041f68661018242045b083ed09e71984278c2f711a2198c26b938682eb1c3c599413384de0332060c09b06fe026c4aa8bc524f619041f68b4917560c2446f929310861d5441c87e50f361b2446d932307fe2e7c28393c3145616c40a08117018247f40ba832b245a074427984f10265236e9498839236e1b245d58e8116920c2447088df11b61dfc42187fd10821c7440383ed1726159c13383e707de0fa457d8b9925f652bc5de85fb0236181438b9713096a1a3c345914b0bb51906949883b0efe026c1f686610b561c1cb098b9314564a740978a010ad63adc2bc864092ab23841f6877f0cc225545d5927b229a2e4c2b3826707ce135c732971292ab1dfc1f686610b56136c8e193870cc623744aa85af16be58fc2cc477f967a4a4c41c91b710821c7441d881710061b241d78b0706ae2d6cabb85f9116254ec33396f72d664f7c800868b01c206b40f984910efe1e14af6891c96b72cf4949883b10061b241be809b0bf222c490b8bff0d92199ca194b3d87da1964949883b0b4e55dc26b920321592556949883b07da25548568b48965746ec1c183512f651f361a8812f1c063ab23e2c5b1124d18569fc907910010fb630a83ed0f8a1b3c1828213238e0dfc2fc8b828f8b0dfc59e43ed87da0dfc30ac3050426562ca1f43ed87da0c141098b4f0d9e471c2fc8bc88ac3084ca1f43ed8d920c141099293238e20ec2fc88030f26026c5a486152c6619341f3811727862e4a182c305015233a40bc80a92b7e0c160bc830516cd0afe22882be84fb09f49bc4305971205e45a8831307da0ddc1bd95930ac22ca43668c0918460c14677456182f20fb41bb837b17122fa46778b5b2bfa1b242ba84f506ee0decac98b51062650f437787cd07ce210c97995130eaa2cac9e28e87026e5b621f6cb8902f22d441898bdb16d61b346049593184632e4182c5612a9a1bb41f695fd107246dc41d88170ac216c494795b30f8a0e0c18293769847302473f8b5109f715fc27d4c098d9a36fa5edc17917122fa4afe8b51062632e43228e7f239217d437586c9238e3a8452e8b2317b6) (ReplayFast.packedGroup 6 0x109c2e28556829f0244b48969322921024a1d80a9242228444b281511b92542a085d43b0152484416f8be701225a44085843d2aaa5cb2085d211287602a4048806b2d225a4c32b840904660b7c5f39149122e259417f8431217613946e484d12c2e053c085889d26064f948c042ff889a109c95d423389c215e411942dfa87602a490895e88467575c9a292ba81234844a1d80a904660244aff4233a42250ec05482df0d8608cc37196952d2e4f4c2ff8fe905ae0fe427e8298855f40bc822825f1e990a664bf94da846750ec05492111cc201ac119867b035508cea1d80a92422024403582ff2cde1554ada91fb2b02501c63d41aba2de3ef412f911e81234844a1d80a900d64d74a7a91710cbe0f9c20485ff178252c40d58dc3012209a414c90a3188a311c612967f103a1f3c236846f08a212ec9a58c368357197c9ae91710bfe52c405485f523020abc16d82690356311c6228bc10cca560c32741ab9cc219ecada406ba42201aca1d80a9035608cc16fc08d01120a0c32f82ae8507022404694671c6a24ea119c28305be10248eb8441086a484436197a301da0d441aa86e709860f1c119919e85bf01aca1d94f5242202a44e04283835601aca1d80a924220a0c16f861f2d2e53d43018d872aae5d1c1e18fc085bf0a0c92e81ab00d650ec0549211087e102422097a301da03ac8c091fb088a1c141e485f305be456c87d914729ee3faa222c61d2a22310c6308252850749740d5806b287602a49088fe905064754bd186230e0a4ecc0258ab120a10a0e5e080b7017203bc076867f0efa4a7c61284351cda3fca0d5c06b287602a490886c32d224524b4993fd086a102422086b90d6654340d589652ee2040c313835123aa03b4558877d1f36290c82641ab80d6195c0138fba80d701347d6806b009a06ac3ba91d4801b1bec0069682835701ac0d580ed0e8d06ae0358541009a2594a78843f128606ac99593ce835701ac32b8541009a3f5c4b294f1087e1a4a058c34d1ab245da035c541009a4754058896500d6186c38293b3128602dc9c28f43045a3fa405c867f01de4bb4975925d24221b0c14184450be6108c73680330356247cb9085f0850723ec2a0804d23aa02c44b2806b0c361c149d98943016e4e141168fe9017219fc07792eb24ba10eca138282923f39848d489bb19110a0e2938fd30506322c82f862b207d0a0e8cb91a11ffe45bc8ab82831afd23ee2a0804d23aa02c44b28943045a3fa4b31406b8a8201348ea80b112ca03bc97692eb045a3fa490886c3086a10141fc84410d0623ec0358bc091f7475434180b1253e247c1a84541845a3fa402692110d8623ec21a84411f96130c2a08bbf23aa0d4c341929e977f013421a84410986078c5e045418d86013447d84350882130c90892eb25da252a035c06b0a824f747258bbf15b2072c87444c3804e00b42614fd3a27a46a431591988e9f1d3c8c84fcb91f61864bd44d679ab2436261fc66d0cce30fa47dc22d11f60e3c0178fe9009a484492e91d5017203bc89c865f2f32117402691d525d64bb411680ef079249740f18bc122623fcc612823b1acd3f0673082df22c123ee0178027045a013490886330dce0544482834724ba4bac1aa802d11f655d489c4633a4220d422f8c5f10c653eee311861d08125e8c058896496a72c941b88b529f730d8cba54fb7891e119c04b4fb38e4a34da7d7cd37019e4cba500cbfd140139ae25980cc8edb01dc982876c821304bc09581090a39146e081851a812f0354b9a80968bcf179c7354faba5524d1a75dcebb0e0d3ea6a0f95489f4318fc32184b12b1d01d60b5807494732bc45f9811d14713e5e81c8f5704b640fa6a1cc0106fe2bfa64ece031562599464e92a0868b24141a24bc19782350a7c2c26f05593c9e9ef88550e3a3c9c917901921913e0e93695549bbf184c3f08dde9efb202c18497ca94fb29f45698ad12cfa2b527bdd4c700e62ac21c2cd5900e60e1275cd6151d713da689d916904ba3eca7b3c37f1771320e6418f869ec716c4a818eb494eb29ec53a84bb15013d765518ae309762b327adc4a522593d462bd858527e61354aef4f4f8abe156c5324f458d9656342c54007803a15ba002c49d0c56001ca708013000a523c20e4f4392ca556a652cc8b156221a4b338e0298c718ec25985ee9877118c7fc41dd84563bac0ecc1dd18760764b2c8c62987730ec0ec8ca4938327047ee4f418056528c4ff44118d86104279ad4ad1e6710cc45e4edd842605e2186c38b06193a86189962b21f10e36b0e866d0d1646ec1c696669cff1a943e34e69a72202a2727c52b0a6642f270ac227131938462ca963e9bf7089c112803290b30d2c370835488e711cc2c793be88e7195c239861d10b211ce32b96250d725a8423948599bf6195c42c962529e2016caaa88ef160d37ee32b962529e2016c4778b509bdf28945118a311712288242cc65710b137966f78de495db49cc5764de9a2ca3ebc12e91369bb33eac2968f689ba744cc296909290b3504485d885899b731644b54c9181ca0be263fce6d29e21804a08844893d711844f583cf2735306e15a82592a6d237e46f8c1b19da085c63f4b8d8afa3362497cc91125e343a5adc05b00aa4de2470cf7f11c1144ea0d851290eb022404784848eb3521c224463182ce05a47be45dd96b6)) (q (ReplayFast.packedGroup 6 0xe8c48681e32c190f261ec86590b4e165422b83df0e0e1ac4b9d8fe706d20db4451809f09be0f221efc3d908b2115c2ca808f0cb200b400d831b12de3f9c1b688a3113a027c15885a7277e55f21ecd63f0b4e196495143c98cb20ab415896ed04e2231a1d0c6671e4d0d1621586e30aae554c94b86b913fd0cde2b185b127fd0bfe6b484bb1af90b7ea4b881e84cf047c08e8cbc832b099c0ca871f1a5d06566a782df19be065468a85670de620e48db8841100e20ec40b8bff01360cdc6a08267032a34542b3953b0de620ec3ed865f295a0f9c17f4337a816357c1898cc885ff380cad842df86ae2d8215dc5a7272a099a136c5a7261d099e1338d23032a34542ae953110761f6c53694951665099e1368d410b16099c41d42a78b5e17aa133c1951a2a34e41338d2f04da35042fb8803288a34142d58d4f09aa026c46d90ad0cc254ea136c2671a5e34e42158579224a01ca133c2671a8234e4039858b107246dc41d881701362d84189940b1a9d099eaf081951a2a34e44bd80730c8a341413383e7085654ec5b0940704de18142e388fd2e25099e0ca8d150ace099c69c419592f61b1413682a71a5e0c1410982bb1a720fb40ca95e11a822d843728313280e1364abe809b040200cc2fc8fef1396015ca9c8ba71a450aeea9d82a7047a35042c588430ffa2ccc697950514da348cad08d4e854f0a9cb7c82bb1a7215cc1f38d4f0d92224215dceb32df20a9e13682a701520aec16f964f0b521b142ff8bfb2a0248fa16fcd4f244e20e48db883b102e350416f8d03286a026a16fc4511676026a15dccc904da0a9c05485a90d8a1bac2e18d230e0e18649ce8a7f14da05041a890ae854f34e40398d39054e33cc6a784f7057617d42fb8d410dca4b5418997248577574cac242a79a9e1b2469c826d02f25a6c04d426d8b5a1b148e9953a8493199ca9e424780a258f2120c09b242e28d210ad5a31469040698b86dd291a4844530920d14ca298c1f585591711005652e975103c6297404d82412d26299c3758355220e17e453892931076205c41c91b702aa198c01186c9287a28d410a886d048e0e0c1d089ad0b5e11ac8c3956b1f72432c9b3801509d2040438c42478626198c011887314e21b948bb8921109e538c1a08709049a352c0db918f0ebe152429d926d11710556b0381550c9e0e0c52d82692809090604d82130482299c2fc8ec514e1090637583551e2628d40f186e514ba21cc2ff965500b629c4949884110721de48db82410cc6581c0aa838314b62484427831303fe27fa120d6550bfe084c372863d0c7e08d413082db08621a62119d3cf25d6195ca78933907be1d62105c0d904da00ec1ec4203af3618ac12487bc834f30fc6204155870e46ea0a7d0d31ee905364db8df12d7e166a07dc0fb04560d5488340fb9902237c07d82e517ad03ee6158c8124363a54b598a3280d72fd410c8c5680a729445338217147d00de2d58304804b161c41b8f28802700dc0a69131064601ac7d3802500263fe40d3914e806f01ac0a6810b01f60e3c37386c300a625944a1923f045224148f083430a721514226853f0895004e012806b1f4e05347f4810b01f644c4191860b04024adc4748ff922fa00dc45587ab138a1c94393915f230e498c3c882b5048e090400983f308be31fc736956d0e9d00960a6810b00d65ccc3d5820b02a6053403597331f4e3fa408580fb2262018c1c786c3229e021415d814f0d0e358c7a5815518460b2c012942724da0a8486f905123123fe4a20816b031e131c7d7918f283a0a9c474414f84160534035973301f61b9c08586c3029e0074018820504064d748f083450a7259bc2a282cb266203d4226414f81f605341c78fe90216053c1138c611285053e0a68fe9226201ac7d3825d0216484411480571a42053a105c14d226201ac7d3825d1fd2042c07d838f0dce4844a2983431286358c18a819b04521c1402b93b3029f329482840fb829a44c4191806b0a4e022c046807f0112023c7fc8fa7229e461c86580cf0576053c10590af2322068c07d8498834f4924455414f80d605347f4814f226202348a782bb1f4e02247fc80cf0116432c047918700c64844293820b0e9e31d4ab5853d0a92224c8c6918f0ada069a105c0bf017a05347f48684829f023c8c380891ff202fc046891113fa5cccab5855526b2270c2319188829b042c035852703fe053c312842b1eaa0c8c667820b01160234044808f1ff23e9c8a791872306432c0679135092a1eec3dc91e5029a42bc19d9177034b0694bc7420b8d86053c2ff810b03fe3d540359731085622dcb2a954f0891053e085957928b202f40ff88e928c620a4a30814f0c36197c1e1965118e5053e085957928b202f40ff946328c231840298057044e348482894991495042e03580912d224524b4986570812042c119814f2de622940a8820a829f08cc08580912292180cb49969100d6053c8518d87066a53ea0a7c14f02164844a1d80a901225a4c5e091490d7201ac361833705be02f405f8a050d0a19d4ada42df81224524b48840912ca4844048969322921ae436183370d7608cc3598151257a0d1a119c06b021602448a486032d26094c31996f2829f024403596932422042c8a48603029e094cba1414f81225a442049149287602a49088a1112ca1acc35c8151029e) (q (ReplayFast.packedGroup 6 0x114533801514de29840a18a5f07d603fc5368a71146a0854a468a690da219b448484cd2b46200452c870d0fe6429c1c38a5c842b0114533801514de102c5384045946a03fc536821514ba0b94538804514de11bcb334045a4220e34022421594e20854205889b2df9085651a82150ab21b0c0a180ff14da29c44398a6f0d9202a48ae846f11c62374523974112d216bc113822506a2279418986b91ec9085610a80ff14da29c451a9211008a52342c2865314d21b843368a59235a08ec6479140842b28545388a6f0d9203fc53686ed10821c740a18a5f0d86197c04d968d244629920a1c10114e2050c02285ab14e2298c369948d09ba13549f9858514d216bc10a8a670cba50ec20092ed16e5085607f8a6d14e257c4336821482874844080c45f01fe29b45378015054e299a07fca7102020c3c0a1801514de196443980ff09ae011426e8e6f27e50c3e0808a7114be0c3c20b84df008a0e342c2875b00a608ac5238049120e285a20bd3c108174844022430f820229c453780150287299c9e080ff00890406538830f01fe0404537801514ce4f04a9090272cee050a080ca5f118a0402187c7d714de005453393c1081659545349687107246dc1878a71204e26bc04d430f94e203fe9088a6f002a299c9e084c7242203fc537801514ce078c1aa801281ff4844537801514ce489c42187fd2782299432b8a152aaa50b417b84b5286238ca022ca6114ca298c8138f4f09d601141878a6701fe14443ed92190cb614d449540ff8d0e13ac369887110da0fa41f783eb14be196493592190cc61f6c75a8f632e064fdc429885701fe1fa43fe888b0bae123c06f84c50faa1d3438b882f0bf613b2187ca630cae48643ed91f107ce52b4b488a690466026c25a86751ec5050e5348c090e450116536853914c2298c7a7902714ca011451a809b0cce5bac6358a471f9e2152022c45f09d61b4c438886d14ce58549bf8a690bea19b4b56809b1712105cb818851249a050c3ed8831079e4fdc18780450e2114e65308a631e9e299452f84bb08de3d8a29ac539096a14d229cca6114c63d3c5328f630cc65da450a4535aaaa285226fca67002a4844537438d8ca6216437f424187d617dc4848e6310061dfa00ac6eb002a1bac04d85f9071a29b4538824125263b14420821309e605e21c6c6eb013600542fc8a7104823b1410996e90cc205e20aad48d14d100565388a6f14ba0e34534809b0bf201cc949883b1072205c8db81550cce0054536438d813617e45378073071a29742c5883b1072205c8db8a710cea05521c6ca7114de162c420871d1076205c04d85f90d96471c10983af00e621c443682410cea09fc32782691a5a501c5368a5b03ee0e32120ca6f0d920904523410194ce14d453485f708be026c33a810114de137c949807314ba20ec41c8817236e0552080c53514d2299c36092110a725c1437f92230696196c08045398136409c9e28a1514ba196c17b8b768a6b14d429c8a6c8a6b14d49e28a5c8a73299c2a28557096a14e22abd5550203014c080454594ba005453786dd262a1bdca4692110ab229845328a632372494c2a0c65b243114e622f84df0dba4c5437b948d242215645308a65204e494c9cf453588be299c53884df262e52349088a6114ca298c81384bb1e9e487cb6d410188be299c53884df2a5e296451a809b116220043d98d5f14d229c4533809b0202285433186672ed229b226fca6f02f21b242b044dba62e29a2266d4cd27e224221c3c3870712026c52d955914b1130e52f809b14ca130cb538827107a1bcc263d5050a0d130e3338a708933121405486c30b524c642b9448594c61b3452f80a9142e10140848a652cee12ec37688430b4a593c9e183750ffa04ac52d88110ba9042620285a9218615fc02b810888df199c04d42a794be1974b0a840114d21b2c153846f182a026a237c5a714bd0a9e15385590802585432e96770b5613540f6c1ed24ba2dca153d61514d2156499185070b56135453882a72c3911b67fa8a0f078d11ae9588350865f0cbc1a84459865e056222bca2f06fe29ba222d7550c390fb67f18fe504b63cfa1efc7cb0d250f6605e80bf0d090f266e9825b1bb10e9e1cd83c6853b1b9cb94415d805a4a1a09ec29d0b4e04f40ae42778d86594a107c20104ed05762d393bf0b4e19640ae820f2c7e165429a8706874704a45f58bd3043a3012139ce95187a329c10b8d3c841f0a7410786590b4e4c6a107c5a70cb24e94107405392ea014a107c15d041e137c2668273055b24341b34273853a24aa107c6590b4e121414e92cd23e9083638386b106cd05761568e110cb20a74156827704e6083c01691fb08ae02342d3963f041a0e9c26d935f0b7e428497888f31a8e39bc43f80e712e25bb421986432ec21b741d5815d03c60d340ec96f321da301a106c29d055a169c32c963f0b2209dc107820d23f6115c1d192bb2d1e3f9cabd43a3853a0ab432c963f04ee09cc106808d1fce507a13bc27728863a12156c6590b4e1c1c32c82ad09ae5522156c4d70d5e4dc414e83630b4e19648fa80e701ca4c4214ec6590b4e0f641e490c5277e1c1ca41973b053a0ac4155809f04de23cca0f8696853b0f2432c85a70e0e4efca4190c507b2596c156826f053a3ea2156d73b0d62520c32c82ad06ce027c4468697099a) (ReplayFast.packedGroup 6 0xc1230fd293107246dc420871d0dd620dc2ac86672cd61a2c2d784b50bd5181e2ac93c903da4e74302c901020a016409544f383da1564590971e83db1564302855927b6169c2ac86eb106e135456084f322221974200961503d913ce37588370ab24a4c42097210cc2420457090a109e64882302d3db2e3d12060c984810c0a058c7e3419383263d1c12f825d20551816240951e858702fc586874084070b0c101414f829e41d22fdc7db278e47c45cd45f1ae721bda2e3c1cb066d170e458809a8b7f3fb407080d31e7916462ad8b888b170dfc510458185ca5aca2b9ca39023e04845734561802a0dfc509450789ba50ec97685068abb1acc9bf45578fc21aa22a2c37f17dd14e630d86b32e1114d609e94768473058411c420b84be082a156d7530559141ea468f5081ab0354a144459aaf233a2086c10d08b1092e303824a89e306546a644ed8b4a188226fc06f29d5136eb07878285a30b6416844c5aeea42d224bc55d2f85121617b9274885b02d424b404380863eda20bc5ff0d86197c9ae84452d0227fc1898f4087fb00ec28a8c1a82ff0ff417b946f0e8e3d2cbb49555094e4d74a16865f06a24c34ba2801b094e0bdc4b5817f136a3fda1fed555285a197cb2a8351086222f20c0d6c90302105c6978069065e0d44a16432f80d234c420b8d2f03025b241978d2b0d960ff46948485229a026c28384f10dd90ff6b648181082e34bc17b865b12c61d1c7a5801b2ed2555433184d1098a54044b5817f136a51d41699622865f01a46988181082e34bcb6489630dca34cc949883b0fb6137c36196552d2617fc1f38227044a5da4a16866307fa237426d85af2e623d94197842c89bf01a46988181082e34bc699929310825b24694848509e6026a262c0691a620e0c8dd8d3280d35b240c084171a5e0bdc32d952f13e248446608015036233f468d8141098a34ac98a93171e6a026c2ac8ed71a5201a42dd44c599822fdcb6484171a5e196c312823b2416426a20bc09b082e0c8c0c083af12ba2584a978bf71a62566c1ab940704d234cc33396b32376237494982e705ba06b441d8841072a205c38e87a3274e4bd4345441797ee33042628d31082e34a46098d2b2d92197c4f784171a5213146988cc1182634ac2ff96c90cbe186c1f38fd510761f6cb0c84db9dae346c5fe91f0898b5b2420b8d290cbe2fdc26286dd295a3ccc90644c59a56105c69484c52d924d7476b8cc10476094c00a812f1c2e40fa262c4c5082f33040398d3109b6137c98b8d2b17ee199420b84cc89bf346c26f8cfd18a65b2226fced70bf23d3c73144db80e6484469844c782c242e2262c8c51a51130e89092a689330fe4a564485813617e46988d331dba3b1220bc3e70b064e72205c34b29210bc61788f84876f42947cf816120910e365ac8cd6870f0484286435ba62a195c7999654825b04840969516861f5b4c34642a786aa4cb2067c0cf28424e3a148d5c3164508763338f62808b160c02284568287198c7b14045808a050cb6b801483e74eac054415581fe288a0a1c14315fa195c3d741438286005409e873482871564379883b10060c1410988b114560e04bdb8a548203288c1c08a4c81ff0dfc00a404581fe15d42ac8045157600540808ab902862a64b0a8ab7238a086c51d4143802a221444484bb0de655cc4208843076e0dfcaa141018aea011400a8abb0ab21b2ca5e86652c4220ec420845110061c74aa296a7096a2a640aa85ad07fe4c1455b8a4d043a22c2022c1010ab21b34022814315be00541bf8a15154615642d683ff0cc2305451441438d9a1bb4420871d2d4e2b7c3328ada808b156436686ed10861ff4420871d10761f240808143236a249c2d780451a0608f42288a5705224df2022c4bb08be0404343855915aa01cc1db80451529050e2ac86cd0dda20ec080814315be2b5400a88031489050eb0a823d14920e0450f41018ab21b2408086ed107246dc0a1815518d65ab454f961515ad055620285750ab22a6455d85ad0cba585460a8ab8828715642ba814302aa221455d86c90dda20e48db8e811076205c40188b10492075cb35970127be3b3426081f306b616d43c241558286156436486ed107246dc0808c6b153e3a9408b8015148248b20a1c5590d921bb441c91b70aea2adc6358ad08203156425d85752b6609242d88aba81ff15fc89440458afe1564379883b1072205c8db8101008a2b34542940704d258bc5634045820215643798839236e15d40228a99154631ac54f4045820215fc2ac86f310861ff42ba89270b5e1694022830501fe101410a41018afe156437988430ffa0c8c1d78575157a2a8444c889515922b8c4eb90c10b620b147c895b32b5212f4bed80af0eca1e8c9258375072903fe5618ab715362b4c3e28ad4808b1bcc42187fd1076200c07f804515be2aec56387c5153d0116379883b1006011207fcadd008b3b74458401581fe29b4022815514de005453381010932050c242410182aa040210ac4f70b364f0cb27963c82ab05544f0804482ab28d402280ff14da29c41538a6702aa409c62f84da82ab03fc5368a35054e299c10a84b514e201142c085af18be0552153c8c5008908560228215118a299a10aca35008a03fc5368a71042a29a462f8991204e0f9cbe94215a62e01120a1c01514ce03fc2618a6c808b)))) (q (q (ReplayFast.packedGroup 6 0x380a086d6bf021a1afa194c8691c063dccb324327a02a560415542218abe158c76b4193842e086cbe48052831312bc41a416d825e059eac3879e829f059c572814f2c263e8c0a785a512e613dc9ce8b0b26e9059e9e4814f8ac2002c914814f02ce2ba45738af515e248245804167829e002c2b08c290ae604bc914837f0ac2149c5f581810282072c8098ff52049053e2b08573025e002c293922902da059c0a78beb15ce050450590130b5e05640ad8ff50311053e91491d10016149c0b681670ac215cc097881f06e21f643cd837f15d22bac0a083090652404c1c1814e8313438c2f6801b016a16ac052416d8ac2002c2af81678d2e2bc20aacf6f02e241f20a7d40d021a0da209fc141026e0e8ca9190cd23be057c080c22b202640dc0a083a281c7079412a400b8016478c3888bf4818751143518bb480174c54005404986fa292a005d1d124524844080800b042620ccabc957d02b2030c071877d0476012400a8d1d198e0eec1df87771042546c7f04049818648a48e892110202002c3be823b01c655f40ac9579106604fc0248cc702da0efc3ea4049827e0404005822b1066012490892291446209c09188f5154a101c290413f818648a490881010016084c3be823b01c655f40ac822b2af220ccb198f49207a401c3ca8169100e2adc41389db2999038e109806f0efa08ec3bb976481874844354400ba4221aa4908922901861c24005812f1f46038c09f804b02560414110413f84764744914800b000e094c908804901c604040c48155027e20540a7413f827e0e2c7c781671ebd030e8e892290016001c12992110092038c080818902aa32fc67d8d1d0476064c6898d23064e0e2c0618f370136199443184650999030e90891d1009248a4080815501c60624005800704a632fc11d81931a26348c91e91ed078e0e0c0618d26871701bc12f838b1f0e0efc26f438b82d205c483a83bf21190c9e1938776832734740358193064f5314879400ba4524744908804901c604040c4815500160eec193838b197e33ec68e823b0c0e1c3c03581930ebe0584843470fa452116438f460796523f140498c5708b240fa1c5d22923a2484402480e3020205540c4800b07760c9cbaf821b06fe2d0411d87770ebe4462193cb9d1a3e35b46f68e39023a086c7e290052062024c1928c9908b240aa005d22923a2484402480e3020206240aa800b173a347c71c811d04361e0a005d22923a2484402480e3020206240aa8cc700de002c65f8b2919f634740c9823b08b24f24685811f248e0c9c810400ba4524744908804901c604040c48155198e01bc1c5877f023a08ec5cd957f161e002c6898ba087171e0c303821b08b235ac11d9021207a0c9e0b39006831300545118a99156e209c6898915149905563ce940d1cea05647fa8cd9005a006c017825311de06245ab8b2916822e745cd8ba50476086c1c590ee820348343598101242245c430f4101918a04bc908922902aa44e40ac81010e1e4bb449b965f023a0c9a387d22923a248440aa810122720564abc88c5025e038c024870f077e331a387c12f2c8602b46758a4b1446024c54c4155a42205548e892292af2231409792110e1e0efc7fa92ed19d51c3e90686b30cbe186c46292290d6a04bc908870f198e50340ad8df1019251fc2d0470f8cbe1acc66c8f8d25d602341e38943251a5db22aec55d2419111e097804b0e1d064e65f8d1f18ae5b3468e40e398a6484430f4049a42248a492e80490326095c129957904aa560400e80b70f79012690680e30d664dfc024865f22e25804a7c82f8832749749089229032620ccabe82a102b2111c17c960b192202dc05c973f198e209a223d211245205644f88ceb104d064e92e92110326111c41497b100a21c3a414d21123a248a40978481002a29e45118ab9156e2a9411d821b024640aa240ccc7077e1202223d25d24521b040ac815b003600bc05a80c9014610bc330869f26d211ec2234193a4ba064c02a950f2145064e8e8925d242248a40c98815877e428a0c9c81503264aaa413c01514f22ae455b800b1579064e017801f29be0564a878cc7252a064a40acfa32b952046bac8b808413095c10497d48fab05bc7f04267a9fa099c59f8121163d1f266638b648f8b3134627838b18c91ef6051930901491e1617b8b068f07407c81b8167200905b67c7816d02c63dd47fa8f5e8eff32fc08e8b408efb1c2465f46a98d52347a3bdc21b07d60c843ca87970fea377a3afc16902de4012240c4811f0d1d6e1be8a528db335dc56c8e531c4a086c0908f7d1bf1181e10d86068cdf1cf4606432b845644e4bd69426864f41a480b816720510986b399464801708ec18486d90bee086c3e3880110161e6c3d9877b0f320c9c195862f0a860984131963303520b1433782e702c2002a3acc4d92ef64aaa3a7d25d258a0ac239ac0b70172139417d973e8e470ac40268a6a8e3f450484d816302d2059c81f8f93247a438238bd57d284d1c461bf8af28e130dfc5a046ff86fe0dc45ae46fb8f9e205237bc3eb2b4e2ed2354c37f17391a5e1bf8bf28d27048c0908a228d0b047c00a464fa4ba013447a464586fe0652319c37f09e1187e49b837d2469181e10b8c9689e70d5c1ca41ed8c0e1bac41b8ac109e607b42d192931076200c30f8ae12782444445886218426) (ReplayFast.packedGroup 6 0x1dd4a7684d102f600fc914817f006105ee914800b02ce00c432b93cb0a4e01549058071825e05f202ac159036244e201fd2b5055a2d92018c16700ce053c005852723a248a41d7821725fa0564b97875900aa00c401583d304a61134851817d077e0bcc17b80530b6e14fc6b094c107da00fc0384055a3a2019c0b382170016149c3ac920d0d6e4bf4b97922902b2001c0a783af0826007400c803500aa094c68983ed214605f41df82f300a616dc6b0807108624ccc0bd9629039901c622694c124da063c0cc80711bad085e91491d10016149c033821702ce053c90686b70eb24aac22580312c5a02cc851817d07720bdca21825986ce2d9210bc159005e4aaa0bec14f23a2331c1df8cea82cf059c28c40b38d824c54059417b8b9e26220b6cdbf210e14cc88641678b4a13dc0b38067120214720b3c593203a58f428f40a384ce599411d8141212e424c8488fc90fa64252027c90d06d10106a6083c90a6614ac80940078b46002c2939229064a001c2f98b6909c6013c10b8041045655f4a0d930d05460f1c48680a3284e1f22051c0070bda17cc027804104564c34151948d245255e4360806702fa085c0a790d72739010610b804f02da028c00385f309c6002c29392e324525234033814f241a4aac35a81670a3e19bc0bd85b700820fb20b3c5ed0b5e17cc25a92290016149c19280672e7a059a10bc04f02da028c00385ed0b5e17cc2718b692452002c2938325291a019c0a7806f2a7e4b148ea93d70032006c90686b50d6e04fcb508f9509c642dc0dd8877055904fe09f8053025213341c5867c809f001c2f984e3042e013c10cd2c521d5085e003800b0a4e54044629229064a04bc6638a14835756d4ac081aa82db028c00385f309c6007c8ea816d07f2112a0b6c0070be6138c00f91d52452523405185ed0b5e12d4005852725c60c9426c816d07ee58b40b3ccc702cd05b600f80070be6138c8ea80a30895059e0a7800b2452059c19494c082cf005410d8a7c8147001c2f9800b0a4e2da4971922923a252340a786c102ce02cc21c8431005e007c1ee89ed0256028c26c90a30aaa56d46458f968147001c2f9843102ce540491f90ea800f52340a7800b0a4e474491486c1077e001ca80816d0146059c059923f2145028e8e8800702da4834a80938d077e48a40058527064a523422583f9014505b602792ed21d5028e8e8814f0016149c91492ab0c32320c1048b06800f4744914948d000e028c10b816d04122d9210bd2290016053ca468527064a085c00380a3002a0784037804f25da4544b8e85e5027e086ca63884c82db48a48e8800b029e52342938325077e085c10c800701460eec641930d045605b414f852512662d9210cc031003e136412991d71905085e8e883bf291a053c005852724521b040598167003e13648eb90a282cf52340058527042d001e8e883bf245252340a7953f000e20cc12990a281474744914800b0a4e0c94a4686c1014602cc0b38217831210bc26785ea82cf053c8e8801f09b2475c24040b384aa032c29840a383c247441df92290016149c192948d00ce053c051925d05f202940598c8281474f5ca4691d12452028c22c83bf0016149c1928067029e05b46898c8302ce01bc09f867b032633246618cbb198a32f41208ccc832705040b19665191608ec84e416d8016149ca46806725da1d620b3d22908b2053c0058c8300de04fc10d94c702c60504b604163a0120964803413fa982099cb3294c704761dda051d1d1077e48a40058527064a5234033814f1c2608ac9eb80a309be04a40c984cd02820404295900e814708ac05194c104ce5994a63814104761ddc0b79086814704a40a082191f8a0404804855f051e3152033c14f0016149c8e8922902ce0054629813f0b5605b4192821701464974027876100ce141ca4693f309ba13542d783bf0eda19ec25481630cfa04a41c5ca0b26c9058e1c594c102c6322c84540a3842e47440b380152452002c293813f0b560c9466383bb19de07841df814f18a605b42409015291a082412987c5003a028c3f8421798a604fc0ba812e827f0fd422383f524ba002c2939229042e37c40b380150302158c629814f0a4212ac05a81bb258a5e8c8ea8737003a4c548758b1f04a62cbc09f92368957085c1fa800b0a4e5d7497385c90b4e5e8c255876c8a4306d48b143f58016149c91482171be2059c00a83f5051a331a1fad3db025d085e10b91d10b4e48a40058527029a059c00a81810ac6314c0a78519025e331c986965b077607948f3865d0d0208ac08085210433292c10c94c6842f169c914800b0a4e05340b380150302158c629814f0a32111c986965b013619740808a4b1c06531cb75886882cf314c914800b0a4e059c2d58325029e05b410b948d27e6137426a85af03c205d4266855d09524ccc00f83f51f15157609784df80925302266c21b0cfa014c0948a0b125d0c967fa8df10bd9085e283816682db141c115416798a6059c2ae822a82cf4c54629816d02ce002c29384cd042e0c9432c926b09ae0becb8e94ed0962007c8ea88a6864b48a48e895810772002c99485270602056c26f9037221243cc843832504cd148681b911b10d1085e629816d02ce27c4005821709bf088450a44cd8cba4f2a10bc14f0716085c5259068871740dc87f8a4b05c2)) (q (ReplayFast.packedGroup 6 0xc4c050805b016615dc04840a189ea1984050840d00ae4de2059c4f5203a1c145ad93b723d609f204fc705045e36ea048c30516c501061fb9512805f0cbc00a8e8703962c8a013c0270dce05442be8579087a10cc048804106aa079c29380b2804f0544020850125e6009c360811a804f054408086e701220104013801b0a0200bc0a892f3005a2ea404f857b06a9027e0a8811503ce331c0c28b64812310d4220835c8083024408586e70a02054479d81250082024408092fd022a06142e285890af206ec04f8151062e006c01686e7016e0e741a38419049a0b243de9103160d027e4ab8115030a2c1c0168661013e4de2048c01b005a053c1174041824a040408a86e70a02054479d81bb0036009c016835d25e6010421884350b12423c2ca8091073a255c094813f029f185c3619730827f00b497e89e70cc2027caa44129873a05440168251071e0ee41dd90a3198e1582048c101022a1b9c28081511e764bcc2ca908f06ba10d42188317003600b4191834728fa0944a3180b703ca0b2466386990ac20244abe87bd1f9a014c0fc4091805e006c013802d0d86024430b8c68824b04042808151062e34842ba91c925e6480208dc151062e00b437382a72e4d04068cd812f080a1b140a886e70a024bcc65c40c583922b2a059d1891f4e42bc86f8003230502b694d863102a9028e04d8371134d02660908b6480e310241fc89050d8610ac2ff824b13fd019e3618fe90bfe004c19694b88083109c1ae84ff0aa500fe7568706806306d4735400d993601cc64b4007a62a001a005c1ff2591001e01891d1008203b48ea801f2452002c0a78007001a059c11080712f460ee413091ed05264bac01f852719b2497403780670146026421c82e30c7602cc4264099a4524744005814f00ce001c0b3803100de49742938cd9001a088401f804107724bac14991ed01da5e8c03891d5003e028c01a83bf015a12a4217979720c259bc13f80990167464c43440999f8a418c4a38098815b00c402080ed2e35028e29385af031250aca01813f014641ac13f8fc52026418c82c905b20aa0b144ef40418016019c003803f006202b48ea8527008250ac00f8189117101069148031015a475400e8253003e002c0a78007001a059c1108071258a5e8c8ef803f00ce149c66c8041087230c40b69357109a064c13340418a4e336492e80b32f2e0102059cdbf02da028c82d853302c501062938cd924ba12a490693dd0d6a0102056c00b000e00c40068167044200fc29380ef01d64b9c341812f27ba380c835894726d501062cc8e030e0a1c8c080403f807e00c432b8040807f002c0038167001a088491485270062336401f8141217901069e58735258900fe018803f0c9e08aa01fc00b000e059c0068221006249740a792291a2604a488c400d806249740378167029e48a400a800d0e6a477cbd192c500e2344c02991730eb61ddc88c910b207208ec983400d80ce001c01f8f5d245229d425a80150062059c0a7800b0a4e0ebc0068071015a0102006c0b701d64b9c3418255001a0be45644071af46086201fd2290016149c0188cd9000e00fc03891a5217214b429791a7233206249738b0880e310fc0778218807f00540b3800700ce053c0059229075e010401f8acf15562a7410d83eb0ab644648ca84d92ef500fe01f8ad300e22aa2056c0ad007e2b4c25d8a9a815b437436c403f84361b5c29380c5007e1954184823b11022a5c43e8aaf1002202440187b30ffa20941bf927d0a8614a46e740718ab6103c56a404180d23b5c27580411c8637cc562821b02421bda020c6d7007e2b0c6b8881f0612050411d961e807f1b5c27585270436195440487e1103e0314184927c806300c40b3800700ce053c005852723a248a401f80710eb2428c0bd817d05de02b425a942b28aa4d5c25181ab08960f9c97e972f090202cc15181fb19160102059cac315922b344c88ac4815b48a48e8800b0a4e019c0038167006200fc038814f0eb2428c0be83bf241a1b1c22695df089e10541e994f32e7a01a42408198807f00c400380670016149c8e89229007e01c605982551862113201fc00b0a4e019c003803100e205ec0c7920d02ce053c91490a3007e0cac91f947322720054b2192ab02b222dc0f7820104b210c4618942b20f63cc46f4935703620a8c05682172822049408d8fb1183e211469b42598a4e428c91f92ab089a577c45384a92f2e06c405c855b28be3da49ee8fb124ee02b20bdd66f02f5063e038800702ce053c8e8922900d2293c1b8803f071a08240be812f090101c690686b30062059c0038067029e002c29392290cbe45c430d957902fa01c40c78431186250ac9ab8259054629ec5648acd05f32b1411d866d22890a8e2ad8aab156616c4a834259a33a393c8d542179b123daa0c7c1670cbe483491486b322e255e40be8071002a186c1fc83e70d8e00c40038067029e002c293844d2bbe229c20a97970172063c0cc81b10ab6406c7b485b11eb906c65598e2b0b6246ba0ccced714f62b1c56284eb061239442fe92da831f474490686b700620ee492a825882ff16c4559417d8062001c033800b0a4e48a40ad846d019205eea2a88a680e3059c038403f82ce002c29392292af244e40ac942702f900c6018920d0d6653c432b844527961adc005852707f2) (q (ReplayFast.packedGroup 6 0x41c202843d0d1e59b437e9187226a1efc397810f011227a44ec8ff90abe34da087c0db2306189406a8093094e5854083966d230e44d43dd91e508120fe42ff9761045a3e9c12586c30dca22dc0a2897e820f17fca788258812717fc06d9761045a460c12580d5089a024c22440db814e0354b0a8e6d230e041c8c48639085217fc06d8433087653c48be8461292230940cd973281b7029c06a96151cda461c08391890dca17fc361863919ba1bf406d8943011230ec4e340db821e189421a8fa701aa18e48988323014e58547369187020e462406d8245220e10148c686fd085610a42ff81a32782527c55f8c27270a5ccc8a782a129aa3fe49318fb28347463437e819b2e6630cc617855f08ad066e1668680821f1bf405380d52c2a39b48c38107231218e421584250bfe1b0c372969722fa113c230804d138e241486d41078c7258542ff860b086e10e421886fd1f4e5a5c82e94f122fa41ec7fc89c508ca5ccc4e383010c75035605396150bfe1b9431f95630046093473680d5086e10c437e969720ba53c4a8c907b23f65264ab58cae81ab462421285ff0c7e58547368107086610d406a4107a30e58542ff905d22fa47ec230956b292237f206ac5ff0c7e1b0c37e844f081231c414c88b7021e041c5538456814f0354b4a80a681ab087433185ff1cd258541259761230609848c6809320ba53c48be926f2a3241ec8fd84b529323fe4379923f1082504438e91870d1611946434093845a3e9c21e86192312024c8c384ad1d71024e06d848f00ca189489a83d10f6e1eec3dc87c30e664794049831303363a3419c808b229e45dc0d290ca812717fc36186e52826051445b80891ff2114c40d809301a9051619180f7021e044c08390af219641440d181610289098600981ec843b004c05386632c2a10a42128639043a44c48c481ed0c160c8c8c68433087645f47d3845d007a036c8c389eb079e118437983f310821ec43d3871d24a21cbc3f7868c814f17fc73496150c161b948c8863f2ac608b42148425043a3e9c8c4849303da4634219905d22fa47ec22e803d2ad6029c8c3421d886e087212cc6e52ec2545431e4221a09205ac7cf421d83da463210cc3eb04361dec35286a70c26589c5da4217aaf20c9a0fdc4b32e5507e616a82c90781073e27e827683933734b3a8db88363595c1b341af87ce16420d5d6e72db5065e09086f08327064c144828f1ded064e76f82851dc105b62858eac82cf0f6c1f1864682c749c4a13415586e2303a094c367160d0456252968481ff2f2c5e38667179d021e25d821c810b13dc8254081ae2a44bc385407f83ca223a034c83f010201fc03486210229020603f8069107e4e0440c883d0ffe4a4c37994b30ab207b41f38d8113ba15ac44f407f907e01a40438081010a206440e883d0f9e4a4c37786f313f61b2c2ac81ed11b258544e4807f141a4df46ae89f2810b058c0428167025102160b1816d11b203fc0cb815500ff01a40b183af03c617fcb49949f00fe058c1d78087010a49848a989d12c6e11ca03fc6570bfe1114b2a96930d8601a40b183af03c61b9403f8087010a0c4c1eb863728ee08048a940ff80d2058c1d781e302da2364372819313ee17fc07f8313282601a427e92d513c623944ea93a90575064e0b688d9010e02140d581930cc619420d5c16306de04f44d041938cb201a40b183af03c61b9403f86c30bfe5954222802307f618da0b6c087010a24a20b1c06902c61bbc03486c9130e01a436486cf13320dc403486cb11b21b240b186f3032606ac189816d113e27ec2b58e8913b906ae03486c91361064e0f6806882f707b4379416d9236282410d811482c7058c41d816d0326205c0bd896706fe234a0c9c8a90326065c0d5806905ee1bac03f8dd107320e6c7c141ab80d2195c0cc81ab035e083c05441af8d86195c38381990356021c0408ffb0cae11ec23e943705e651e20d5c087010a454a0ccc6490a69064e0c9819792f20dfc472419380d201fc9e081890236063ea1d80a88237501c3d5811b2709062678d8397280e09bc4b5817d835e3e0a0b6c83b107e205c0438085274e05b20bdd381107d05b64c3837f11e1059e0348087010a3ac4949411591624f449c0406980d204540b1c8bf06fe252208ac377022905561bb8966827f07044ab412986ee261a07fc9b906de26aa034c069027e020e2c2800680d304fc03480ff10c901a6a97800702aa01a42be808311e222bc46492091169020e04180810396047c0cb875d0fba4fdc1bf895880d304a4034415582aa0a543d7415592a60dfc461414f8ae6158209fc8eb06fe2602094c37f119904961c0827f0c160df459b92931076200c33e85c282370e64af3411586f622ba085cb871b62073c6fa40a18aea02849e44101a5720ac2050d5092646181204fc3a51acd0246039969c8083196c17b8cda804f009c36280912a0a010437384f51fb10106a898057239252a42ba84f522f64bca013c0270aea13d42d2851d203a0282013d3232a0a024437384f50d8a5bc4020951323921c1420380271b7640ec04f40b38dce054408a8fb9068d0286080812a813f1824608801d1315024604f8091062e0c5418985752a2602cc095409f81220c5c18a8313014204acaa0409181220c5418b912b080a0c5418b80910256027cb784091862a) (ReplayFast.packedGroup 6 0x1c0c361822b2c625c8c1aa81d900a6237c0ea80f101ea3b44128c16502e2074c7618f11186a14ec2f741d58d561ac4a11833f03c501f636086c32e7608ac17986c500fa115c0ec8e731dc65144765816b2c3501f6b9d86c304563bacb9d802d00fa1b0c362827304a207542e0930a83ab09447418323005a3bd4b9d86c300a615ac15c83af04b60a3446e9241035a0b04aaf8771024a1e8c0ea8bd0851b198c26b874a84a33a0cb9d86c300a61b14497856b045600b435586b104a20ee41a3815319521b0cb9d82b9121e534c43f42518d861aac358833f068644c478883830a7a096c8dd8f0d0c5630e203ec6c10d8608ac1a88e791dc644c40ec825b00e65722016c07d28c20b24362825504a2007401681312e760b243618f131dd60cd4a28873100a501f603e9556850b047c5f14283847640fa13ec6d10cce0e84ad1944a8467199c40c88532cf104ce1b3842d0265034e069828f05d108a62c58014840b0dec2a2409381260ddc3c041cd8bee398a0ddc9551bc9061eb218161030e0eda0c8c4c71f6904a63228bb6818b0054592811f19f1015602a952f0321015602a865706b60314733964c818b195c0628007087a484405d93c100aa5d7430d844322ce180c0dd924f051a231409797bf0e622d9202ad211045254bc0948055046504a605d865722ce08a4a97835b000e081417d8129050651cc43f8b07121a476a094c0bb0cae459c114952f06b6482c9e08007040a0bcc268964d0252452431197670d6647fc22086f907725144242827d29e6073213ec0bb0cae459c5ea42338176195c8b38229040a5d9c8a486b30df21214583412989a259343318205045254bc908835b27822314003855901764bac89c8233284e0f9c094933507723ddc13e41298cae02ec1079167025109f600a837f1bdd08a606281918dc248342be82050176195c0c8896d188652b4b4984090451064632b8191295a17fc13e4191818a1b8405d865722ce081492f82852272055c1a382cb284653740c84285818a1b84906820501764dcc14140c58cae14e4062840b040a02ecb62964c836706ccb8642838cae188c21e92ba840b081413bc0072e6d081605d865722ce1a6c34a84a7087a59543a386230c36081467a86b32e8a1f34908913902ae0d1c37c834b27824a22062d709087a5ce205dc03100562d4204fc0c5013d00ae9ae803127821b0c13b802b050a09dc7f380bb0d864f04018935d0056197c20b8283094a2274bdc869485074d7436193c1006209dc01580bb082e3f9cb2e84b32c9902ee36193c100624d7413b802b0cbe4b9c05d8fe72eba21ea05dc27727821b0c018935d050a00ae0468019005602f47bf8283017602fc2e4428586363d2a141ce090d761adc4a8893301760eaa13ec6dd262a10cc321427784ee4174afa865f088a58fc9ae803104fa0a0cb8b936f05e21d4c1d5428384ee197c222963f26ba3dfc7a58185273109f682e83f90cbe385430e4277ac7e1aecba986b90b4206147a5426d80ce54720fdd4690fda0074052810080830afc666403185ee51bc32f86c304da1c1c01882d11e961dd47c1935d2ed21414a34839f0736376c018928d0cbe0bdcbe085a1129a5d12018c1fb0d8609b4020896b28de1dd423995552ed20b4c34880312b4907ee361826d008225aca3793c11e9611ccaaa97690a0a0b4c34881fb0b4109863c381808047008c2ff83131efe1b0c00982831ec9036e070849101b508f613e839483e728dc67341df83be2b9a0c8c3df0d29025e2e98463012d05ee3728f1b072e501c8fd8b42824f13e4011c2250995004e0118b070dca004c01192ad06260e5c13b40238046019c41d85ff06e21f6c11e905d07ce07b40938f7f133a47c44cd41278cbe17fc24c8e69044a0a0c361863512fd008e2ff8023047a07cc3728be880475854011409396623342011c0930302019c41c91b710821c7401186570cbe026c0ca8a83022331acb468cfa8047019c0498bfd030220ec3ed817b024e0654b2a83e70bfe1114a4f86c30dca20e48db809b03224a3c86083830cc611ccab180230c7e044421994e523450646361806710761f6c4ad8d0b0a2213a46b186be824f210c3fe8839236e210438e883b0fb6049c5ec8cfa824f4a3cad485b1124e0ecc67c812703224fda049d3c104c217fc37280130662024a13bd6ab21f1098644d93c10bfe1b944958b0706260d9cb2296ab1f4105ee69392811a3258448f8406782f61bbc365929304c2009c655826100ce33c401384f52526212c0a886c511c2490a033c261004e4a4c13b806704d617fc58981cc80cf098401386f3252615b40338a57024a2b52033c06704ef1bcc37786cb252609da141c22712ee02a2038c071295909f63d280da84c3098494986ef0d961bcc7208e2684ef39342b68ada84d739240928ca284c31bcc949864084b31974bb1406980d209aa126c0692f11092e0348dce80c301a4030424580d25a92116c0690e7508760348628834b01a446b41a380d2513a0cdc069090505b60348714828b01a43a240af80d202ba087c0690f81041e034873e81b701a43a140d580d21e22053c16d1e21024ea77863f08520252009c5ff0d86029c06d824b00264524a48969727a645c41fc8283116e14144bf40138bfe036cbb080132306035405396150c4a08b47d38093094e))))) (q (q (q (ReplayFast.packedGroup 6 0x174029862500061ab435580f91e0e3c74321828b04be036415b80ed05ae01e407880f30e4a3cac3da8c49226a3c8a07cc053089503c60d680f080a701740028e831dd63ca4218944d08560094775803b00063c1c06c825f00f21cb43c7872b0f5a1d9439387330e061c042e584d501f2014c75d850f02de0c142b84053822e014c2f289cf1e5614b4763405380063c1c12f80531e3903e677580031e0e097c78e87030e02142c75d80f9284a014e1e380531db503e677580031e0e1b0c362870105623a7c147934f267e3232078c49b0439017602e867b000a000c7418f071dd63c747958f2d01b2097c01d82b7035a127c10e405d8e061abcbb984a5000a000c07880471e3e3a0c7838eeb01b2097c07c80f30bca139c22f80790e4a1c9c3d487330f224d3c74f885d1e460f3c1f8805d086e38fc790405d8e061c04794850f00ba3aea07cc0031e0e3a0c0028eeb04be036478e80f1008e1b0c3608edb078e01e4396878f0f1609fc07d40f580063c1c78e83b5056e1ac4ab7878b01a63bec13f8e9f059e24e4074811506d1014e0b880d90d861b0436282b7033e0ed40ed81f301a6172c2b380531b96042c284860d20e1014e78a8e970f1609fcab8404780a639f40238e7281e310c400280031d063c1c7758f1d1e42036412f803b01da223c2f28c3100f2117c23c87271d3e1ccc9a740ed9d0600ec0018f0704be0adc38186c30d8a1c0476d819f01da1254791847707aa11c474f973d108e3aea076ce8300063c1c06c821c800b02dc0024011894e4bfa002c0030e061b0c3628701000a10dca268e831e0e3ca401e80d900223aec3f58ef504ba0ad4945872d0f1e509c0b1810304fe3b1c17481692789004600284371e52142c2938e8302de1b040f68456800b3c4c38187011d06112c78f803d2eb63aec0028ec70022039e00186c30e0207fc19a901500434614115401180063c1c06c8f210d861ab435586c10d8a190c77a825d0e263cb40088efb25a20c8c7bd4011894e21e2002c0031e0e036479081611f321c943a480111e56178400283230292149c01040059e42039c00295791de900160b080031e0e03647cc872500223cac3a480f904ba00149a68f2d263e3c72073c6ad0d560a2c42f8642817f1b0c36283d508e2104a05bc05b00061b0c3628701045613649b0841308f20402053cc2f07d6309203ac0031d51014e01e803b1dcd00fe77d82871dd5000e4918002805b383c50d40258d861b043628a01184e4cec10d8e0f1c79008636086c50049000e3608003239e3c4a001cf13007e00b436080030d561ac41aa835107723b6c0108ec7068e054496c8b6500a63a82010c6c106aa0ee478e83510646000c38186c30e020cd40ab80211dea006cabe8ebb058247bc7758e8301ae01d201fc6c5016e1b0438187010d5e029c01f814b06a20ee40338edb10821de40978ebb017e1b041a8832305b61aac3588ec7068e054411c823504ca158201fc0c9018e1aac35883bf077a4be41a0803e817f06dc0df859a816f1b0438186c50e0204bc5588eba80a700b400187030d821b14214828b094e318c6cc402d8d82000c38186c30d8a02dc05a80b901da03c407a80e72cf652ec17a802d00a6115c0ec8ecb1ce602fc0b580211d4d014e38186c30e0205e42628eeb00a61c0c3808e831db63ca40b581651d76146c763414b8e061abc1e281c10372166a0a2cda91b4a199c6d040bd8f7e0512016c6c3283624b41154003800602f401640bf8d861b140b581651d461c5c7604003817e08d41918003075e149c16d86c11e260ee41df83351e3a3b6c763819f02a2115c00a85610296019c3a688410ec61de4132837f03390546381870102ca057c74191ed1d7502fe3608351007f1c0c36186c10d8a1c04097803e817b1ab4b474003817e000c05e973b0e0200b435682cb20161dacb4740bf800602f4b9d8d3f005a1b041a68f090e061ab438081e31ab2083480a958f24ad02f605386c1069a1b0c1158ee311be0e8cb86827307123c22001c003014f45fc18140038d561ac4360800305960b24b94400380065cec9b987cb241e0bf4bc886c304561c0c36083552e4658c476888df04a2014a001cce1005a1b0c36080fb2bca402cab0827f0c4a149c36086c508560d54b918e931da23c3c786848f1afe000c2108f0b1d861edc0a887332e5e280cbab40a38d861b146c18125132d00b6051802d014d02c636186c103b9029e360867b1cc23cb2051c02d0cf63cb416d80a3014e026c1bf8bbc814f1b0c0538e551ca5029e360807300ce210438e80a7061e13c2053d52506fe1c6a051c6c3014619d43328e5d1a9e01cc033883b1006195496140a381360dfc044cf6d178901f6358808d011e02f405f97531df63c8c33f8f2d0c96028a016c6c32e7600b4046808928363bac77d8e9f05120f6449a893d126219d4796402d80fa03b401687030d561ac4360870102a6029c12d979110fe22b41658347041a078c058425b8196250412d9552814f01f4076881302a61c0c38080a708864acc3a59791095a4d52053c15300fa03b401685270d561ac436086af288e10e42a68941110e21fcb94834d014d07560ec8ea682a73c4cb9d815324be00b435586b10d8211aa0a9c6c102a60d44912403f9ef600fa03ec02d00fa075212dc82b09621d2a0eac6c12e76) (ReplayFast.packedGroup 6 0x5f0401686b1002232a4001870105562f52016c6b106ce1c0c36186af2afa3de2014c00509c2009425280030d621b0436285652e565e9c1e3802100525f6478c40298d8a1b0c360802d140201cc0aa40218d861b041c24011800a000c3808695000a002c27084e5004a129438186b105ae0064010808d0021008601286630b5e000c380802105563bac36186c100a1003e741800b289a000c783803d0e06009425780050016139427080030e021a5400c80d9006a003c03c401985b204fa007c72d007e002c21b8f29001e001400187010ee61a52007cef50d621aac1a3878f01b200f4002868700061b0c15a82eb05da09fc1d78059001e00a400c82310a9d01660b4834f1d85003e3c780050d0e036415a82ed075e1ac435583470e02009402c8751001e07a475f40598d82015e1a68f0880a3076446e8272807f001400191bd004a15240df800500061c042708b18806b097412f8ef5299e3baa012cf131d06002c00280251e56000c3808695087a10dc27084e50d821b14bec85272aa6014401f8eff1e023bf41e6849b08361ee401a80d723b23b3a01ac1ad00be000cbc780351dee0cd480a403f80be0364790849b1e3e3c7499081ad056e02f2012c00500161abc355803f0a9a3ca4270844b016e00947754053800600143808694807f002c002803f00a651341c186ab0d5e154400187010d2a198c26b84e10d861b043628f291e563b1c01681bb0a5a0fac70591bb1c31014e78e800b289a00140058e83007e3cac0d686ab0d5e154426b84e100be000c36186c10d8a00f47948ec71e0e14b40b4802d0376036415b83eb24b2383476b87250b66043a01fc03f1e550146199946b262500fe002800b1d06138401f80050016138427291d91db500fea268f290e061b1438085cf00f63b5c0c081232eb63aea01dc0031de2097477e4035800606b40d18107056e3bba005c005000646f2002c00b000a000c01f862500a2014c01d8e771dee3bbc9ea927924c61c9400186c30d8a4d0403c8ee1006a00e4abe81311d5500ee0298051007e002c002803b1d06000c9ea87010d8608ac8c281ef003a09fcabe86250e061b1402b83af00b201e401c81311d750166392872d24c61e3c12182e905663bb202bc6c10e02000c361822b230a07bc00e957d0c4a015c392926304860d5489840578d8a01e401c81312ead014e005805700a501460018f0700a2002c02bce8304ba3bd2028c051256e0014100936100b6015c01a86c3045609fc005800300b216fc741805d1de63a6c15a8079019e1cb43c7954a80bb3c7cbc587270e664d1c74f405980063c0c73b8e911dfe3eacbc5405180063c1c01dce8300163bd401f800b19523bac01d86250a2a526a01fc00b000a3a0c77a8f2500063c1c12e92c30d1219ec796400b800a000c36186c10e0208d400594631d063c1c792803f00423bac155825f03b22f945f08bdf0d123d12010c0030d861c040ff8020807f1b0c13f822b007d002e741800b00b2014c00286c10d8603ec11586250516198c7928f2101623bac247817904be00ec139845f26c64304967400b80a6001436186391d063c94796805f0d124b0c12f8f131dd60144005926701ce3c7c74f8f1d00ba3b1a02cce8300b23c8202ec467035208b202cc0530c4a001400187011e4a112402882b11dd611dc01d808f1e464b743e8405380063c1a028c05b2f0d011e00181931d223a2c1408e8e8023081c08a979c800b0014001805300a210dc21e80471e3e3a0c7838eeb1e42023c39287b50022149c20f93210c4a126c24e8f2b263e3cb2008c0511d06001421e804700063c1c775808f0e4a1ed402986c10d8a00442f08586802310dc790843d1e3e0f34795849b083a106c31285331d8e00440de86250d625e0416a833b136e095c1d640518d5a1aac35886af00ba3ca4741800500a2016403e408f84be04e203ec0031e0e3bac2258f2104be036401d80790e4a1ed489a90bb1e4501660288e8300a6001400184311e0e3bac023825f01b201e439287270e92498c399949b1dea01f477d820b1a920164796864b1e4501f616a8eeb00063c1c380820700fa03cc0748edb05623a7c13a930103163b2203ec08d1eb64cc445987671e563b1c05681471d9101660018f07277a5bfc22f934f1d3d0146741800500061c0c380862500b210c4a268f071dd6011c12f80d900f21c9c3c88051095210bc791801f079601f475d850f07e2117c23295bd1d3d01f6362962c80a3001402c8431008e3a0c77580031e0e097c06c80790e5a1e3c3938733289a189402f80530e061ab435887010a4e01f4211850b1d76034c0748051017e023c7918ef5079e0ad41fe81f102da0c8c07b96f500660ebc486821104f20ba2069ceeb00063c1c36186c10e020ac474f80fb03b20ae422f934e817f000c78380d904be023c77a82b507fa0c8cb7a83af05d2034c13f8f9d1d3d023e2b7974680b33a0c00280030e061c047838eeb08963c8412f80d90076023c293850b07523aec7918059017d023e22580051dd61894029802509aa4bdcba392ff2f01017625084a523b9014e741805300ba189400186ad0d5603b421b843d0c863c841458f1f1e0e0b5c1e6825f01b24d04392872d0f6a1e3c20e913509363c8c795808f111e03d476d40ed800a3baa029c0051dd63a0c0298f210076)) (q (ReplayFast.packedGroup 6 0x52d40908a9e81cf362c1b88d0081bf016406cd57701b224ac03980671076200c458821302f2037609e8b0681b324ac0398067107246dc41d881710060c8c1d7812501b255dc2fc88b1042605e474a86c90cce5bdc0eb93df2e2a16bc0d681fd08a21c6427490b281b3049403980671076200c5ed88b11959035e4338b34814f084c0bc80cf28e2086c05340d3823e52542af94aa819f3d9c69d40bf8cb20142025c65b0bbe012c2f340bd8afa001a05bc527016e35d44fc8df70d9e02f4376884110861c743fe96a7236a249caf586690cd6068406e85b9015d02f62b68ad4816f0f845bf837f19fd00a60338839236e210438e8323016e366c4cf86670d925a2cb5988dd0e1a16d41d882b7005102de1ba8371165902c633390c103da37ac25d8248815b02c40568e1d004e3dfc1898357001a02dc37280bd1cb607b405f85a90afe13dc96a939d203a2ad458640bf9c8a019c42187fd1c761b344fa83231cba4eec4eb90c1276a47dc162802d0cee037cbed823c816f02dc05ed52f1aa502de72983131cb6019c41d8839102e46dca058e5c815b02c40568db7015a0c4ca978e2d00ce008c41d88391c4a5abc71740adabc2101405683971c6d02b60569505016e501c1cb9463080a5ebc35990f8816f231499e80a9167902c672b8e29118a13c41bf8bc4815b3dfc18981272825028e0b687b6813f08047e1400380060432048c0032445023e0018c10811b000c797407f8006462a03ec0030c4d01ee00194b880f3000c4af4075800648e2030c00329b50176001941480b7000c8f0404b800617a2022c0030d7d00363eb800c807b1b6cbeb400da7b615fc1ff93c300964c8c00684d72b5604f40308075248a555402e400d80b65854b0993db0afe01140259323007a01ecae38cb300f20e040068cb70b8e328203cccb32b8e2c6c07f96e315fd00f602d96152c264f6c2bf80450ab2012c99180730de620e442191b70ffa327c01e8079281e2eda03dce5b1cb2391c71e8bb90b8e397a03cc03d193e0e04ad08ca680eb04d44c2406183d613b202ec1e306a6027a02dc4f707fe4f0c2d6932300b64974030844909520172030c4f707fe4f0c2d6847500bb091c2cf405ba7b615fc022804b0b5a4c8c0a6888307fe0d4402e865d04b2324c02d821500fe554202ed3db008a012c1a895ab0afe16b4991814d07fe4f0c8be90af000613dc374805d0cf64cdc313918323224a7c2899131079a1aa488381f10282080a025c04b09ae584c03a80610fae03ea030c075118a0d540304075a7b60ffc27b93c300ea584cb1d8c17160d01d60259613267a08ac00e8b0706262f24a03962923f659245724061a646136a025d61326461f5c8a6804b2c2a03ec583831302f5012e1ff8175278616b4991805d0096112408292991309012e1ff817509ee4f0c2d6932300ba1124025963a80bb13dc2548d03095e46ca02dc919090e110c9ec40598006485202bc12100a73fc4378405180061c1a026d2c309e20dfc0e28b4a808f2a0c58395772816598a01fcb1d162a357c582403d80e61bac5cd8381001900ee2758557103d00e61ca81d10f4a018201ad28f27ce5b6a016c3b32b5100a61ca87a501b500969498839236e210438e86c927be5accb4596a307260e440d2402180064702008c6572876135cb0a840121ee5e62007c65f00173cd4003400586460242001c00500061c0c36186c50e0204bc00580ef258a003a005c7030d8a04bc00580030e021a547968f071e4a3aec3448e02801f1d3c75d8c0b1dd5002e00286c30e02002c026822b26c208047c6400b801e002c36086c51561003e362812f0e02000c00782b100161b0c36081d48017001400580eb25da004400280030d861c043a782731dd500467898005001603ac00187030d861b0438080110e9e4974bd18355057212242218f2880230044331929310821c7401085590022001400592ed00061aac36086c50e021abc41b80a3282e153415882ab09620b4c44b40218ab2001435586c10d8a1abc39c84b509c210e42a6868b15c1004633185af11ba000c380800500164bb407581b511e60aac362801100424bbc023402194ae15ac64a4011802200140058021247a3ada010c0030e02001400592ed01d606d447982ab0b5e070c36180288023000c380800500164bb407581b511e60aac2d781c30d86009400880210053178c7b8826a804b198c46e402180061c0415586c500223c147748ef90502295c64a812118c9004636291590a15002e3628663001616bc00888dd10d1003e92e800480170014bad800b088610e40078f2b1e523c84295850a80175d6c00587030e023aec362892500333b5c76a818080235d6c007c7030e023aea005c0050e0617bc22185ec800b002c012800500061c0c380869b0d2a250497084e50031002e007800b00221ac43608021053a015a010c003001e3bf40088ef1056a39ec06c803b000a1a1c36186c5075e0bb43c6872925164d0401c8ee50e2e3aba007c6b1001e0da400580050d56004401280030e061b0438086af0d361a544f897730b3e4ef429d834700420d4403a400b8d6200b4002800b09c2009400886ab2eba06fc1a38028805b0094002800b09c21294bd3400f804a1654007808b004a001400187010d361a5427282d30229003e00786ad0d560044321802500a6) (q (ReplayFast.packedGroup 6 0x2b4114868d0d1615b412e84b9033605da023c817008d004e18985ff00f6004a014c02300e2501c1899753006e009c0009463031e1bac1348c9d025e019c41c91b71076205c1098201008e089c01480b3082100a63758497025e19ec0f6858700a641ac6938029165101c601380c12b3a0094000802700460ebc191806710821c7441c91b7006e01cc1bf80790cba019c41c91b716c249ec1b88c6b03ee22ec7b080710dfd01e65a98b612d1a49ea039c6eb030213c404d9599018239c42b386c91d0207dcb35968b294a5a34b598a930b6a130416e80c32c2a2c9202fd6a72d1a5b42025cd911b2a38ac34596a71bc607dc07340378002008c018802701ba00c4054811b160d008e0118001017624aa011c001004a24ac01b81e316a2008cafe959303ee4eba01bc0011256078c0338839236e20ec40b81951b0a0ddc01183131799009e2d180012a02009c541402d8cca238a014c37f11b5009e01380291255009e1d78029252620e48db88410e3a1b2400093c1004a1baca9d802701365acc9ef966b2d16496c16d82e705ba0e0c0d684911606247405783c306ea1e8c1a883230729009e014837f004d00a644d8000804f00049e0953b000200a405480910c320094013925b2aed009e00080a9004a1bac58b88cb03ee199c9768b1512d25c3c01340298a8e0002004c009272e0002004c5a500025404004402780260d42004c0010152593c27b85a5080a3d4c2914005a52620e48db88410e3a001492d82e1170646d45d54005961e2c446358b16800300040368c5a800300040368bba8003000403695e2800301b43758027013e00a41ab9293107246dc420871d0d9209fc01286eb2cd65accb45866727be160417382dd092206b400083950646071c0024001a52621043bc806d0f421e8c3b480af00c6017c0008009119e0dfc05b40278052009c0368079006e00b4b4e807900965dda016c07903c613840259387215225aa013c06d15ee009c014c06d0549009e0148027005a01cc03690f480e73dfc0c4402d827a078ca37865b0dd60c140168663270e1344272960b121a0bc44b597b3031a5d32016c1e30dd62caa013c0290cb64a4c4208807004a01b446a802703c62d1417b8d5f176627c4aaa97691eb212d4331867903f659a47c1886f1735009e0368029054a4a4c42187fd0d9201b403989ad11ba0e0c3318093171e009c0f68b9b0bb200b45b74093870601b42b3885b0bb20ecc5b7407380da16c45cd8027027a2e3c1828567042601b43648b2d032e289a014d293107246dc420871d0d9209fc0368025012601cc19180b11d0259acb59968b27be16042da82e705ba030c46780db00521e9427940c3a52621043bc806d06fe0dd41ca87a10f461da4057806300be000400480b78446098a058c06d0251027e3198bb680e71bac03984f100da57e2039c1e300da4a4c41c91b710821c74364968b27be01cc25a83830cc2169c7328875054a23444c6409380da2bda039c06d016e02c2012d2d700e6024c0128ae504fe027c01592932586210441c871d236e030c06c91bb2d4e037cb4596b30b9a0ec412688ff001a240a06fcc2d001a308206ccae5012601cc01592c3013e197c06c40c3812601cc5729293107246dc01592c3013e197c46e966b0186069a06cc1a70cce030e4f78c2c813f030c039809f0152084c0128567244e210c3fe88410e3a2b94364809300564b0c06c8913013630840cb83770495036636480250ace489c41c91b715ca024c039802b25863a0404f88410e3a09fcb46966b2d164f7cb5988ff0b6a13041d882b701a9030e039809f004a159c91388410e3a2b94049837f17e200ac04d968d2585027e0128567244e20e48db88410e3a2b9413f8093013e0dfc47b813d2586026c1bd824c813f2b9457388a1004a159c9138839236e210438e827f012604f49618afb06ee0932049c33d2161009601281df004a0dfc5f6402580e6009404993c12ef20cba049c093040a2bb2049d2c3004a501c1348093013e0ebc0128067107246dc420871d07020dfc47b8c0301362fcc2b0856b0499027e9618073004a019c420871d1076205c3ed8b0115ea2bec57890010a8e5a2c9d386a315de11840a78516812709a4961802500ce20e48db883b102e024c580962f15f5024e0398025013e05e408480930049027e2a3809386fe0cba039c06d2b8900960f1807303022b940368bf927824b0c5f58c0311ee0ebc13f8025013501ce03695c506fe0df457281e300624b0c1d78b0111422ba40128afa80db01cc06f83050426019c41d88031162564c033883b1006037c0bc821300da22c4305927b013e501a036c07301be036403380e9018603ac41e8093062603b407780f1224601b2078c6c9046503be6d7819481db5f846d640eb80ce20ec40194450d3a03aa061c0e900ce20ec3ed880301da030c1f594451f4a1a7418f889081db037c0bc80df00ce20ec401821311625af2036c0e901be36cc0368a9481d7019c41d83eb0c9a2242074c0df00ce20ec4018305042622c476985c281b3019c41d880301d2084c06c80df01d63e94033883b100622c42e183771b5903ae06c80671076200c0748213116236d2074c0df0609036606f817901b20bdca6580e92b320364a378f1b2eee07940be40e98426037c033883b2efa0fac40188b10b86) (ReplayFast.packedGroup 6 0x3d64128823102e46dc07a40f380260fac02940cb8196018416140f1aea60ab40278297121503ae6fd89cc816f0364042809f0cf641bc0368833223d02ae10c80ea81270dfc04496a30051021604180850151019e06b80b0807f019c333803e810b045c042408989e202061bf804a80e316942cc406d819e086c00480b680bf160c003400faa5e003a023c3bd03650116750884e8057157c16f4009801203dc278400980120164036400988be002402380ac804f158c7b14009815a00ac05d866d004e033c0368089001201140558011048226442ee8b992c8212ec25b84bf035a0af4122400980da00ac3438027019e004400480a100e21b4c0238081017603c4411805f0301011e03680930d0e0024050807109ee00ac07983e713da4e740c08559008d03ce0158027019e1a1c00480a100e21b4c07980108127009c067802b008a02ac00880ff00e21b4c27580930abe030207fc06d008a009c0678011005639040c084bb091903eeb61921d1379024e2fc851129121f741838232808f12ec7b1402780564e5c05680f709e2009c00485ff09e201b432f8093082e0244038865f088a4d74049818109763d8c2ac8a010c6a47ca013c0ad272e01b432f8011004e011c0488180808f02ec2fe802b0cda499402f8047104a208c18996ae800b17fc372800481f3105c05d40f781ae025a07ad00128124f7a040d1b70fe60202079c5f90c1e529c4008451236e4ec468140f189ee27b41f389090bba20042d787f31a061144a50801081df03bc221800681df110cb9b40ed84563e5a03bd25d0882110c03b404186fe008a018c041007e00ac10c803081d70dfc00940e986fe00a206bc2f713e25da406b82f70cb6037434d40a7819e364c053964081cf364c06fc37f0001037617b865b09a25d144b592f118b1035e32d8f592ed219e4a37955509a2033417b89f103f624341d3869120da013cb1f86bd0b41000600080d6819f000406740db8002051206cc0011a85030e00080fe8183000422b40bb80022f0205bc00103b102ce0008c7a816300044e040ad80022d8a055c00128e102a60008ab0813f0004730409780025832049c00113050226000897c80f700044734079800223b2039c0011b2d01c60008d2480db00046834067800237fa02bc00115fd014e0008b86809b00045d7404b80022f2a023c001199501160008d1680830004625403f8002380201bc0011b5100c60008e30805b00046c7402b80023542014c001179d009e0008c00804b00045d1402380022d32009c001172d004604d80012c0500260008d5108de13c2002c313008900060048023004e00040098011000a197c0189511042600a40158ed7004a5c646b986ef10761e4cb19812115910096013802b00520dc41bf8001002600440028025071a2ec433391bb0706197ca8884991c2900ae014837f0002004c0088005004a00ac949884110721c748db802d2d1a31acb0c961516f900b6000802300260044002802900564a4c41d87db06fe197c0189619295a07b41f39711172900ae1bf865f2a22084cb0c81ed0de620ec5a7879310d258ca014c001004e008c0098011000a0094375803109e2060401485670de620ec42088390fb61c748db802b0cbe5864a5691f91a4d00aeb0c9615022100a60138001000a06043758023006213c40098011004a197ca8882251a32199c8608f551a150096012961903d9009604d837f1af61bbc41d87db29b2197ca5683e72c3247c45cf4005aaee2a0c9498839236e210438e8027160e00dc00080110bfe004c01296151cd200a4a9d800506fe04440c040299eaa07fc7f44011802200a437f8a92802300ac014801300460004012801100622d84020927a802335e4008826d108220e4403879b007e012c016804718de0c3465a404b995a32c4636899518f100fe01f83731b3e5aec6d1403f84da21044038d79005a57041b98066805700a4009802700460ebc00080250152084cabc802b006209ec1368841100e31dc01f804b06e60df46718d5f21c9012e1b98d551b4608ec261403f807e32c4636872118f100fe1368841100e00fc023cc7d1abe319a01fc26d1082201c1ba803e805709b441d88430ffa210438e80a9042601341b8838d0096159c1bf8057008e00ac4d18052808f355c4d4806c8057210438e802b008e3632036c26d10861ff4420871d100e014c03692a504963632036c02b00cf357c6d340539b3a092c6c5404d8dd609b4420871d030213c404d805f00563402023c8410e3a5a9c264866d140d00ae0fb8c1305fe5512014c0270dd60004023802b04da210438e8807002600940298029009a010416382612d1a2042029c6eb0002011c015826d10821c74403801300460094014804d00820b1cb4584b51fb629cc2009712808307dc609804080530004023802b04da2104403867b01360dfc5de80890051011e0098025006e35e4b3195772a7600b601681f72c7100de01180010d0e195c0088775015202ac79c820f02ba06c4a138399121a0e6c0cc926d09164f3c1dc83bd1ff24144a209187012e4622014c013004a1bac097835120a6599495088691abe099a009c02700460004012806d0dd60c8c033883b108220e4421871d236e1d5401b807106ae0c4ca03839704d2004c33d9463005204bc64e8ed71c56415c8208063008e)))) (q (q (ReplayFast.packedGroup 6 0x72c00a4025a0520efc5e140238002007c00c8051017a008c013869f0cba0092013c001003e014400c80bd0046380c01395012542531c01495ed06fe200440191b7104a21a4635968d16f900a600f8015018a12ec014968b10d100a6000801f000e1564412882d24a61ff4b618b26804f000400f80191c0604bc003855914960b841be8015018a321425d882d0ffa176c110816b2cde51547da40258002007c7018a4b05c254bc097822b181644041be83bf060200540ad87308047000400f80550cb602fca638a4b25420df4062945b1c3e187a00fc05f0001007603a9126803739fca57400da9220002004c2770001001698a8001812e001400080ad0162584c27d4001800202cc0338005001a000400480c101420dc4044838d00e600dc06d801d004d0006058800900ce02241bf80008027031c91540058162002405680b106fe0014000801a800b001404b80b1010a0dfc009802300ae008418480530ef6226c0674005812e02c400280ac803b0e3425d802c8037025c0338088802f13ac369871880231ae42828942800b54bc00880052a5e3dfc00e4011aa5e3dfc1898017003e0044373801d09fa089c0474011802e007c00d952f01ae0e5ca03809f0012004413882691efe011435980eb01ce033a00bd52f01ae501c04f867b04e23c6c7bf8313003a061414f8091004a169400b4025825602a41178411106e161c8354005812e501c1388f1b1efe009411780050226140c0194025812e501c109800904d2035c11380cf00620042000c011012e01e4014804d004a002400080cf0082084c00e400186260002012c04d012e035c06180290022008c01f80251d6a21444018047019e01e400e82131161011e75a8853100a197c02b96cb017627bca5681af002500fe01480230daa013404b80d7018601e4008804704d2013c00e84fd044e012c385870d0b5e0e0c1b58367126600fc35b859907b626ca025c853100a012a027c0cf0022025c06b80c3008e09a4011802900f601e41d7827f003a084c02780bb27c208ec034404f842613f406785f900461b5403c86e300b61844a2489931002114425a84bb236e014c02786610b4e100c23f404f8e161c342d7838329a20d12023c029004601e40238819100a0074109804b1b26033a025c07900ae357c07c404783ae59fc07c80ce8083025c06b80c3005201e40088313280e09a4023802500821e54406967f039e02ea023c097280e09a478d83131d6a00740c288511bf6205c281805d2cfe02ea020d40704d2028400980c1015215a419086a50d4e50bc800403f811606142c6858f003a37ec300803f07a6417201fc60107f20f9200ec097003a0e6c0c1836b01ae02d4064804f04d2002406c80d50022033c03680319b260dfc061401d812e0074177839904de501c6e8401d812e012c2d1950100c6004406b80b7010a0084004801d1e36501c1cb84cb030a09a409985bd006213dc03888c10afe4072018c0cf0062029c333803f01564b0a00ec04b00c6011c2d180971ba20074020859f0b320d8c2de82a9112e252a020c0970b4602440428021075e0d5c228804106da0aa42ca935b047e17bc1dd884900fd010604b85a32a020044067800901ae09a41388fb926ee166c40685af00822154049401d8096018c04b80d70b46540405b80210d6a1ae400e96050b2e39b48e5836c803b13dc04b804b00c6011c6e885a3010a035c1d78357003a4d4404a888d094e16742f78363077604bc154925d00ff0abc821401d9ba2035c2d19501016e008400e80cd03c2252a00ec6b90d6a168c05c85bd0b3a0d8c15480a5003a093c2148646808f025c2d18091125a0a6c2de940706ce011c26785ee80c7025c06b85a32a0202dc01086bd0d6e1aec1898063125a02342de85992c0a39b4323406386261adc35e809701ae168ca8080b7004201846e883610196167cb0281668097002404b80d700c60354025809f01bd012e04b800900c60c4c03f80590d7603a406b80d5010223e435b86bd00c203840258705205a0aac04e8365019a1d042d0404b812e035c00480630d6e1aec02c831301d2035435e806101c2020402580e50199020600886b70d7a035c496808d0102199c06f86bb0d6e18fc258932681bf033c33d80de81cb033c2cc97c50e8203d2070c0cf2c0a39b432380f48197167cb50859a80ff032c00f80630d7a002404b80e901fe016402580cd014a116c07082a88097025c06b935100221aec35b86bd00120354067804b055203941e383610b3e166c2288e6d0b5e493403f80ba80971af404b80d704d20d942cf859b08a24b9c9bb80a106fe2074025804d00a603cc37d40ff8e0a169c8168dc3014a0d7c83340cb803e025c06b806300120c4c07480d500b2004418d86b70d7a24b422d80cb0e0a16946e1808104d2199c05340cb819e1664be280cb01eb027c06fc0df223d03861b2859e81ab1aec18c831b1399018e04b80d70012020404b800901fe004403197c7019e0dfc000c66700ae0004af68d930ffe09a411994070daa008a031c011012e0ebc13f80bb00c6033c32f86d10cce4d74a1d94f5081222dc6e1818504d20da478b967e80c702ec2fe86d101ea199c1ab82330ffe201413e8ebd1162551434687c728ae018c15a94b701c2123c3c680d50ede0e4caaf40ff81d2002207bc5f90a19) (ReplayFast.packedGroup 6 0x10476b80070ab2011471080871c35011600085270006007c0208ed7097600a40128349002e001c2ac803d14ee1b6c02385d50ff21fec02288030fd2087c3e340478006007c020817f1dad01160008025002e007c001821b069229dc3fc880311622ab201ec0010052005c10d80250082007c003852700061a1c1a4803d026e05044c78045222a110c21b8c311f12443c44785332239011600080250692007c0018141131e04dc0148717008a41940c8815f25da439a022c001004a010400386870692110c21b8c310e62253c1df888f030e4ee201ec0010052005c10d80410d0e00941a48007003e00f438b957d02b242e42218c311ede1cc44a783bf030d00f600080410d0e00941a4911521120b8c0ad4029803e000c00dd70b002d003e0008007004a0d2437a862500fa0a0a001c001004a0d240038017003e000c04281230242158400d800f0052197c00582170032099c50f8d35145212ec89e843d0c364a842fa803b8cca4992014c0010036005c00181210ac2007c0428123000e15641d78019143e2184a6383eb09a61fe4412824a801f003c001401b802e000c09080591429003e00f8049002d000e00b837f006e0114001801b001d002e00080250692002a00dc0010cbe00941a48007005202f479a8001004a0d2400b8b470d520c2400d881e80530004012801f025e4d7434383490c4a094c1418b490cca19ec837400f800200a400b800f15f62be42fe803b017a2bca014c001004a0d24574401b80021f8c3cc801706421d5c3ec879b000e156401e40038002005c0038559008a00a4a4287df0fea0dfc012834900060c24574801b1689000e0008017000e15640228029290a1f8c3cc87570fb21e6c19080bd0002009400f812f002e0dfc00383490dea011c0258ae9007605042fa8003202d012e00080250692005c0038559295e2d1401ec1412dca00f2014c6a709d600a4023c001002e0dfc003855915e652bc5cd4045806e0004012801716ca15841bf8349000e156400f812f14320c24a578afd001e082469a903e8083020c00040378002020c00080bd142a000400b837f06fa00941a48b0516222c3c9048b1c80670a146b74025800254bc006801f006659940a7808504ce251400680e3004900d600b801f154a04745c54033803e04bc828403186fe005a016d609002d00960fc8254802f000400b8025002a020c0c0801f19f200c468482851649005e0008017005a015401b402d800200d404d8031002a020c0c080070ab200b4043952f006500b6000803500620054041802d030100d60008017013600c40418181003e001c2ac8d0f00aa34540438d18802f000404d80310106060400f80070ab2005c68c80871a2a11a400080310106060400385592aaa5da425a8142802f000404d8031002a020c0c0952f002e00ce0198b36802f000401880070ab226fc3ed87f90fb21f9404181812a5e0fac0d584eb0bf2005436985b1006a164400b85d523fa175c29b82c5033e19dc1ac80fd03ea0c4425e893f015d00c60008015003e009401480070ab2342c67d803100aa347404d8b29007f047c07b4031800200a40128cfb01060604691952f197e026c01886a90bfa19949328bf4806300a401883e7003e342c0128cfb07d63474a56865f126d00c60148d23000200a40038015010606040128cfb0976007c685855901f62ca2012c0010052007c0128015025e00c401b80552a5e4dfca1d85f52af2026c01f8d0b16521aa45fa8cbf023e0a0a01fc001002a020c0c08029003e00fc5938d1117e632f40e58141047643547fa909a807f000400a8083030200fc5998b2f0cca010201fc001002a020c0c080070ab2072ca4a80d30fbe331466488070dae199401f862c806f000400a8083030200a400f8d1d1a1e2cb41428d3c8063000400a808303020094014801f2c2a54bc68e8d0f165a00c466140258002009400f8083258e27c4935952f03020054097866328b600a401b8b290083152c59b40378c1608ac01481cb023e00cc035902f077e407a019c1cb050a034c6664025800200a400f8083030200540128d231a2a00b659982851a9d009600a801f025e00b401280331f0200da01fc11f039652543f193fb0eae14cc0b9403780025244041818100522ca4597938b166d00ce57380010106060400a802917ea0a14601402580020054041818100520d240128bf515ce2fac018c1cb01a500960008349000e020c0c0801f025e0054305845f005215640128b29163e13ac0a080310b5e5efc8fe90170fce1fa408c85fb0ff6175c0e1873124ba01dc7e8859501a241ca018c001002a00a45948349163e0504003801f025e020c0c08031038600cc85f87310ba2110c85c4033800200a4594800706921bd4041818102b2056cb5f8b8d2afa031c59b80610b623432018c001000e0d2437a8029006205640ad96bf171a3fd4abe80c700c216da018c001002a00a45948349163e05040418181217e16c459b402580020d24003801f025e020c2ac81cb023e0094814806f24ba336421d84430a420e044d28fc520be41944268d7e805b007c68c8001002a007c0148d0b164e020c0c085c7013500a605e8000804f00041a483bf03ca253cb2140258002172c00f812f06923d5c012837f002a072c81480bd077e07947fa894f030d009681c80250436)) (q (ReplayFast.packedGroup 6 0x1994097906e808b00ac01a80810302074c0278011025e40a201cc02b001a007c0c0803503a60024012803919aa3a74ad640398022334a01ac02b001a01dc01b80710022017400f8181004a017c237854a805700ac018c01d003500ae03b801106e201ec1bb805d002e002c011805f00321b4c2d893e90ce619c49fd802b033e00e2009c6752fc219d401a86750cda198c00d806f003e004c0388031008e0094036805f00ba0a140294013803e0004008802324d601c402e805f0ab20114009804b29d21f7c3fa865500cd012e01d81cd00b1004e000805d0da2012c00a804d0bee143418e8012808b01440c0804500b617dc1c3400d80de006a005c00d0646002a027c081009d006e005800c80330ddc02f940100b9003600d800c802717dc02f804500ba13ac5af883107d6486432c804c801b01cc036800d00aa04bc8288073010a013c012966504ce006411d91310e7a0954434800321b2020c0094085825e013c0a780852045015603a8072800721a413383890112000c342805c8027004c16a9174809300541bb8048807b314401e400380060a42000c0550001023600181c8805f000c017408b80065a72044c0032b85021e001892a810b000c51e408380062a22040d48d000101fe001920680fb000c9d7407b80063b6203cc0032bb901de00195e080eb16140004073a3a20002038d20d000101be370800080db160c000406b800636ca034c00316d9019e0018dc680c7000c5b8406180062de202fc00316d5017600181f280b7000c6d540598006339202bc00316dd014e0018b7480a3000c6de404f8006079a026c003150d012e0018a8c8093000c50e404780062a42022c0031515010e0018a8e8083000c54a403d80062fba01dc00319d900de0018cf6806b000c60e403380063062018c0031b8100b60018dd48053000c6e2402780063a62012c57d0001008e9088000803f194c000401dae0a0002003c007164d006e9f18000802f000cafe40118002000c2c185f0801f000c5b3400b80060d2a003c00306f607ca001c01706fe007c0018b93000202f400f80031716006c02a8b8f0046020c76b800f003a001c2ac943928b6200c2a040038002006c0078055002e000c184801d003e020c05e800b000e009437a8559025a28945118a27146237bc27586db0b62198ca44813b203617d496f8a28801f00041098055001e0042001c001004a0d2400f8267010604bc0058003000e005c1bf8b392ce22d2c96395552ed2196c06e800f0886134427284372c163efc01380f0803b007c00e801b05ee516c00e801b05ee00da00dc003002e00ec00d8033006a00c490496d6803b0074014802c8067000405e80032dbe005a00ec001000e0074221843b24ba020c00f812f0006005c00c803b1f8a0154aaa8bdd045640d4819837f008500b60008007003a10ec0128349171a110c92e80bd003e04bc0018869006a3f1402a89f12aaa09cc1159005206a40cc4358042805300040128007003a110c0148349002e00b401895552ce100c600080bd000600941a48032805b00040128007003a110c1a48b8d24ba02f400f812f0006005c01680551c063f149cb803108ce0dfc8088a2d02822e82018c003170a005a016c001000e00742218029000600b401885a70d3e54ea018c001017a000c00b801f2aca4824b6f402d8002005c003801d0886007c4f8955506fa0dfcaae4029803e006caaa945a8047007cae88016803b007c00b8029005a00745aa8001003a020c018959c803b00040128083003a1af41a4901500160db41b380410b1a008a018c0170132000401880250692001c00b855927ee01043f183c716ca1d5c0e1817302822ce2018c001004a007435e8349202a00f4020836700610106012801f025e002c9338bc2807b000405e8693002d00c600080bd1ec100760008083000e00941a486f5003a0794030402d800200941a490150006001c37a83b9011a1af41b3878516c100a600f8029005a006c17b945a805b007c097800b000600b47018f970076084c0188034807700040418003175a005a01ac0032be6005a018c001017a000c0128349006200ce5a58033150100c6000801f0006380c05e80172c661e5c3f093f72dbd00b6000801f025e002c00b805505ee012407640298002007c04180bd004a04bc0058003000e005c2ac96431c060064011805513e21c148bc8869298e1a6c33184b51ec600d41f581210246287a00dc01f000600b2008d329002d003e00082f7004a5554077800b0692356c696400b95ca002c007803115dd003e00192c72585002e00192c308be002c0078ae52ed2196c17b96350cc609a4008904f0b750046000800325860154ae2400f802e0dfc57d400b803e006a001c00b003e00a40018031272e2dea005c003003e005c007800b2e15003e0008003003e00941a4979f002d002e001801f28b600a432f800b0076007c014865f001604bc0018017253a274c7118011001d00ee001801f00823b5c00b837f172217f401d4029800200a4001801f18a6516a014c001017a0004001801f008a005c0208de1004a3b5c014821b0692359454b8ddd007a1b6c6f385b12dba378a022c0010052011402380bd0006007c0208ed70976383400080170436264c001801f017a381a023c001008a000c00f80bd1c0901160008003003e) (q (ReplayFast.packedGroup 4 0xfa41f7804110a2203c36880130e1618b400a800f09d64fd200ac30b09de1c62006c007001219540038009001a157c2b4821b296a08642fb880910161f843cc832106ee1a9c350830b0a2e0fa41f7800f0dbe00a4010806a801b086c0068654801f214440780130e1618b4317849b00ca08dc051841a801b202440587e10f3254b2004c0070ac2048400692d70026008c00f8011000e4b5c00c9784800f001c000c0030002022a003c0030036004400b80070046003c004801d002a0604234837918ba315c009854a802f2a0c003c031002a060432d8023001200340388017000e4aba007c017000a008c0408181002a021c32d8007255e0022003c0110012074c2ac85b12432175c3ed87f7236e3ad4331926b000e5b6c0074009810e0024005c0010005002601d80370012004402e855900ea009400180150302017c32d92190a961f6c33196db24d60162001c003002a0dfc02480038022000c0158121004d000e0118011001600ac0188181000621a40038e03005e047c01a8b28800700440014035866e026a005c00b002200ac01a818110d2001c08f85690072008c594403988aa057c9f640358056004400e8266805700ac01e804500fa01dc015809b008a011c46d803900360c4cb5c82e50069011e008804500ee00ac6a2809b0cf6) (ReplayFast.packedGroup 3 0x16001c1bb8007000a0004001801124d6008c0408663011201e400c807a800b000c003807f0012003c003865b002600040028559002a016c0068068802b0044011805f00ba47c43ed921900c201ac016803f00810006000807c80270044011805f0012003c02e800707d6023402d855b24321f6c40f804c801f0204000800706fe018a006c01100ba048c10c80328013001c1bf8056800300040088007004e002400395cf00190026003800d02422d9400d8007001a002410d831302420ddc30a8042801b001c004800d043652d42fb86551002202440587e10f320c841bb86a70a2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35158 : (runProg 6 (evenMask 217) (s35158,get4 s35158 0) p35158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h78 h84 h90 h100 h109 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s35158 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3775,Z7037,(R u1 Z3 1)⟩,⟨(R u65 Z843 65),(R Z4706 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1750 100),(R (R Z5086 u84 84) u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2541 121),(R Z5752 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4011 u76 76),Z7203,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z4810 u76 76),Z1077,Z1077⟩,⟨Z1972,Z5244,Z1972,Z1972⟩,⟨(R (R Z2875 u117 117) u127 127),Z6018,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4147 u84 84),(R (R Z7520 u52 52) u116 116),(R u1 Z404 1)⟩,⟨(R Z1231 u84 84),(R (R (R Z4920 u78 78) u84 84) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2125 121),(R Z5368 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3204 126),Z6506,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u109 Z638 109),(R Z4307 u90 90),(R Z7751 u28 28),(R u109 Z638 109)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5007 u78 78),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2280,Z5510,Z2280,Z2280⟩,⟨Z3521,Z6795,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,Z7069,(R u65 Z25 65)⟩,⟨Z887,(R (R Z4741 u76 76) u78 78),Z887,Z887⟩,⟨(R Z1790 u36 36),(R (R Z5144 u84 84) u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2611,(R Z5778 u127 127),Z2611,Z2611⟩⟩,⟨⟨Z292,(R (R Z4049 u78 78) u84 84),Z7234,Z292⟩,⟨Z1114,(R Z4856 u76 76),Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z5296,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),Z6098,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z456,(R Z4191 u90 90),(R (R Z7576 u52 52) u116 116),Z456⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4938 u78 78) u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2186,(R (R Z5386 u90 90) u117 117),Z2186,Z2186⟩,⟨Z3339,(R (R Z6646 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z714 7),Z4399,(R (R Z7832 u52 52) u116 116),(R u7 Z714 7)⟩,⟨Z1590,(R Z5026 u78 78),Z1590,Z1590⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5582 u117 117),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3609,(R Z6841 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,Z7106,(R u1 Z41 1)⟩,⟨Z938,(R (R (R Z4764 u76 76) u84 84) u117 117),Z938,Z938⟩,⟨(R u100 Z1859 100),(R Z5184 u84 84),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2662 u116 116),Z5814,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4082 u78 78),(R (R Z7292 u52 52) u116 116),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R (R Z4875 u76 76) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2050,(R Z5320 u90 90),Z2050,Z2050⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6178,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z503,(R Z4254 u90 90),(R (R Z7628 u52 52) u116 116),Z503⟩,⟨Z1390,(R Z4957 u78 78),Z1390,Z1390⟩,⟨Z2226,(R Z5409 u90 90),Z2226,Z2226⟩,⟨Z3386,Z6731,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z751 71),Z4531,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1653 u94 94),(R Z5049 u78 78),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2432,Z5635,Z2432,Z2432⟩,⟨Z3661,Z6888,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3973 u76 76) u78 78),Z7159,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4789 u76 76) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1925,(R Z5205 u90 90),Z1925,Z1925⟩,⟨(R u126 Z2818 126),(R Z5864 u117 117),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4108 u78 78) u117 117),(R (R Z7459 u52 52) u116 116),(R u7 Z344 7)⟩,⟨Z1195,(R Z4901 u76 76),Z1195,Z1195⟩,⟨(R u100 Z2073 100),(R Z5338 u90 90),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z3048 121),Z6358,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z548,(R Z4287 u90 90),(R Z7696 u28 28),Z548⟩,⟨Z1485,(R Z4976 u78 78),Z1485,Z1485⟩,⟨Z2248,Z5437,Z2248,Z2248⟩,⟨Z3470,Z6752,Z3470,Z3470⟩⟩,⟨⟨Z804,Z4602,Z804,Z804⟩,⟨(R u65 Z1703 65),(R Z5068 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2485,Z5711,Z2485,Z2485⟩,⟨Z3713,Z6955,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3782,Z7042,(R u1 Z10 1)⟩,⟨(R u65 Z851 65),(R (R Z4719 u117 117) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1754 100),(R Z5104 u84 84),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2556 u117 117),Z5758,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4015 u76 76),(R (R Z7213 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z4829 u76 76),Z1082,Z1082⟩,⟨Z1976,Z5266,Z1976,Z1976⟩,⟨Z2888,Z6042,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z422 65),(R Z4162 u84 84),Z7535,(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z4924 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2138,(R (R Z5372 u90 90) u127 127),Z2138,Z2138⟩,⟨Z3231,(R Z6534 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z653,(R (R Z4312 u90 90) u127 127),(R (R (R Z7761 u28 28) u52 52) u116 116),Z653⟩,⟨Z1560,(R (R Z5011 u78 78) u127 127),Z1560,Z1560⟩,⟨(R u109 Z2325 109),Z5532,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3545,(R (R Z6804 u52 52) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R (R Z7080 u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4746 u76 76) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1797 100),(R Z5150 u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2629,(R Z5783 u117 117),Z2629,Z2629⟩⟩,⟨⟨(R Z297 u78 78),(R Z4055 u78 78),(R Z7250 u28 28),(R Z297 u78 78)⟩,⟨(R Z1123 u94 94),(R Z4862 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2016 71),(R Z5303 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6118,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z466,Z4215,(R (R Z7586 u52 52) u116 116),Z466⟩,⟨(R Z1364 u28 28),(R (R Z4943 u78 78) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2191,(R Z5397 u90 90),Z2191,Z2191⟩,⟨Z3353,(R (R Z6694 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z722 7),Z4409,(R (R Z7848 u52 52) u116 116),(R u7 Z722 7)⟩,⟨(R Z1603 u127 127),(R Z5037 u78 78),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2386 126),(R Z5586 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3620,Z6852,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R (R Z7126 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z943,(R Z4773 u76 76),Z943,Z943⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R Z5191 u84 84) u127 127),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2732,(R Z5842 u127 127),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z331 71),(R Z4087 u78 78),(R (R Z7341 u52 52) u116 116),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z4886 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2057 100),(R Z5324 u90 90),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z3019 57),(R (R Z6286 u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z517,(R Z4263 u90 90),Z7639,Z517⟩,⟨Z1427,(R (R Z4962 u78 78) u117 117),Z1427,Z1427⟩,⟨Z2233,(R (R Z5413 u90 90) u117 117),Z2233,Z2233⟩,⟨Z3422,Z6735,Z3422,Z3422⟩⟩,⟨⟨Z770,(R Z4551 u127 127),Z770,Z770⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5053 u78 78) u117 117) u127 127),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2452 u127 127),Z5640,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3672,Z6904,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3978 u76 76) u84 84),(R (R Z7168 u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R (R Z4794 u76 76) u90 90),Z1023,Z1023⟩,⟨(R (R Z1945 u46 46) u54 54),Z5215,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2828,(R (R Z5871 u117 117) u127 127),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z364 71),(R Z4114 u78 78),(R (R Z7484 u52 52) u116 116),(R u71 Z364 71)⟩,⟨Z1203,(R (R Z4906 u78 78) u84 84),Z1203,Z1203⟩,⟨Z2083,(R Z5343 u90 90),Z2083,Z2083⟩,⟨(R Z3069 u127 127),Z6386,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z555,(R Z4294 u90 90),Z7723,Z555⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z4981 u78 78),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2255,(R Z5463 u127 127),Z2255,Z2255⟩,⟨Z3491,Z6757,Z3491,Z3491⟩⟩,⟨⟨(R Z808 u78 78),Z4616,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1720,(R (R Z5072 u84 84) u127 127),Z1720,Z1720⟩,⟨Z2495,Z5718,Z2495,Z2495⟩,⟨Z3719,(R (R Z6980 u52 52) u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,Z7048,(R u1 Z16 1)⟩,⟨Z859,(R Z4732 u127 127),Z859,Z859⟩,⟨Z1758,(R (R Z5111 u84 84) u117 117),Z1758,Z1758⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5769,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z247,(R (R Z4034 u76 76) u117 117),Z7219,Z247⟩,⟨(R u30 Z1090 30),(R Z4835 u76 76),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1986 7),Z5271,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2914,Z6058,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z430 65),(R Z4172 u84 84),(R (R Z7555 u52 52) u116 116),(R u65 Z430 65)⟩,⟨Z1256,(R Z4930 u78 78),Z1256,Z1256⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5377 u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3317,(R Z6554 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u30 Z664 30),Z4334,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u30 Z664 30)⟩,⟨Z1571,(R Z5016 u78 78),Z1571,Z1571⟩,⟨(R u109 Z2332 109),Z5548,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3559,Z6815,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,Z7086,(R u65 Z33 65)⟩,⟨(R Z915 u90 90),(R (R (R Z4750 u76 76) u78 78) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1845 100),(R Z5158 u84 84),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2637 u52 52),(R Z5788 u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4060 u78 78) u90 90),Z7258,(R u71 Z318 71)⟩,⟨(R Z1128 u94 94),(R Z4866 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2022 71),(R (R Z5309 u117 117) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),Z6138,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4236,(R (R (R Z7595 u28 28) u52 52) u116 116),(R (R Z490 u76 76) u90 90)⟩,⟨Z1372,(R (R (R Z4948 u78 78) u90 90) u117 117),Z1372,Z1372⟩,⟨Z2204,(R Z5401 u90 90),Z2204,Z2204⟩,⟨Z3372,Z6715,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z736 71),(R Z4419 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u30 Z1608 30),(R (R Z5041 u78 78) u127 127),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2407,Z5606,Z2407,Z2407⟩,⟨Z3639,Z6870,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R (R (R Z7135 u28 28) u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R Z4778 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,(R Z5195 u90 90),Z1871,Z1871⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5851 u127 127),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4098 u78 78),(R (R Z7409 u52 52) u116 116),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R (R Z4890 u76 76) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2062 100),(R Z5329 u90 90),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z3029 57),(R Z6310 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z535,(R Z4274 u90 90),Z7674,Z535⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z4966 u78 78),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2238,(R (R Z5417 u90 90) u127 127),Z2238,Z2238⟩,⟨Z3428,Z6741,Z3428,Z3428⟩⟩,⟨⟨Z776,Z4570,Z776,Z776⟩,⟨(R u1 Z1672 1),(R (R Z5057 u84 84) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z5644,Z2463,Z2463⟩,⟨Z3689,(R (R Z6915 u52 52) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z155,(R (R Z3987 u76 76) u90 90),Z7184,Z155⟩,⟨Z1054,(R (R (R Z4798 u76 76) u90 90) u127 127),Z1054,Z1054⟩,⟨Z1951,(R Z5221 u127 127),Z1951,Z1951⟩,⟨Z2833,Z5962,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4119 u78 78) u127 127),Z7494,(R u71 Z368 71)⟩,⟨Z1212,(R (R Z4911 u78 78) u84 84),Z1212,Z1212⟩,⟨(R u57 Z2097 57),(R (R Z5348 u90 90) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6414,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z564,(R (R Z4299 u90 90) u117 117),(R Z7734 u28 28),Z564⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z4986 u78 78),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2268 u36 36),Z5488,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3503,Z6764,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z814 1),Z4667,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u36 36),(R (R Z5077 u84 84) u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2505 u128 128),(R Z5724 u127 127),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3753,(R (R Z6990 u52 52) u116 116),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,Z7054,(R u65 Z20 65)⟩,⟨Z877,(R (R Z4736 u76 76) u78 78),Z877,Z877⟩,⟨Z1782,(R Z5120 u84 84),Z1782,Z1782⟩,⟨Z2605,(R Z5773 u127 127),Z2605,Z2605⟩⟩,⟨⟨Z270,(R Z4039 u76 76),Z7224,Z270⟩,⟨Z1105,(R Z4850 u76 76),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5280,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6074,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z444,(R (R Z4186 u84 84) u127 127),(R (R Z7562 u52 52) u116 116),Z444⟩,⟨(R u121 Z1279 121),(R Z4934 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5381 u90 90) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3323,Z6586,Z3323,Z3323⟩⟩,⟨⟨Z705,(R Z4367 u127 127),(R (R Z7825 u52 52) u116 116),Z705⟩,⟨Z1581,(R (R Z5020 u78 78) u127 127),Z1581,Z1581⟩,⟨(R (R u109 Z2342 109) u125 125),Z5570,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3570,(R Z6829 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R (R Z7093 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z924,(R (R Z4758 u76 76) u84 84),Z924,Z924⟩,⟨(R u100 Z1851 100),(R Z5178 u84 84),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2658,Z5802,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),(R Z4067 u78 78),(R (R Z7285 u52 52) u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z4871 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2038,(R Z5314 u90 90),Z2038,Z2038⟩,⟨(R u121 Z2961 121),Z6158,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z496,Z4247,Z7619,Z496⟩,⟨Z1378,(R Z4952 u78 78),Z1378,Z1378⟩,⟨Z2219,(R Z5405 u90 90),Z2219,Z2219⟩,⟨Z3380,Z6719,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z745 71),Z4459,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,(R Z5045 u78 78),Z1637,Z1637⟩,⟨(R Z2427 u45 45),(R Z5616 u127 127),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3645,(R (R Z6879 u52 52) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3899 u78 78),Z7148,(R u65 Z70 65)⟩,⟨Z971,(R (R Z4784 u76 76) u90 90),Z971,Z971⟩,⟨(R u109 Z1902 109),(R Z5201 u90 90),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 Z2812 126),(R Z5858 u117 117),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4103 u78 78),(R Z7444 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R Z4895 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2069 100),(R Z5334 u90 90),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z3033 57),Z6338,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4279 u90 90),(R Z7690 u28 28),(R Z543 u76 76)⟩,⟨(R u30 Z1448 30),(R Z4972 u78 78),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨Z2242,Z5429,Z2242,Z2242⟩,⟨Z3446,Z6748,Z3446,Z3446⟩⟩,⟨⟨Z782,Z4584,Z782,Z782⟩,⟨(R u65 Z1695 65),(R Z5062 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2479 u64 64),(R Z5651 u127 127),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3707,Z6932,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3998 u76 76),Z7198,(R Z164 u36 36)⟩,⟨(R Z1073 u117 117),(R Z4804 u76 76),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1963,(R Z5231 u117 117),Z1963,Z1963⟩,⟨Z2858,(R Z5990 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4126 u84 84) u90 90),(R (R Z7510 u52 52) u116 116),(R u1 Z389 1)⟩,⟨Z1224,(R (R Z4916 u78 78) u84 84),Z1224,Z1224⟩,⟨(R u121 Z2117 121),(R Z5363 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6478,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z599,(R Z4303 u90 90),(R Z7742 u28 28),Z599⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z4990 u78 78) u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u100 Z2273 100),(R Z5502 u127 127),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3512,Z6789,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z825 1),(R Z4689 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1741 100),(R (R Z5082 u84 84) u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2512 57),Z5744,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3759,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,Z7038,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z4711 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1751 100),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2542 121),Z5754,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4012 u76 76),Z7204,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1078 30),(R Z4815 u76 76),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1973,Z5245,Z1973,Z1973⟩,⟨(R Z2876 u127 127),(R (R Z6022 u52 52) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4149 u84 84),(R Z7522 u28 28),(R u65 Z415 65)⟩,⟨(R Z1233 u84 84),(R (R Z4921 u78 78) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5369 u90 90) u117 117),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u126 Z3205 126),Z6514,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4308 u90 90),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u109 Z641 109)⟩,⟨Z1553,(R (R Z5008 u78 78) u117 117),Z1553,Z1553⟩,⟨(R u100 Z2282 100),Z5515,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3522,(R Z6796 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3826,(R Z7072 u28 28),(R u65 Z26 65)⟩,⟨Z889,(R (R Z4742 u76 76) u78 78),Z889,Z889⟩,⟨(R u100 Z1793 100),(R Z5145 u84 84),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2612 u116 116),(R Z5779 u117 117),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4050 u78 78) u84 84),Z7244,(R Z294 u78 78)⟩,⟨Z1115,(R (R Z4858 u76 76) u127 127),Z1115,Z1115⟩,⟨(R u71 Z2010 71),(R Z5297 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z6102,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z459,(R Z4192 u90 90),(R Z7578 u28 28),Z459⟩,⟨Z1341,(R (R Z4939 u78 78) u90 90),Z1341,Z1341⟩,⟨Z2187,(R Z5387 u90 90),Z2187,Z2187⟩,⟨Z3341,(R (R Z6666 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z716 7),Z4401,(R (R Z7838 u52 52) u116 116),(R u7 Z716 7)⟩,⟨Z1591,(R Z5027 u78 78),Z1591,Z1591⟩,⟨(R u126 (R u109 Z2377 109) 126),(R (R Z5583 u117 117) u127 127),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3610,(R Z6844 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R Z7108 u28 28),(R u1 Z42 1)⟩,⟨Z940,(R (R Z4766 u76 76) u84 84),Z940,Z940⟩,⟨(R u100 Z1862 100),(R (R Z5187 u84 84) u117 117),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2663 u116 116),Z5838,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4083 u78 78),Z7293,(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R Z4883 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2052 u36 36),(R Z5321 u90 90),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6194 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z509,(R Z4259 u90 90),(R (R Z7630 u52 52) u116 116),Z509⟩,⟨Z1391,(R Z4959 u78 78),Z1391,Z1391⟩,⟨Z2228,(R Z5410 u90 90),Z2228,Z2228⟩,⟨Z3388,Z6732,Z3388,Z3388⟩⟩,⟨⟨Z758,Z4536,Z758,Z758⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5050 u78 78) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2434,Z5636,Z2434,Z2434⟩,⟨Z3663,Z6897,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3974 u76 76) u78 78),Z7163,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4790 u76 76) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1928,(R Z5206 u90 90),Z1928,Z1928⟩,⟨Z2825,Z5866,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R Z4110 u78 78),Z7471,(R u71 Z361 71)⟩,⟨Z1197,(R (R Z4902 u76 76) u127 127),Z1197,Z1197⟩,⟨(R u100 Z2074 100),(R (R Z5339 u90 90) u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z3058 121),(R Z6362 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z550,(R Z4288 u90 90),Z7715,Z550⟩,⟨Z1487,(R Z4977 u78 78),Z1487,Z1487⟩,⟨Z2249,Z5441,Z2249,Z2249⟩,⟨Z3471,Z6753,Z3471,Z3471⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z4611,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u65 Z1704 65),(R (R Z5069 u84 84) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2487,(R Z5713 u117 117),Z2487,Z2487⟩,⟨Z3715,(R (R Z6957 u52 52) u116 116),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3783,(R Z7043 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),Z4723,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,(R Z5105 u84 84),Z1755,Z1755⟩,⟨Z2560,Z5759,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4022 u76 76),Z7214,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1084 30),(R Z4831 u76 76),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1977,(R Z5267 u127 127),Z1977,Z1977⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6046,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4163 u84 84),(R (R Z7544 u52 52) u116 116),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R Z4926 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2140,(R Z5373 u90 90),Z2140,Z2140⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6538 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z654,Z4318,(R Z7763 u28 28),Z654⟩,⟨Z1566,(R Z5012 u78 78),Z1566,Z1566⟩,⟨(R u109 Z2326 109),Z5537,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3546,(R Z6808 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,Z7082,(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4747 u76 76) u78 78) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1799 100),(R Z5151 u84 84),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2632,(R (R Z5785 u117 117) u127 127),Z2632,Z2632⟩⟩,⟨⟨(R Z298 u78 78),(R Z4056 u78 78),(R Z7253 u28 28),(R Z298 u78 78)⟩,⟨(R Z1124 u94 94),(R Z4863 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2018 71),(R Z5306 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),Z6126,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4219,(R Z7590 u28 28),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R Z1365 u28 28),(R (R Z4945 u78 78) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2194,(R Z5398 u90 90),Z2194,Z2194⟩,⟨Z3355,(R (R Z6702 u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z723 7),Z4411,(R (R Z7849 u52 52) u116 116),(R u7 Z723 7)⟩,⟨(R Z1604 u127 127),(R (R Z5038 u78 78) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2388 126),Z5601,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3632,Z6865,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R Z7132 u28 28),(R u65 Z63 65)⟩,⟨Z958,(R Z4774 u76 76),Z958,Z958⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5192 u84 84) u127 127),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2735,Z5844,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),(R Z4094 u78 78),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R Z4887 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2058,(R Z5325 u90 90),Z2058,Z2058⟩,⟨(R u57 Z3020 57),Z6294,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z518,(R Z4269 u90 90),(R (R Z7641 u52 52) u116 116),Z518⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z4963 u78 78),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2234,(R (R (R Z5414 u90 90) u117 117) u127 127),Z2234,Z2234⟩,⟨Z3424,Z6737,Z3424,Z3424⟩⟩,⟨⟨Z771,Z4554,Z771,Z771⟩,⟨Z1659,(R Z5054 u78 78),Z1659,Z1659⟩,⟨Z2454,Z5641,Z2454,Z2454⟩,⟨Z3674,Z6905,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3983 u76 76),Z7169,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R (R (R Z4795 u76 76) u90 90) u117 117),Z1044,Z1044⟩,⟨(R (R Z1948 u46 46) u54 54),Z5216,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2829,(R Z5872 u127 127),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z365 71),(R Z4115 u78 78),(R (R Z7486 u52 52) u116 116),(R u71 Z365 71)⟩,⟨Z1205,(R (R Z4907 u78 78) u84 84),Z1205,Z1205⟩,⟨(R u57 Z2086 57),(R Z5345 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,(R (R Z6394 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z557,(R Z4295 u90 90),Z7727,Z557⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z4982 u78 78),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2258,Z5475,Z2258,Z2258⟩,⟨Z3495,Z6760,Z3495,Z3495⟩⟩,⟨⟨(R Z809 u76 76),(R Z4618 u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1729,(R (R Z5073 u84 84) u90 90),Z1729,Z1729⟩,⟨(R Z2501 u128 128),Z5719,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3722,(R Z6982 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,Z7049,(R u1 Z17 1)⟩,⟨Z864,(R (R (R Z4733 u76 76) u78 78) u84 84),Z864,Z864⟩,⟨Z1763,(R Z5112 u84 84),Z1763,Z1763⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5770 u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z267,(R (R Z4036 u76 76) u117 117),Z7220,Z267⟩,⟨(R u30 Z1093 30),(R Z4836 u76 76),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u7 Z1987 7),(R Z5273 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z6062 u28 28),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4173 u84 84) u117 117),Z7558,(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R Z4931 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5378 u90 90) u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3318,(R (R (R Z6562 u28 28) u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u30 Z666 30),Z4350,(R (R Z7792 u52 52) u116 116),(R u30 Z666 30)⟩,⟨Z1572,(R (R Z5017 u78 78) u117 117),Z1572,Z1572⟩,⟨(R u109 Z2334 109),Z5549,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3564,(R (R Z6816 u52 52) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,Z7088,(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4751 u76 76) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1846 100),(R Z5163 u84 84),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2638 u52 52),Z5796,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4062 u78 78),Z7261,(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R (R Z4867 u76 76) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z5310,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z6142,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4239 u117 117),Z7614,(R (R Z491 u78 78) u90 90)⟩,⟨Z1373,(R (R Z4949 u78 78) u90 90),Z1373,Z1373⟩,⟨Z2207,(R (R Z5402 u90 90) u127 127),Z2207,Z2207⟩,⟨Z3373,Z6716,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z739 71),Z4434,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u30 Z1609 30),(R Z5042 u78 78),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2409,(R Z5607 u127 127),Z2409,Z2409⟩,⟨Z3641,Z6874,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R Z7136 u28 28),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R Z4779 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1893 u45 45),(R Z5197 u90 90),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5854,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4099 u78 78),Z7419,(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z4891 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2064,(R Z5330 u90 90),Z2064,Z2064⟩,⟨(R u57 Z3030 57),Z6314,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z538,(R Z4275 u90 90),(R (R Z7676 u52 52) u116 116),Z538⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4968 u78 78),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2239,Z5425,Z2239,Z2239⟩,⟨Z3434,Z6744,Z3434,Z3434⟩⟩,⟨⟨Z777,(R Z4576 u117 117),Z777,Z777⟩,⟨(R u65 Z1689 65),(R Z5058 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R Z5647 u117 117),Z2472,Z2472⟩,⟨Z3690,Z6918,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z158,(R (R Z3988 u76 76) u90 90),(R (R Z7186 u52 52) u116 116),Z158⟩,⟨Z1060,(R Z4800 u76 76),Z1060,Z1060⟩,⟨Z1952,Z5222,Z1952,Z1952⟩,⟨Z2834,Z5974,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z369 71),(R Z4123 u84 84),Z7497,(R u71 Z369 71)⟩,⟨Z1217,(R (R Z4912 u78 78) u84 84),Z1217,Z1217⟩,⟨(R u57 Z2099 57),(R Z5349 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6430,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4300 u90 90) u117 117),(R Z7737 u28 28),(R Z569 u28 28)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z4987 u78 78) u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2269,Z5491,Z2269,Z2269⟩,⟨Z3505,Z6775,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z817 1),(R Z4671 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1735 u36 36),(R (R Z5078 u84 84) u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2506 u128 128),Z5733,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3754,(R Z6993 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,Z7055,(R u65 Z21 65)⟩,⟨Z879,(R (R Z4737 u76 76) u78 78),Z879,Z879⟩,⟨(R Z1787 u36 36),(R Z5121 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2607 u116 116),(R Z5775 u117 117),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z272,(R Z4042 u76 76),(R (R Z7225 u52 52) u116 116),Z272⟩,⟨Z1106,(R Z4853 u76 76),Z1106,Z1106⟩,⟨(R u7 Z1995 7),Z5283,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6082,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z450,(R (R Z4187 u84 84) u127 127),Z7563,Z450⟩,⟨(R u121 Z1280 121),(R Z4935 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,(R Z5383 u90 90),Z2177,Z2177⟩,⟨Z3326,Z6590,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z707 7),Z4384,Z7827,(R u7 Z707 7)⟩,⟨Z1582,(R Z5023 u78 78),Z1582,Z1582⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z5576 u127 127),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3572,Z6832,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,Z7096,(R u1 Z38 1)⟩,⟨Z926,(R (R Z4759 u76 76) u84 84),Z926,Z926⟩,⟨(R u100 Z1853 100),(R Z5181 u84 84),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2659,Z5804,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z324 71),(R Z4068 u78 78),Z7287,(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R (R Z4872 u76 76) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,(R Z5316 u90 90),Z2044,Z2044⟩,⟨(R u121 Z2962 121),(R (R Z6162 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z497,Z4248,Z7623,Z497⟩,⟨Z1384,(R Z4953 u78 78),Z1384,Z1384⟩,⟨Z2222,(R Z5406 u90 90),Z2222,Z2222⟩,⟨Z3382,Z6720,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z746 71),Z4462,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1638,(R (R Z5046 u78 78) u127 127),Z1638,Z1638⟩,⟨(R u109 Z2428 109),(R Z5621 u117 117),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3647,(R (R Z6881 u52 52) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3911 u90 90),Z7154,(R u65 Z71 65)⟩,⟨Z973,(R (R Z4785 u76 76) u90 90),Z973,Z973⟩,⟨(R u109 Z1908 109),(R Z5202 u90 90),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u126 Z2813 126),Z5860,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4105 u78 78) u117 117),(R Z7446 u28 28),(R u7 Z341 7)⟩,⟨Z1182,(R (R Z4897 u76 76) u127 127),Z1182,Z1182⟩,⟨Z2070,(R Z5335 u90 90),Z2070,Z2070⟩,⟨(R u57 Z3034 57),(R (R Z6342 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4280 u90 90),(R Z7692 u28 28),(R Z544 u76 76)⟩,⟨(R u30 Z1449 30),(R Z4973 u78 78),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2243,Z5433,Z2243,Z2243⟩,⟨Z3452,Z6749,Z3452,Z3452⟩⟩,⟨⟨Z783,(R Z4586 u127 127),Z783,Z783⟩,⟨(R u65 Z1698 65),(R Z5063 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5652 u127 127),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3708,Z6933,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4006 u76 76),Z7199,(R Z165 u36 36)⟩,⟨(R Z1074 u117 117),(R Z4806 u76 76),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1965,Z5233,Z1965,Z1965⟩,⟨(R (R Z2872 u117 117) u127 127),Z5994,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4127 u84 84) u90 90),(R Z7512 u28 28),(R u1 Z398 1)⟩,⟨Z1228,(R (R (R Z4917 u78 78) u84 84) u117 117),Z1228,Z1228⟩,⟨(R u121 Z2119 121),(R Z5364 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u128 128),(R (R Z6486 u52 52) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4304 u90 90),(R Z7743 u28 28),(R Z621 u45 45)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5002 u78 78),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2274,(R (R Z5505 u117 117) u127 127),Z2274,Z2274⟩,⟨Z3515,Z6790,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z827 1),(R Z4691 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1744,(R (R Z5083 u84 84) u90 90),Z1744,Z1744⟩,⟨(R u57 Z2516 57),(R Z5746 u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3760,(R (R Z7025 u52 52) u116 116),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,Z7039,(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z4716 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1752 100),(R Z5096 u84 84),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2547 121),Z5755,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4013 u76 76),(R Z7205 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z4819 u76 76),Z1079,Z1079⟩,⟨Z1974,Z5258,Z1974,Z1974⟩,⟨(R (R Z2877 u117 117) u127 127),Z6030,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4150 u84 84),(R Z7527 u28 28),(R u65 Z418 65)⟩,⟨(R Z1234 u84 84),(R Z4922 u78 78),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5370 u90 90),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u126 Z3207 126),Z6518,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4310 u90 90) u127 127),(R Z7754 u28 28),(R u109 Z644 109)⟩,⟨Z1554,(R Z5009 u78 78),Z1554,Z1554⟩,⟨(R u100 Z2285 100),Z5518,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3524,Z6799,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3827,Z7078,(R u65 Z27 65)⟩,⟨Z897,(R (R Z4744 u76 76) u78 78),Z897,Z897⟩,⟨(R u100 Z1794 100),(R Z5146 u84 84),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2613,Z5780,Z2613,Z2613⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4051 u78 78) u84 84),(R (R Z7246 u52 52) u116 116),(R Z295 u78 78)⟩,⟨Z1118,(R Z4859 u76 76),Z1118,Z1118⟩,⟨(R u71 Z2012 71),Z5301,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z6110,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z460,Z4200,Z7581,Z460⟩,⟨Z1358,(R (R Z4941 u78 78) u90 90),Z1358,Z1358⟩,⟨Z2188,(R Z5388 u90 90),Z2188,Z2188⟩,⟨Z3351,(R (R Z6682 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z719 7),Z4402,(R (R Z7844 u52 52) u116 116),(R u7 Z719 7)⟩,⟨(R Z1601 u127 127),(R (R Z5028 u78 78) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z5584,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3611,(R Z6845 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R Z7118 u28 28),(R u1 Z44 1)⟩,⟨Z941,(R (R (R Z4767 u76 76) u84 84) u127 127),Z941,Z941⟩,⟨(R (R u100 Z1865 100) u116 116),(R (R Z5188 u84 84) u117 117),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R Z2664 u116 116),Z5840,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4084 u78 78),Z7294,(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z4884 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2053 u36 36),(R Z5322 u90 90),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6214,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z514,(R Z4260 u90 90),(R (R Z7632 u52 52) u116 116),Z514⟩,⟨Z1392,(R Z4960 u78 78),Z1392,Z1392⟩,⟨Z2230,(R (R Z5411 u90 90) u127 127),Z2230,Z2230⟩,⟨Z3390,Z6733,Z3390,Z3390⟩⟩,⟨⟨Z762,(R Z4539 u117 117),Z762,Z762⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5051 u78 78) u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u109 Z2438 109),(R Z5637 u127 127),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3665,(R (R Z6899 u52 52) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3975 u76 76) u78 78),(R (R Z7165 u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z4792 u76 76) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1931,(R (R Z5207 u90 90) u127 127),Z1931,Z1931⟩,⟨Z2826,(R Z5868 u127 127),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z362 71),(R Z4111 u78 78),Z7475,(R u71 Z362 71)⟩,⟨Z1200,(R (R Z4904 u78 78) u84 84),Z1200,Z1200⟩,⟨(R u100 Z2075 100),(R Z5341 u90 90),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z3059 121),Z6366,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z551,(R Z4290 u90 90),(R (R Z7716 u52 52) u116 116),Z551⟩,⟨Z1490,(R (R Z4978 u78 78) u127 127),Z1490,Z1490⟩,⟨Z2252,Z5454,Z2252,Z2252⟩,⟨Z3472,(R Z6754 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4614,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1706,(R Z5070 u84 84),Z1706,Z1706⟩,⟨Z2489,Z5715,Z2489,Z2489⟩,⟨Z3716,(R (R Z6969 u52 52) u116 116),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,Z7044,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z4727 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,(R Z5108 u84 84),Z1756,Z1756⟩,⟨Z2570,(R Z5760 u127 127),Z2570,Z2570⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4026 u76 76),Z7216,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1087 30),(R Z4832 u76 76),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1981 7),Z5268,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6050,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4166 u84 84),Z7548,(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z4927 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,(R Z5375 u90 90),Z2145,Z2145⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6542 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z657,Z4330,(R (R (R Z7764 u28 28) u52 52) u116 116),Z657⟩,⟨Z1568,(R Z5014 u78 78),Z1568,Z1568⟩,⟨(R u109 Z2328 109),(R Z5538 u117 117),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3547,Z6811,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3831,Z7084,(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R (R Z4748 u76 76) u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1805,(R (R Z5153 u84 84) u117 117),Z1805,Z1805⟩,⟨(R Z2634 u52 52),Z5786,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4058 u78 78) u90 90),(R Z7254 u28 28),(R u7 Z314 7)⟩,⟨(R Z1126 u94 94),(R (R Z4864 u76 76) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2019 71),(R Z5307 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),(R Z6130 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4230,(R Z7593 u28 28),(R (R Z488 u76 76) u78 78)⟩,⟨Z1369,(R (R Z4946 u78 78) u90 90),Z1369,Z1369⟩,⟨Z2196,(R (R Z5399 u90 90) u117 117),Z2196,Z2196⟩,⟨Z3357,(R (R Z6710 u52 52) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z725 7),Z4414,(R (R Z7851 u52 52) u116 116),(R u7 Z725 7)⟩,⟨(R Z1605 u127 127),(R Z5039 u78 78),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2391 126),(R Z5604 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3633,Z6866,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R Z7133 u28 28),(R u65 Z64 65)⟩,⟨Z961,(R Z4775 u76 76),Z961,Z961⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z5193 u90 90),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5846 u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4095 u78 78),Z7407,(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R (R Z4888 u76 76) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2059,(R (R Z5326 u90 90) u127 127),Z2059,Z2059⟩,⟨(R u57 Z3021 57),Z6298,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z519,(R Z4270 u90 90),(R Z7649 u28 28),Z519⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z4964 u78 78),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2236,(R Z5415 u90 90),Z2236,Z2236⟩,⟨Z3425,(R Z6738 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z773,Z4562,Z773,Z773⟩,⟨(R u1 Z1663 1),(R (R Z5055 u78 78) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R Z5642 u127 127),Z2459,Z2459⟩,⟨Z3675,Z6906,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3985 u76 76) u90 90),(R (R Z7170 u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R (R Z4796 u76 76) u90 90),Z1046,Z1046⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5218 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2830,Z5954,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z366 71),(R Z4116 u78 78),(R Z7491 u28 28),(R u71 Z366 71)⟩,⟨Z1207,(R (R Z4908 u78 78) u84 84),Z1207,Z1207⟩,⟨(R u57 Z2091 57),(R Z5346 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6402,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z559,(R (R Z4297 u90 90) u117 117),(R (R Z7728 u52 52) u116 116),Z559⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z4984 u78 78),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2261,Z5476,Z2261,Z2261⟩,⟨Z3498,Z6761,Z3498,Z3498⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4651,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1731,(R (R Z5074 u84 84) u90 90),Z1731,Z1731⟩,⟨(R Z2503 u128 128),Z5720,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3727,Z6987,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,Z7050,(R u1 Z18 1)⟩,⟨Z868,(R (R Z4734 u76 76) u78 78),Z868,Z868⟩,⟨Z1765,(R Z5117 u84 84),Z1765,Z1765⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5771,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z268,(R Z4037 u76 76),Z7222,Z268⟩,⟨(R Z1099 u54 54),(R (R Z4837 u76 76) u127 127),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1990 7),(R Z5276 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6066,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z436,(R Z4182 u84 84),(R (R Z7559 u52 52) u116 116),Z436⟩,⟨(R u121 Z1276 121),(R Z4932 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2160 u58 58),(R Z5379 u90 90),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3319,Z6570,Z3319,Z3319⟩⟩,⟨⟨(R u30 Z669 30),Z4362,(R (R Z7813 u52 52) u116 116),(R u30 Z669 30)⟩,⟨Z1574,(R Z5018 u78 78),Z1574,Z1574⟩,⟨(R u109 Z2336 109),(R Z5550 u127 127),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3568,Z6818,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z35,Z3840,Z7090,Z35⟩,⟨Z917,(R (R (R Z4752 u76 76) u84 84) u90 90),Z917,Z917⟩,⟨(R u100 Z1848 100),(R Z5172 u84 84),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2652,Z5800,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z320 71),(R Z4063 u78 78),Z7275,(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z4869 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R Z5311 u127 127),Z2030,Z2030⟩,⟨(R u121 Z2956 121),Z6150,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4240 u117 117),Z7615,(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1375,(R (R Z4950 u78 78) u90 90),Z1375,Z1375⟩,⟨Z2210,(R Z5403 u90 90),Z2210,Z2210⟩,⟨Z3375,Z6717,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z740 71),Z4435,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1614,(R (R Z5043 u78 78) u117 117),Z1614,Z1614⟩,⟨Z2411,(R Z5613 u117 117),Z2411,Z2411⟩,⟨Z3642,(R (R Z6876 u52 52) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,Z7141,(R u65 Z68 65)⟩,⟨(R Z968 u84 84),(R (R Z4780 u76 76) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1894,(R Z5198 u90 90),Z1894,Z1894⟩,⟨(R Z2745 u61 61),(R Z5856 u127 127),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4100 u78 78),(R (R Z7421 u52 52) u116 116),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R (R Z4893 u76 76) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2067 100),(R Z5331 u90 90),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z3031 57),Z6330,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4276 u90 90),(R (R Z7683 u52 52) u116 116),(R Z540 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z4969 u78 78),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2240,(R Z5427 u117 117),Z2240,Z2240⟩,⟨Z3437,Z6745,Z3437,Z3437⟩⟩,⟨⟨Z779,Z4579,Z779,Z779⟩,⟨(R u65 Z1692 65),(R Z5059 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5649 u117 117) u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3691,Z6919,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z162,(R Z3990 u76 76),Z7189,Z162⟩,⟨Z1070,(R Z4802 u76 76),Z1070,Z1070⟩,⟨Z1954,Z5228,Z1954,Z1954⟩,⟨Z2836,Z5978,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z370 71),(R Z4124 u84 84),(R (R Z7499 u52 52) u116 116),(R u71 Z370 71)⟩,⟨Z1222,(R (R Z4914 u78 78) u84 84),Z1222,Z1222⟩,⟨(R u121 Z2112 121),(R Z5350 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3107,(R (R Z6442 u52 52) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R Z570 u28 28),(R Z4301 u90 90),(R Z7738 u28 28),(R Z570 u28 28)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z4988 u78 78),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u100 Z2270 100),(R Z5498 u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3506,Z6780,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z819 1),Z4681,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1739 100),(R (R Z5079 u84 84) u90 90),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2507,Z5736,Z2507,Z2507⟩,⟨Z3756,(R Z6995 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3808,Z7064,(R u65 Z22 65)⟩,⟨Z882,(R (R Z4738 u76 76) u78 78),Z882,Z882⟩,⟨(R Z1788 u36 36),(R (R Z5123 u84 84) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2608 u116 116),Z5776,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z285,(R (R Z4046 u76 76) u127 127),Z7226,Z285⟩,⟨Z1108,(R Z4854 u76 76),Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R Z5284 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z6090,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z452,(R Z4189 u90 90),(R (R Z7564 u52 52) u116 116),Z452⟩,⟨(R u30 Z1294 30),(R (R Z4936 u78 78) u127 127),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2183,(R Z5384 u90 90),Z2183,Z2183⟩,⟨Z3335,(R (R Z6594 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z710 7),Z4388,(R (R Z7828 u52 52) u116 116),(R u7 Z710 7)⟩,⟨Z1584,(R Z5024 u78 78),Z1584,Z1584⟩,⟨(R (R u109 Z2345 109) u125 125),Z5578,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3575,Z6835,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,Z7103,(R u1 Z39 1)⟩,⟨Z932,(R (R Z4761 u76 76) u84 84),Z932,Z932⟩,⟨(R u100 Z1855 100),(R (R Z5182 u84 84) u127 127),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2660 u116 116),Z5805,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4070 u78 78),(R (R Z7288 u52 52) u116 116),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R Z4873 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2045,(R Z5317 u90 90),Z2045,Z2045⟩,⟨(R u121 Z2963 121),Z6166,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z499,(R Z4252 u127 127),(R (R Z7625 u52 52) u116 116),Z499⟩,⟨Z1388,(R Z4955 u78 78),Z1388,Z1388⟩,⟨Z2224,(R (R Z5407 u90 90) u127 127),Z2224,Z2224⟩,⟨Z3384,Z6726,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z748 71),(R Z4466 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,(R (R Z5047 u78 78) u117 117),Z1640,Z1640⟩,⟨(R u109 Z2429 109),Z5632,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3649,(R (R Z6883 u52 52) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z3915,Z7155,Z88⟩,⟨Z976,(R (R Z4786 u76 76) u90 90),Z976,Z976⟩,⟨(R Z1920 u117 117),(R Z5203 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2815 126),(R Z5861 u127 127),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4106 u78 78) u117 117),(R Z7449 u28 28),(R u7 Z342 7)⟩,⟨Z1189,(R (R Z4898 u76 76) u117 117),Z1189,Z1189⟩,⟨Z2071,(R (R Z5336 u90 90) u117 117),Z2071,Z2071⟩,⟨(R u121 Z3046 121),Z6346,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z545,(R Z4285 u90 90),(R Z7693 u28 28),Z545⟩,⟨Z1458,(R Z4974 u78 78),Z1458,Z1458⟩,⟨Z2245,Z5434,Z2245,Z2245⟩,⟨Z3454,Z6750,Z3454,Z3454⟩⟩,⟨⟨Z784,(R Z4587 u127 127),Z784,Z784⟩,⟨(R u65 Z1700 65),(R Z5066 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2482,Z5708,Z2482,Z2482⟩,⟨Z3710,Z6942,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4009 u76 76),(R (R Z7200 u52 52) u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1075 u117 117),(R Z4807 u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1968,(R Z5234 u127 127),Z1968,Z1968⟩,⟨(R (R Z2873 u117 117) u127 127),Z5998,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4130 u84 84),Z7515,(R u1 Z401 1)⟩,⟨(R Z1229 u84 84),(R (R Z4918 u78 78) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5366 u90 90),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z3121 u116 116),Z6498,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4305 u90 90),(R (R (R Z7746 u28 28) u52 52) u116 116),(R Z625 u45 45)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5003 u78 78),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u100 Z2276 100),(R Z5507 u127 127),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3517,(R (R Z6791 u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z828 1),(R Z4696 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1746,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1746,Z1746⟩,⟨(R u57 Z2518 57),(R Z5748 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3762,(R (R Z7032 u52 52) u116 116),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,Z7040,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R Z4717 u117 117) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1753 100),(R Z5100 u84 84),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2548 121),(R Z5757 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4014 u76 76),Z7211,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1081 30),(R Z4827 u76 76),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1975,Z5265,Z1975,Z1975⟩,⟨Z2878,Z6034,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),(R Z4154 u84 84),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u65 Z421 65)⟩,⟨Z1235,(R Z4923 u78 78),Z1235,Z1235⟩,⟨Z2136,(R Z5371 u90 90),Z2136,Z2136⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z6526 u52 52) u116 116),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4311 u90 90) u127 127),(R (R (R Z7757 u28 28) u52 52) u116 116),(R Z646 u78 78)⟩,⟨Z1557,(R Z5010 u78 78),Z1557,Z1557⟩,⟨(R Z2291 u76 76),Z5519,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3534,Z6802,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3828,Z7079,(R u65 Z28 65)⟩,⟨Z909,(R (R Z4745 u76 76) u78 78),Z909,Z909⟩,⟨(R u100 Z1796 100),(R Z5148 u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2625,(R Z5782 u127 127),Z2625,Z2625⟩⟩,⟨⟨Z296,(R Z4054 u78 78),(R Z7248 u28 28),Z296⟩,⟨Z1121,(R Z4861 u76 76),Z1121,Z1121⟩,⟨(R u71 Z2013 71),(R Z5302 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),Z6114,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z461,Z4211,Z7584,Z461⟩,⟨(R Z1363 u28 28),(R (R Z4942 u78 78) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2189,(R (R Z5389 u90 90) u127 127),Z2189,Z2189⟩,⟨Z3352,Z6690,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),(R Z4408 u117 117),(R (R Z7846 u52 52) u116 116),(R u7 Z720 7)⟩,⟨(R Z1602 u127 127),(R Z5036 u78 78),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z5585 u127 127),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3613,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,Z7124,(R u1 Z45 1)⟩,⟨Z942,(R (R Z4768 u76 76) u90 90),Z942,Z942⟩,⟨(R u100 Z1866 100),(R Z5190 u84 84),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2665,Z5841,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z330 71),(R Z4086 u78 78),Z7303,(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R (R Z4885 u76 76) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2055 u36 36),(R (R Z5323 u90 90) u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3018,(R (R Z6226 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z515,(R Z4262 u90 90),(R Z7633 u28 28),Z515⟩,⟨Z1393,(R Z4961 u78 78),Z1393,Z1393⟩,⟨Z2232,(R (R Z5412 u90 90) u117 117),Z2232,Z2232⟩,⟨Z3415,Z6734,Z3415,Z3415⟩⟩,⟨⟨Z765,Z4548,Z765,Z765⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5052 u78 78) u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u109 Z2440 109),(R Z5639 u117 117),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3671,Z6903,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3976 u76 76) u78 78),Z7167,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4793 u76 76) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1937,Z5208,Z1937,Z1937⟩,⟨Z2827,(R Z5869 u117 117),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z363 71),(R Z4113 u78 78),(R (R Z7481 u52 52) u116 116),(R u71 Z363 71)⟩,⟨Z1201,(R (R (R Z4905 u78 78) u84 84) u90 90),Z1201,Z1201⟩,⟨Z2080,(R Z5342 u90 90),Z2080,Z2080⟩,⟨(R u121 Z3060 121),Z6370,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z553,(R Z4291 u90 90),Z7719,Z553⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z4980 u78 78),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2254,Z5462,Z2254,Z2254⟩,⟨Z3489,Z6755,Z3489,Z3489⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z4615,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1712,(R Z5071 u84 84),Z1712,Z1712⟩,⟨Z2493,(R Z5716 u127 127),Z2493,Z2493⟩,⟨Z3718,Z6978,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,Z7046,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z4730 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,(R Z5110 u84 84),Z1757,Z1757⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5768,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4030 u76 76),(R Z7217 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R Z4834 u76 76) u117 117),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z5270,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6054,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4168 u84 84),(R (R Z7550 u52 52) u116 116),(R u65 Z428 65)⟩,⟨(R u57 Z1250 57),(R Z4928 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2151,(R Z5376 u90 90),Z2151,Z2151⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6550 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z663,Z4332,(R (R (R Z7766 u28 28) u52 52) u116 116),Z663⟩,⟨Z1569,(R Z5015 u78 78),Z1569,Z1569⟩,⟨(R u109 Z2330 109),Z5540,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3550,Z6814,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R Z7085 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4749 u76 76) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1817,(R Z5155 u84 84),Z1817,Z1817⟩,⟨(R Z2635 u52 52),(R Z5787 u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4059 u78 78) u90 90),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u7 Z317 7)⟩,⟨(R Z1127 u94 94),(R Z4865 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2021 71),(R Z5308 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),Z6134,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4231,(R Z7594 u28 28),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1370,(R (R Z4947 u78 78) u90 90),Z1370,Z1370⟩,⟨Z2198,(R Z5400 u90 90),Z2198,Z2198⟩,⟨Z3359,Z6713,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z733 71),(R Z4418 u127 127),(R (R Z7852 u52 52) u116 116),(R u71 Z733 71)⟩,⟨Z1606,(R Z5040 u78 78),Z1606,Z1606⟩,⟨Z2401,Z5605,Z2401,Z2401⟩,⟨Z3635,(R (R Z6867 u52 52) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R Z7134 u28 28),(R u65 Z65 65)⟩,⟨(R Z964 u84 84),(R Z4777 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5194 u90 90),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5847 u117 117),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4097 u78 78),Z7408,(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R Z4889 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2061 100),(R Z5327 u90 90),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3022 57),Z6306,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z532,(R Z4271 u90 90),(R (R (R Z7650 u28 28) u52 52) u116 116),Z532⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z4965 u78 78) u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2237,(R (R Z5416 u90 90) u127 127),Z2237,Z2237⟩,⟨Z3427,Z6739,Z3427,Z3427⟩⟩,⟨⟨Z774,Z4563,Z774,Z774⟩,⟨(R u1 Z1666 1),(R (R Z5056 u78 78) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,(R Z5643 u117 117),Z2461,Z2461⟩,⟨Z3677,(R Z6907 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3986 u76 76) u90 90),(R (R Z7172 u52 52) u116 116),Z141⟩,⟨Z1051,(R (R Z4797 u76 76) u90 90),Z1051,Z1051⟩,⟨(R (R Z1950 u46 46) u54 54),Z5219,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2831,Z5958,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4118 u78 78) u127 127),Z7492,(R u71 Z367 71)⟩,⟨Z1210,(R (R Z4910 u78 78) u84 84),Z1210,Z1210⟩,⟨(R u57 Z2093 57),(R Z5347 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6406,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z561,(R (R Z4298 u90 90) u117 117),(R (R Z7732 u52 52) u116 116),Z561⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z4985 u78 78),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2264 u36 36),Z5478,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3501,(R (R Z6762 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z811,Z4666,Z811,Z811⟩,⟨Z1732,(R (R Z5075 u84 84) u90 90),Z1732,Z1732⟩,⟨(R Z2504 u128 128),Z5723,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3729,Z6988,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3803,(R (R Z7051 u52 52) u116 116),(R u65 Z19 65)⟩,⟨Z875,(R (R (R Z4735 u76 76) u78 78) u90 90),Z875,Z875⟩,⟨Z1779,(R Z5118 u84 84),Z1779,Z1779⟩,⟨Z2596,Z5772,Z2596,Z2596⟩⟩,⟨⟨Z269,(R Z4038 u76 76),Z7223,Z269⟩,⟨Z1103,(R Z4849 u76 76),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z5279,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2928 u128 128),Z6070,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z440,(R Z4184 u84 84),Z7561,Z440⟩,⟨(R u121 Z1277 121),(R (R Z4933 u78 78) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5380 u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,Z6582,Z3321,Z3321⟩⟩,⟨⟨(R Z674 u46 46),(R Z4366 u127 127),(R (R Z7817 u52 52) u116 116),(R Z674 u46 46)⟩,⟨Z1580,(R Z5019 u78 78),Z1580,Z1580⟩,⟨(R u109 Z2339 109),Z5557,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3569,Z6825,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,Z7091,(R u1 Z36 1)⟩,⟨Z921,(R (R Z4755 u76 76) u84 84),Z921,Z921⟩,⟨(R u100 Z1849 100),(R Z5176 u84 84),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2655,(R Z5801 u127 127),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z321 71),(R Z4066 u78 78),Z7279,(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z4870 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2033,(R Z5312 u127 127),Z2033,Z2033⟩,⟨(R u121 Z2957 121),Z6154,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4243,(R (R Z7616 u52 52) u116 116),Z493⟩,⟨Z1376,(R (R (R Z4951 u78 78) u90 90) u127 127),Z1376,Z1376⟩,⟨Z2212,(R (R Z5404 u90 90) u117 117),Z2212,Z2212⟩,⟨Z3376,Z6718,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z742 71),Z4443,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u30 Z1620 30),(R Z5044 u78 78),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2423 u45 45),Z5614,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3644,Z6878,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,Z7144,(R u65 Z69 65)⟩,⟨Z969,(R (R Z4783 u76 76) u127 127),Z969,Z969⟩,⟨(R u109 Z1899 109),(R Z5199 u90 90),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u126 Z2809 126),(R Z5857 u117 117),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4102 u78 78),(R (R Z7442 u52 52) u116 116),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R (R Z4894 u76 76) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2068 100),(R Z5333 u90 90),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z3032 57),Z6334,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4278 u90 90),(R (R Z7687 u52 52) u116 116),(R Z541 u76 76)⟩,⟨Z1447,(R Z4970 u78 78),Z1447,Z1447⟩,⟨Z2241,Z5428,Z2241,Z2241⟩,⟨Z3439,(R (R Z6746 u52 52) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z780,Z4582,Z780,Z780⟩,⟨(R u65 Z1694 65),(R Z5060 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5650,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3696,Z6928,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3994 u76 76),(R Z7192 u28 28),(R Z163 u36 36)⟩,⟨(R Z1072 u117 117),(R Z4803 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1957,Z5230,Z1957,Z1957⟩,⟨Z2839,Z5986,Z2839,Z2839⟩⟩,⟨⟨Z387,(R (R Z4125 u84 84) u90 90),Z7508,Z387⟩,⟨Z1223,(R (R Z4915 u78 78) u84 84),Z1223,Z1223⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z5351 u90 90) u127 127),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6450,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4302 u90 90),(R (R (R Z7739 u28 28) u52 52) u116 116),(R Z572 u28 28)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z4989 u78 78),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2271,Z5500,Z2271,Z2271⟩,⟨Z3509,(R Z6783 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u1 Z823 1),Z4683,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1740 100),(R (R Z5081 u84 84) u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2509 57),(R Z5742 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3758,(R Z6996 u28 28),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3809,Z7068,(R u65 Z23 65)⟩,⟨Z885,(R (R Z4740 u76 76) u78 78),Z885,Z885⟩,⟨(R Z1789 u36 36),(R Z5125 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2610 u116 116),Z5777,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z289,(R (R Z4047 u76 76) u127 127),Z7227,Z289⟩,⟨Z1109,(R (R Z4855 u76 76) u117 117),Z1109,Z1109⟩,⟨(R u7 Z1997 7),Z5292,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),(R (R Z6094 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z453,(R Z4190 u90 90),(R (R Z7566 u52 52) u116 116),Z453⟩,⟨(R u30 Z1305 30),(R (R Z4937 u78 78) u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2185,(R Z5385 u90 90),Z2185,Z2185⟩,⟨Z3337,(R (R Z6622 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z713 7),Z4397,(R (R Z7830 u52 52) u116 116),(R u7 Z713 7)⟩,⟨Z1585,(R (R Z5025 u78 78) u117 117),Z1585,Z1585⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5581 u117 117),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3579,(R (R Z6837 u52 52) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R (R Z7105 u52 52) u116 116),(R u1 Z40 1)⟩,⟨Z935,(R (R Z4762 u76 76) u84 84),Z935,Z935⟩,⟨(R u100 Z1857 100),(R (R Z5183 u84 84) u117 117),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2661 u116 116),(R Z5810 u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4071 u78 78),(R (R Z7290 u52 52) u116 116),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z4874 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2046,(R Z5318 u90 90),Z2046,Z2046⟩,⟨(R (R u121 Z2964 121) u125 125),Z6174,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z500,(R Z4253 u90 90),Z7627,Z500⟩,⟨Z1389,(R Z4956 u78 78),Z1389,Z1389⟩,⟨Z2225,(R (R Z5408 u90 90) u117 117),Z2225,Z2225⟩,⟨Z3385,(R (R Z6729 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z749 71),(R Z4467 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1649,(R Z5048 u78 78),Z1649,Z1649⟩,⟨(R u109 Z2431 109),(R Z5634 u117 117),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3651,Z6887,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3967,(R (R Z7156 u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R (R Z4788 u76 76) u90 90),Z982,Z982⟩,⟨Z1924,(R (R Z5204 u90 90) u117 117),Z1924,Z1924⟩,⟨(R u126 Z2816 126),(R Z5862 u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4107 u78 78) u117 117),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u7 Z343 7)⟩,⟨Z1193,(R (R (R Z4900 u76 76) u117 117) u127 127),Z1193,Z1193⟩,⟨Z2072,(R Z5337 u90 90),Z2072,Z2072⟩,⟨(R u121 Z3047 121),Z6354,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z547,(R Z4286 u90 90),(R (R (R Z7695 u28 28) u52 52) u116 116),Z547⟩,⟨Z1484,(R (R Z4975 u78 78) u117 117),Z1484,Z1484⟩,⟨Z2246,Z5436,Z2246,Z2246⟩,⟨Z3469,Z6751,Z3469,Z3469⟩⟩,⟨⟨Z794,Z4594,Z794,Z794⟩,⟨(R u65 Z1701 65),(R Z5067 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2484,Z5710,Z2484,Z2484⟩,⟨Z3712,(R Z6949 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z194,(R Z4010 u76 76),Z7202,Z194⟩,⟨Z1076,(R Z4808 u76 76),Z1076,Z1076⟩,⟨Z1971,Z5241,Z1971,Z1971⟩,⟨(R Z2874 u117 117),Z6002,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4145 u84 84),Z7518,(R u1 Z402 1)⟩,⟨(R Z1230 u84 84),(R (R Z4919 u78 78) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2123 121),(R Z5367 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6502,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z637,(R Z4306 u90 90),(R Z7750 u28 28),Z637⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5006 u78 78),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u100 Z2279 100),(R Z5508 u127 127),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3519,Z6794,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),Z4702,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1749 100),(R (R Z5085 u84 84) u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2535 121),Z5750,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3763,(R (R Z7036 u52 52) u116 116),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35158 ok35158)
