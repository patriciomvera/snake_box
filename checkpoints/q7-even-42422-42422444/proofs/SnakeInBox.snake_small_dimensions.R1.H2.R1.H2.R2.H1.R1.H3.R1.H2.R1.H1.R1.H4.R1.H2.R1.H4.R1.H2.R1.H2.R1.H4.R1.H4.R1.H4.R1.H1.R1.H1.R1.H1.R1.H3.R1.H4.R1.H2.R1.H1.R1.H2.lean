import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s34917 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126452897726504) (lf 7305703371390492999706) (lf 155653)) (node (lf 127005338427555) (lf 1008900880973791272) (lf 127005338427555) (lf 127005338427555)) (node (lf 6375989319) (lf 100062672142390) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 1130494776001740822) (lf 2056371) (lf 2056371))) (node (node (lf 9195012228) (lf 100064887128118) (lf 891820490707484740) (lf 9195012228)) (node (lf 12819226795) (lf 1026943867054456872) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769431) (lf 1080981565829988410) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260675) (lf 138001058709546) (lf 3260675) (lf 3260675))) (node (node (lf 117108525670547) (lf 1144031962425442390) (lf 117108525670547) (lf 117108525670547)) (node (lf 483373) (lf 9150539918246993887276) (lf 483373) (lf 483373)) (node (lf 1144037465621479638) (lf 1117010363385823304) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3424567) (lf 1130534363252768862) (lf 3424567) (lf 3424567))) (node (node (lf 6375596059) (lf 7084369465202851627036) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 117653516124212) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 1130484879457419272) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539303) (lf 7969660049559096819724) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1138823) (lf 963864887317676076) (lf 7305703376888051138596) (lf 1138823)) (node (lf 58827831894059) (lf 126450682724392) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916739) (lf 9371864823832450269238) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 1130534358420930582) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000834017453136196747268) (lf 125351036928011) (lf 7969903275824812474438) (lf 81000834017453136196747268)) (node (lf 132503030849709) (lf 981879282806980652) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950553) (lf 1080990361923141690) (lf 16711950553) (lf 16711950553)) (node (lf 3244301) (lf 1130512369932877872) (lf 3244301) (lf 3244301))) (node (node (lf 7896026205551422750854) (lf 1144040758250029158) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 96114251527134608588390430) (lf 9150620983040286703660) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843421) (lf 8486484170782192386124) (lf 1843421) (lf 1843421)) (node (lf 3227975) (lf 6493929528659879837704) (lf 3227975) (lf 3227975))) (node (node (lf 15100797085) (lf 1008892084880883740) (lf 15100797085) (lf 15100797085)) (node (lf 117661100425350) (lf 1144026463994478644) (lf 117661100425350) (lf 117661100425350)) (node (lf 62129856929871) (lf 1130511267736879112) (lf 62129856929871) (lf 62129856929871)) (node (lf 3391859) (lf 8191246158425383026700) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409392645) (lf 4832264203) (lf 972878685722574886) (lf 1409392645)) (node (lf 3020251173) (lf 139646432919592) (lf 3020251173) (lf 3020251173)) (node (lf 121510599237829) (lf 105557948629050) (lf 121510599237829) (lf 121510599237829)) (node (lf 206716307161176) (lf 1103473179177041956) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 647215) (lf 1008911878976176192) (lf 647215) (lf 647215)) (node (lf 1387137825643986964) (lf 918828887084318764) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9224371956933029609626) (lf 8412670166292385923136) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277079) (lf 138003608961118) (lf 3277079) (lf 3277079))) (node (node (lf 1777849) (lf 1116978477548240924) (lf 1777849) (lf 1777849)) (node (lf 175926223028272) (lf 1035927976698888244) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789637) (lf 9150611997831264501844) (lf 15369789637) (lf 15369789637)) (node (lf 3391829) (lf 7969741112153366380552) (lf 3391829) (lf 3391829))) (node (node (lf 15235063971) (lf 9371810766343270563868) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 1008926169741606964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436235950) (lf 1130496974353940492) (lf 131957436235950) (lf 131957436235950)) (node (lf 3383707) (lf 7969876226739257507860) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 136348502523956) (lf 999900283755282474) (lf 1105927)) (node (lf 1433647) (lf 1080976068271767592) (lf 1433647) (lf 1433647)) (node (lf 122610110881943) (lf 7114129466) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884563640382) (lf 1130496976098770982) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10403094675) (lf 1008922873824018516) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 8265006130714777223212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 1035933474525855808) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522857) (lf 1103512763743715396) (lf 3522857) (lf 3522857))) (node (node (lf 981870491076804746) (lf 819740897712701468) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235342531) (lf 136347495383092) (lf 15235342531) (lf 15235342531)) (node (lf 16577781959) (lf 8855446081551400173658) (lf 16577781959) (lf 16577781959)) (node (lf 3342687) (lf 7969885227341442498568) (lf 3342687) (lf 3342687))) (node (node (lf 88253503491431971867082756) (lf 9371900838335818137628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758980293) (lf 1080990361923141684) (lf 13758980293) (lf 13758980293)) (node (lf 974947) (lf 1130488178797658132) (lf 974947) (lf 974947)) (node (lf 94560953106443) (lf 8191102048734865047574) (lf 94560953106443) (lf 94560953106443))))) (node (node (node (node (lf 155659) (lf 131950724382760) (lf 999900282681540634) (lf 155659)) (node (lf 1035927981061849222) (lf 1116987273641295912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16107962572) (lf 7822284278442500816950) (lf 16107962572) (lf 16107962572)) (node (lf 9224480056518695862450) (lf 134702523662358) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 352267) (lf 1144014369366392843) (lf 972886383511928902) (lf 352267)) (node (lf 16040583343) (lf 1144039658134208552) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865737) (lf 1035947767908483130) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 1130514568553513002) (lf 3449251) (lf 3449251))) (node (node (lf 954848892909928580) (lf 1144034161180262490) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532509) (lf 9371909854331165917228) (lf 532509) (lf 532509)) (node (lf 1144036915530088606) (lf 1026943867054456904) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3277119) (lf 7969624018563054534664) (lf 3277119) (lf 3277119))) (node (node (lf 1302683) (lf 8043600157037493141532) (lf 1302683) (lf 1302683)) (node (lf 1026932878448541828) (lf 7114129460) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1630361895557480490) (lf 1103472077786349576) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3457387) (lf 7969669056758351577100) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1204363) (lf 94567328989228) (lf 7305766427282834440228) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 139646432870440) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430134419) (lf 9371900852629469298742) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 1130500273828397082) (lf 16712130791) (lf 16712130791))) (node (node (lf 774704907278172292) (lf 131948912001035) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131953275027628) (lf 94565113954348) (lf 131953275027628) (lf 131953275027628)) (node (lf 50033349713947) (lf 136347495776314) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 1130522265537675312) (lf 3244303) (lf 3244303))) (node (node (lf 1237129) (lf 139647305891946) (lf 1237129) (lf 1237129)) (node (lf 140200686117047) (lf 9150666019036560490540) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181475939) (lf 9150611993433217990732) (lf 7181475939) (lf 7181475939)) (node (lf 3408201) (lf 7969669054559328321544) (lf 3408201) (lf 3408201))) (node (node (lf 1581213) (lf 1080949679992553500) (lf 1581213) (lf 1581213)) (node (lf 1035945575395639430) (lf 1026937269984591924) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61030076833839) (lf 1103500665089097736) (lf 61030076833839) (lf 61030076833839)) (node (lf 3252619) (lf 7231871355800711905300) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 117656804573236) (lf 7969849215037097885734) (lf 4630683653)) (node (lf 97318390292645) (lf 981890277923356712) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 981890277923356730) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121531563521802424) (lf 1130500274499485732) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302663) (lf 117656804573256) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 1008900880973905964) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853205) (lf 8265105220901695832128) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 1130512370872401982) (lf 3195163) (lf 3195163))) (node (node (lf 32437673631771) (lf 774704901707366428) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526449) (lf 1144014369366392884) (lf 12953526449) (lf 12953526449)) (node (lf 15906676901) (lf 9372026969911710318676) (lf 15906676901) (lf 15906676901)) (node (lf 3359063) (lf 882806691161735176) (lf 3359063) (lf 3359063))) (node (node (lf 12013887651) (lf 1116978477548503068) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 1117012562409111604) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974385) (lf 138001058463756) (lf 1974385) (lf 1974385)) (node (lf 3506559) (lf 8191246162823429537812) (lf 3506559) (lf 3506559)))) (node (node (node (lf 581639) (lf 100059450884103) (lf 972878686393663536) (lf 581639)) (node (lf 7449485359) (lf 1008922871206674472) (lf 7449485359) (lf 7449485359)) (node (lf 135804116066455) (lf 112157300195386) (lf 135804116066455) (lf 135804116066455)) (node (lf 140203773386943) (lf 138001058676774) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14161207443) (lf 1080980467862077524) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 8855301941074556616748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451359) (lf 1116998268758081600) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260715) (lf 1103503967784779846) (lf 3260715) (lf 3260715))) (node (node (lf 1946329101) (lf 918820090991247388) (lf 1946329101) (lf 1946329101)) (node (lf 55530505183301) (lf 954868679756480564) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 8855473103149164445786) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490145) (lf 8781623031379431981064) (lf 3490145) (lf 3490145))) (node (node (lf 125355869642914) (lf 1008892085552283676) (lf 125355869642914) (lf 125355869642914)) (node (lf 112713566560397) (lf 139646433312820) (lf 112713566560397) (lf 112713566560397)) (node (lf 1666396739890462770) (lf 1130496974890811412) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 9328558120) (lf 891813891356016662) (lf 9328558120) (lf 9328558120))))) (node (node (node (node (lf 548883) (lf 94561490010123) (lf 7305658340891777351716) (lf 548883)) (node (lf 22542605918217) (lf 105557411659816) (lf 22542605918217) (lf 22542605918217)) (node (lf 1966304) (lf 8412580088802280210486) (lf 1966304) (lf 1966304)) (node (lf 2023543) (lf 1130511268676403222) (lf 2023543) (lf 2023543))) (node (node (lf 1400971) (lf 4832313355) (lf 1071978769453793374) (lf 1400971)) (node (lf 62125695672361) (lf 1144046255204073512) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709622509781) (lf 1144034160575987770) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178761) (lf 1130534359763107882) (lf 3178761) (lf 3178761))) (node (node (lf 10256777044238822162438) (lf 1117015861950873696) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564735) (lf 9150566939844758159404) (lf 1564735) (lf 1564735)) (node (lf 23623114846) (lf 1117018059967332424) (lf 23623114846) (lf 23623114846)) (node (lf 3547567) (lf 828743704423596040) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 9150404801462079504412) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 954875276826345524) (lf 1630279) (lf 1630279)) (node (lf 16175177901) (lf 1130496974085505032) (lf 16175177901) (lf 16175177901)) (node (lf 3309935) (lf 7969741114352389636108) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597587) (lf 1144008872681259052) (lf 828759099599880230) (lf 1597587)) (node (lf 783720904639398026) (lf 4832313384) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48933972369477) (lf 8265123229802647207990) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114783959) (lf 1103489671180615706) (lf 17114783959) (lf 17114783959))) (node (node (lf 7527046286980775231620) (lf 139647037456442) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 819749694074175532) (lf 3691421747) (lf 3691421747)) (node (lf 1558295504352788506) (lf 963875879145504832) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178773) (lf 138001461477438) (lf 3178773) (lf 3178773))) (node (node (lf 1220745) (lf 85765799608348) (lf 1220745) (lf 1220745)) (node (lf 140200551833759) (lf 864791188308672564) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369789603) (lf 8855419056655101018196) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 7969687068957837836296) (lf 3244363) (lf 3244363))) (node (node (lf 123158188507292) (lf 7527136358968959959068) (lf 123158188507292) (lf 123158188507292)) (node (lf 48933166948361) (lf 1144030862041055284) (lf 48933166948361) (lf 48933166948361)) (node (lf 110620845065368920025317422) (lf 1103512759717183496) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3449251) (lf 7231916391796985692180) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 125353386082356) (lf 7969885243834116915238) (lf 11074084997)) (node (lf 130304007577765) (lf 112155286896680) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761367) (lf 105560230330426) (lf 1761367) (lf 1761367)) (node (lf 2056413) (lf 1103489671851704356) (lf 2056413) (lf 2056413))) (node (node (lf 1140957193) (lf 9329000520) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 1080958476085575724) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305037) (lf 9150566950839874437184) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 1130525565012131902) (lf 3162407) (lf 3162407))) (node (node (lf 85231410240267290920763402) (lf 7822194192156302082076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 116553870164020) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 9150566962934502342742) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359067) (lf 999900281473581064) (lf 3359067) (lf 3359067))) (node (node (lf 29139809902627) (lf 918820093004709916) (lf 29139809902627) (lf 29139809902627)) (node (lf 981896882577490058) (lf 1080987063388209204) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507192107185) (lf 1130512367516958732) (lf 132507192107185) (lf 132507192107185)) (node (lf 85771235524636) (lf 7969687076654419230742) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1630343) (lf 864791188308672523) (lf 7969876242132420296752) (lf 1630343)) (node (lf 4228243495) (lf 1144030862041055272) (lf 4228243495) (lf 4228243495)) (node (lf 9076770979996205891734) (lf 1008922871206674490) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1148555359906676926) (lf 1103490771497566246) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1220629) (lf 1008923973604081750) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 963864884029227052) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195735) (lf 963886874261880904) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522861) (lf 1130522267282505802) (lf 3522861) (lf 3522861))) (node (node (lf 121506572230797) (lf 1008892084880834588) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926681079912863791333380) (lf 1026926274868150324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712081639) (lf 9372063002007264231514) (lf 16712081639) (lf 16712081639)) (node (lf 3424613) (lf 6124985642184786214924) (lf 3424613) (lf 3424613))) (node (node (lf 125355869642884) (lf 9150666010240467468316) (lf 125355869642884) (lf 125355869642884)) (node (lf 14832738445) (lf 864791188308705334) (lf 14832738445) (lf 14832738445)) (node (lf 2007251) (lf 138001058529300) (lf 2007251) (lf 2007251)) (node (lf 9060286504) (lf 7305793441184017317910) (lf 9060286504) (lf 9060286504))))) (node (node (node (node (lf 1138821) (lf 94567328596012) (lf 7010528450110397169700) (lf 1138821)) (node (lf 1333088032240467976) (lf 117653515960360) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5704933395) (lf 954863182198407222) (lf 5704933395) (lf 5704933395)) (node (lf 8121147447) (lf 1130514567211335702) (lf 8121147447) (lf 8121147447))) (node (node (lf 42334217805837) (lf 117653516009483) (lf 7969885260326791331908) (lf 42334217805837)) (node (lf 91882494582086001678942224) (lf 94562832252972) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101272279) (lf 1144037459110920250) (lf 15101272279) (lf 15101272279)) (node (lf 3293449) (lf 1130507971886301232) (lf 3293449) (lf 3293449))) (node (node (lf 14429642899) (lf 1144039658134208523) (lf 14429642899) (lf 14429642899)) (node (lf 69823350956063) (lf 9150593961442522431532) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321433) (lf 8265096220299510841420) (lf 15101321433) (lf 15101321433)) (node (lf 3293509) (lf 8191020976244990836744) (lf 3293509) (lf 3293509))) (node (node (lf 14966579351) (lf 918820090991296540) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 1035940071326974004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080994217999302828) (lf 138001058430984) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3441009) (lf 8191147079233580695564) (lf 3441009) (lf 3441009)))) (node (node (node (lf 872488965) (lf 3892740107) (lf 855785095410728998) (lf 872488965)) (node (lf 1417261) (lf 126450682773544) (lf 1417261) (lf 1417261)) (node (lf 1531272257522515988) (lf 9371972910223507357750) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577650871) (lf 1130514567479771162) (lf 16577650871) (lf 16577650871))) (node (node (lf 253963) (lf 954868683179196480) (lf 253963) (lf 253963)) (node (lf 12282388627) (lf 9150404810258172526636) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 7896125303430559924288) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293461) (lf 138002266783818) (lf 3293461) (lf 3293461))) (node (node (lf 14563844233) (lf 981870486713860124) (lf 14563844233) (lf 14563844233)) (node (lf 1144019871287591070) (lf 963870381587218484) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 195719848542276) (lf 1008922871877861460) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391821) (lf 7969732104954111623176) (lf 3391821) (lf 3391821))) (node (node (lf 2886000675) (lf 8412580074508629049372) (lf 2886000675) (lf 2886000675)) (node (lf 50032947060803) (lf 117654858416180) (lf 50032947060803) (lf 50032947060803)) (node (lf 140203907735783) (lf 1130485979237498892) (lf 140203907735783) (lf 140203907735783)) (node (lf 3187075) (lf 891813891221798932) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 126453166161972) (lf 8781623047872106397734) (lf 13221601413)) (node (lf 1062946280693907620) (lf 7114129448) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232641372183) (lf 116553870278714) (lf 52232641372183) (lf 52232641372183)) (node (lf 137455329968348) (lf 1103500666968145956) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1543675923) (lf 112157300195339) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 7527136367765052981292) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832738461) (lf 8855446067257749012544) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 1103500669115629636) (lf 3309863) (lf 3309863))) (node (node (lf 120407060603027) (lf 8412490002516081475612) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 125351036928052) (lf 14161584323) (lf 14161584323)) (node (lf 15504007367) (lf 9371972927815693402198) (lf 15504007367) (lf 15504007367)) (node (lf 3490139) (lf 7969849198544423469064) (lf 3490139) (lf 3490139))) (node (node (lf 29140078370853) (lf 8486457122796149047324) (lf 29140078370853) (lf 29140078370853)) (node (lf 182524098199620) (lf 1080989262411497524) (lf 182524098199620) (lf 182524098199620)) (node (lf 1974509) (lf 1103503963892465676) (lf 1974509) (lf 1974509)) (node (lf 963856091224653852) (lf 828753600967917590) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 9740205138888510980100) (lf 963870384875814966) (lf 8191327243009885143088) (lf 9740205138888510980100)) (node (lf 11879702695) (lf 119853881704488) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348821) (lf 1144030862041055290) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 1130522264866586662) (lf 3195139) (lf 3195139))) (node (node (lf 10182981059645083369476) (lf 117657073172566) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638576050203) (lf 8265060173910305767468) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862815) (lf 1117009263874179144) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309873) (lf 1103503968992739416) (lf 3309873) (lf 3309873))) (node (node (lf 990878240020267148) (lf 1080949679992504348) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311491) (lf 1116998268757737524) (lf 125907840311491) (lf 125907840311491)) (node (lf 16108011748) (lf 1117015860944126048) (lf 16108011748) (lf 16108011748)) (node (lf 3359079) (lf 7010429357724455305228) (lf 3359079) (lf 3359079))) (node (node (lf 88858040197222780681601030) (lf 94562832187432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854107422429315212) (lf 981884780365168694) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 1130514567077117972) (lf 2023635) (lf 2023635)) (node (lf 117656804573224) (lf 8781623039076013375510) (lf 117656804573224) (lf 117656804573224)))))) (node (node (node (node (node (lf 286725) (lf 126450682626059) (lf 7969786158045244817434) (lf 286725)) (node (lf 127005875298467) (lf 1035922479140667432) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 1080963973643714614) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 1130496975025029142) (lf 1859795) (lf 1859795))) (node (node (lf 1138699) (lf 1080963975456096310) (lf 972885284000301124) (lf 1138699)) (node (lf 16040452267) (lf 1080987063388209192) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882121) (lf 1117010363385823290) (lf 66526426882121) (lf 66526426882121)) (node (lf 3285391) (lf 1130507971483648042) (lf 3285391) (lf 3285391))) (node (node (lf 14295474325) (lf 1035947770123173978) (lf 14295474325) (lf 14295474325)) (node (lf 483357) (lf 9371900847131911159852) (lf 483357) (lf 483357)) (node (lf 1008928926708973726) (lf 119853881704520) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3522871) (lf 5460866824533992112136) (lf 3522871) (lf 3522871))) (node (node (lf 4228112407) (lf 819740898920677404) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 119852807815220) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098570) (lf 1103464381204840456) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359083) (lf 8191020978444014092300) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1204359) (lf 1026915282100977708) (lf 7969786163542802956324) (lf 1204359)) (node (lf 58827831861283) (lf 7113965608) (lf 58827831861283) (lf 58827831861283)) (node (lf 14295916691) (lf 7896161326730020814902) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 1130493676758532122) (lf 7986798647) (lf 7986798647))) (node (node (lf 95118293049477) (lf 126450682773515) (lf 8191327255104513048646) (lf 95118293049477)) (node (lf 132504104607919) (lf 1008900880973856812) (lf 132504104607919) (lf 132504104607919)) (node (lf 1117015867454570708) (lf 1117019159478976570) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293453) (lf 1103492971191943216) (lf 3293453) (lf 3293453))) (node (node (lf 1237141) (lf 1144040757645852683) (lf 1237141) (lf 1237141)) (node (lf 96114251522628260181950494) (lf 9371981911925203976236) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843417) (lf 981896876067078220) (lf 1843417) (lf 1843417)) (node (lf 3260743) (lf 828744803935240200) (lf 3260743) (lf 3260743))) (node (node (lf 1581215) (lf 1026906483658801180) (lf 1581215) (lf 1581215)) (node (lf 126457193447558) (lf 963886874261880884) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826572574823) (lf 1103490769484300296) (lf 69826572574823) (lf 69826572574823)) (node (lf 3424627) (lf 7231799298206673846292) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483134469) (lf 112155286732811) (lf 999900283486847014) (lf 2483134469)) (node (lf 3288703013) (lf 105557948629032) (lf 3288703013) (lf 3288703013)) (node (lf 119311307415701) (lf 918839882200645690) (lf 119311307415701) (lf 119311307415701)) (node (lf 25233924184) (lf 1130494776941264932) (lf 25233924184) (lf 25233924184))) (node (node (lf 81605370723245044590002182) (lf 1035933476472012864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 954857684640153644) (lf 1499191) (lf 1499191)) (node (lf 9224362949183415074970) (lf 9150539929242110165056) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293463) (lf 134706147819630) (lf 3293463) (lf 3293463))) (node (node (lf 14564139145) (lf 1144000075715117084) (lf 14564139145) (lf 14564139145)) (node (lf 106115691389105) (lf 100062672109620) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789605) (lf 9371981933915436531796) (lf 15369789605) (lf 15369789605)) (node (lf 3424597) (lf 828755799051681800) (lf 3424597) (lf 3424597))) (node (node (lf 11476983971) (lf 918820090991411228) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1035947767908483124) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139654084812974) (lf 1103478675124649996) (lf 139654084812974) (lf 139654084812974)) (node (lf 3408255) (lf 8191237155624174780436) (lf 3408255) (lf 3408255)))) (node (node (node (lf 73735) (lf 136347495333899) (lf 7969885246033140170794) (lf 73735)) (node (lf 3288719403) (lf 1117004865827602472) (lf 3288719403) (lf 3288719403)) (node (lf 119311441649815) (lf 131948912115770) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884563509310) (lf 1103478676869480486) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013707411) (lf 1008922874092453972) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 8412580083304722071596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701911) (lf 8855473088855513284672) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162411) (lf 1130534361507938372) (lf 3162411) (lf 3162411))) (node (node (lf 981871590588432522) (lf 85765799706652) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235375299) (lf 139646432919604) (lf 15235375299) (lf 15235375299)) (node (lf 15503777959) (lf 9150593986731289870426) (lf 15503777959) (lf 15503777959)) (node (lf 3375457) (lf 8191246156226359771144) (lf 3375457) (lf 3375457))) (node (node (lf 125905692565667) (lf 8265105201110486532124) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832738507) (lf 1117019159478976564) (lf 14832738507) (lf 14832738507)) (node (lf 974931) (lf 1103472078591655956) (lf 974931) (lf 974931)) (node (lf 94567328481320) (lf 7305703369191469744150) (lf 94567328481320) (lf 94567328481320))))) (node (node (node (node (lf 286731) (lf 136348502523944) (lf 8191210137324945391642) (lf 286731)) (node (lf 1035927981531652230) (lf 1144008871808172072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1835212) (lf 7896071254737473241142) (lf 1835212) (lf 1835212)) (node (lf 2040053) (lf 138001058545686) (lf 2040053) (lf 2040053))) (node (node (lf 614411) (lf 105557411708939) (lf 999907981276201030) (lf 614411)) (node (lf 8781505959783715651750) (lf 1144040757645852712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769417) (lf 119853881704506) (lf 66526963769417) (lf 66526963769417)) (node (lf 3482023) (lf 1103500667370799146) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 1144034161448697946) (lf 1237015) (lf 1237015)) (node (lf 434221) (lf 8265123224305089069100) (lf 434221) (lf 434221)) (node (lf 1843297) (lf 123152416637000) (lf 1843297) (lf 1843297)) (node (lf 3309887) (lf 8190984947447971807240) (lf 3309887) (lf 3309887))) (node (node (lf 1302679) (lf 8264961085922410414108) (lf 1302679) (lf 1302679)) (node (lf 1026937276495052932) (lf 131948912115764) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13355938164155175485482) (lf 1130493675550572552) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3506539) (lf 828752500785184780) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1335435) (lf 1116987274648551468) (lf 7969885242734605287460) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 100059450884136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569923) (lf 8265105215404137693238) (lf 14698569923) (lf 14698569923)) (node (lf 16712130775) (lf 134702523695130) (lf 16712130775) (lf 16712130775))) (node (node (lf 918820095354028164) (lf 131950724382778) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 131954281685166) (lf 1080958476085526572) (lf 131954281685166) (lf 131954281685166)) (node (lf 1558297154224275530) (lf 139646433312826) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260687) (lf 1103503966308384816) (lf 3260687) (lf 3260687))) (node (node (lf 1515671) (lf 774704900767809564) (lf 1515671) (lf 1515671)) (node (lf 140200686117039) (lf 9372026947921477763116) (lf 140200686117039) (lf 140200686117039)) (node (lf 7181492323) (lf 8265105231896812109908) (lf 7181492323) (lf 7181492323)) (node (lf 3457353) (lf 8191029983444245594120) (lf 3457353) (lf 3457353))) (node (node (lf 1843357) (lf 1116978477548388380) (lf 1843357) (lf 1843357)) (node (lf 48933166964805) (lf 1035944469373550644) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324303) (lf 1130522262853320712) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375481) (lf 7305658332095684329492) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630814725) (lf 117653515960331) (lf 8781505954281794551846) (lf 4630814725)) (node (lf 97318390292621) (lf 1026926274868150312) (lf 97318390292621) (lf 97318390292621)) (node (lf 9002984002601856041108) (lf 1008911876090232890) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089211) (lf 134702523777060) (lf 2089211) (lf 2089211))) (node (node (lf 1433735) (lf 123154362794056) (lf 1433735) (lf 1433735)) (node (lf 65425170161703) (lf 1026915279751823404) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832853197) (lf 9371909865326282195008) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 1130514569895690302) (lf 3244315) (lf 3244315))) (node (node (lf 50029725442067) (lf 7084324429206577840156) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115624272048) (lf 105557411708980) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369543845) (lf 9372062998708729348180) (lf 15369543845) (lf 15369543845)) (node (lf 3424599) (lf 891813890416492552) (lf 3424599) (lf 3424599))) (node (node (lf 15235113123) (lf 7822338307344378200092) (lf 15235113123) (lf 15235113123)) (node (lf 981896882577490058) (lf 1144034160575987764) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 24696987758) (lf 1130507969470382092) (lf 24696987758) (lf 24696987758)) (node (lf 3539327) (lf 8191327227616722354196) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1122439) (lf 100059450884107) (lf 7305766433879904206896) (lf 1122439)) (node (lf 3154468903) (lf 1026937269984591912) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571270) (lf 1117004865827602490) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1148555360443678942) (lf 1130507971215212582) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12013756563) (lf 1117009264881107028) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 9150449846254446313516) (lf 12953526455) (lf 12953526455)) (node (lf 105784551419033653416149022) (lf 1144019866924957760) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 1130525565549002822) (lf 3309867) (lf 3309867))) (node (node (lf 10537361557) (lf 954848888547082268) (lf 10537361557) (lf 10537361557)) (node (lf 55531042054213) (lf 963875879145439284) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 9371981937213971415130) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3514795) (lf 5534689831825006821388) (lf 3514795) (lf 3514795))) (node (node (lf 1026915284114751620) (lf 9150593952646429409308) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832738501) (lf 1117024657037197364) (lf 14832738501) (lf 14832738501)) (node (lf 2023669) (lf 1103478675661520916) (lf 2023669) (lf 2023669)) (node (lf 100064618266664) (lf 972878684648833046) (lf 100064618266664) (lf 100064618266664))))) (node (node (node (node (lf 548899) (lf 94567328546860) (lf 7453232293481722200100) (lf 548899)) (node (lf 26940786663433) (lf 4832264232) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 8486367065097252634678) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 1103490770423824406) (lf 8523817079) (lf 8523817079))) (node (node (lf 1663115) (lf 112155286781963) (lf 7305793463174249873470) (lf 1663115)) (node (lf 62126769446957) (lf 819749693805723692) (lf 62126769446957) (lf 62126769446957)) (node (lf 136903762043093) (lf 1035951066443415610) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211529) (lf 134702523875376) (lf 3211529) (lf 3211529))) (node (node (lf 10256777044239291965446) (lf 1117015862219309152) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35738356244535) (lf 9371927868729675431980) (lf 35738356244535) (lf 35738356244535)) (node (lf 23623114840) (lf 136347495776328) (lf 23623114840) (lf 23623114840)) (node (lf 3178821) (lf 7231790284410349322248) (lf 3178821) (lf 3178821))) (node (node (lf 12819095707) (lf 9371765730346996776988) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 963882476215304244) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676941) (lf 1103478674856214536) (lf 15906676941) (lf 15906676941)) (node (lf 3342703) (lf 8191102043237306908684) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597603) (lf 100064618266676) (lf 7305703377987562766374) (lf 1597603)) (node (lf 95669055742090) (lf 116553870164008) (lf 95669055742090) (lf 95669055742090)) (node (lf 48933972369429) (lf 9371927874227233570870) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114783927) (lf 1130511268944838682) (lf 17114783927) (lf 17114783927))) (node (node (lf 253969) (lf 139646432919563) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 7084369473998944649260) (lf 3959857203) (lf 3959857203)) (node (lf 12765570287405265141786) (lf 1008911876090298432) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195157) (lf 134703329247300) (lf 3195157) (lf 3195157))) (node (node (lf 1515669) (lf 864776894657396764) (lf 1515669) (lf 1515669)) (node (lf 864796144030826654) (lf 100060390408244) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 9150566961834990714964) (lf 15504007363) (lf 15504007363)) (node (lf 3293515) (lf 6125057697579801018376) (lf 3293515) (lf 3293515))) (node (node (lf 1335331) (lf 7822284264148849655836) (lf 1335331) (lf 1335331)) (node (lf 1477229061188665412) (lf 981902372551442484) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 110621361578709332567638062) (lf 1130534357481406472) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3473785) (lf 7305703368091958116372) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221568645) (lf 125351036878859) (lf 8191246172719034187814) (lf 13221568645)) (node (lf 130304007577741) (lf 116553870278696) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775721031) (lf 1080969471201902650) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007277) (lf 1103490771363348516) (lf 2007277) (lf 2007277))) (node (node (lf 3288473613) (lf 139647037456456) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 1116987273641410604) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 9371927879724791709760) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 1130534361105285182) (lf 3211559) (lf 3211559))) (node (node (lf 85232590831888008332066826) (lf 7895981168451274506268) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 117653516009524) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219142) (lf 9371927891819419615318) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391835) (lf 1071957875511640072) (lf 3391835) (lf 3391835))) (node (node (lf 55528088969251) (lf 9150503880653881835548) (lf 55528088969251) (lf 55528088969251)) (node (lf 119860392116362) (lf 1117015860944044084) (lf 119860392116362) (lf 119860392116362)) (node (lf 1974511) (lf 1103492968776024076) (lf 1974511) (lf 1974511)) (node (lf 819740903148535836) (lf 8191048005539336503318) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 1122313) (lf 100064618414134) (lf 7969885249331675054128) (lf 1122313)) (node (lf 7449468967) (lf 1008923970718318632) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061472918) (lf 116555346772026) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9408965512754617893054) (lf 1130512369261789222) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 46732801187861) (lf 1026938371845161046) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261814) (lf 1008900880974020652) (lf 136352328261814) (lf 136352328261814)) (node (lf 140202833862875) (lf 1008922871206674504) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178801) (lf 1130525565817438282) (lf 3178801) (lf 3178801))) (node (node (lf 10537312397) (lf 1026906483658752028) (lf 10537312397) (lf 10537312397)) (node (lf 97926681115941660810297348) (lf 1035933474257109044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712081637) (lf 9150612004428334268512) (lf 16712081637) (lf 16712081637)) (node (lf 3457381) (lf 6272559594774731063308) (lf 3457381) (lf 3457381))) (node (node (lf 1368103) (lf 94561490010152) (lf 1368103) (lf 1368103)) (node (lf 15906480269) (lf 918834384642457654) (lf 15906480269) (lf 15906480269)) (node (lf 2007219) (lf 1130507970007253012) (lf 2007219) (lf 2007219)) (node (lf 112159246352424) (lf 7969876227838769135638) (lf 112159246352424) (lf 112159246352424))))) (node (node (node (node (lf 1204357) (lf 94567060275244) (lf 7305676355290286866468) (lf 1204357)) (node (lf 1400875) (lf 119852807651368) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 963870381587365942) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 1103500666028621846) (lf 8523800679) (lf 8523800679))) (node (node (lf 80999653353768227677749252) (lf 117657073008698) (lf 8191246189211708604484) (lf 80999653353768227677749252)) (node (lf 91882494649641645491191824) (lf 918828887084269612) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16711885015) (lf 1117018059967332410) (lf 16711885015) (lf 16711885015)) (node (lf 3326217) (lf 1103489672657010736) (lf 3326217) (lf 3326217))) (node (node (lf 14429708439) (lf 1080990363735162982) (lf 14429708439) (lf 14429708439)) (node (lf 69823216705591) (lf 9371954890327439704108) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321433) (lf 9150539935839179931724) (lf 15101321433) (lf 15101321433)) (node (lf 3342661) (lf 8781316786604770230280) (lf 3342661) (lf 3342661))) (node (node (lf 14966841503) (lf 954848888547131420) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 112157300195380) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1957999) (lf 1103486371437723656) (lf 1957999) (lf 1957999)) (node (lf 3457393) (lf 972878683977744396) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1409359877) (lf 9328607284) (lf 882806693175001126) (lf 1409359877)) (node (lf 26941055131685) (lf 7114014760) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531272257522401300) (lf 9371981917422762115126) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2039929) (lf 1130522264061280282) (lf 2039929) (lf 2039929))) (node (node (lf 253959) (lf 954868683447631936) (lf 253959) (lf 253959)) (node (lf 100067571941522) (lf 9371765739143089799212) (lf 100067571941522) (lf 100067571941522)) (node (lf 122610245001371) (lf 8265060184905422045248) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 134704671424600) (lf 3162391) (lf 3162391))) (node (node (lf 14564139157) (lf 1008892084880736284) (lf 14564139157) (lf 14564139157)) (node (lf 1144019320927797406) (lf 981884780365135924) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 195719848542244) (lf 8855446078252865290324) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457357) (lf 828753600028393480) (lf 3457357) (lf 3457357))) (node (node (lf 11208532131) (lf 8486367050803601473564) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 1080981565829988404) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203907735727) (lf 1130488178260787212) (lf 140203907735727) (lf 140203907735727)) (node (lf 3219847) (lf 972878684514615316) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 7113965579) (lf 855785095679164458) (lf 11074183301)) (node (lf 1062946280693907596) (lf 136347495497768) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215151174) (lf 117653516124218) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089087) (lf 1103503965503078436) (lf 2089087) (lf 2089087))) (node (node (lf 1812111379) (lf 963886877550231636) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 7822284272944942678060) (lf 135802102669479) (lf 135802102669479)) (node (lf 8265136760400524181660) (lf 9150593972437638709312) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326247) (lf 1130522266879852612) (lf 3326247) (lf 3326247))) (node (node (lf 711654513434574986) (lf 774704904928591900) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235326147) (lf 126450682773556) (lf 15235326147) (lf 15235326147)) (node (lf 15504007335) (lf 9371981935014948159574) (lf 15504007335) (lf 15504007335)) (node (lf 3244383) (lf 7305793433487435923464) (lf 3244383) (lf 3244383))) (node (node (lf 55528357437477) (lf 954848890023739420) (lf 55528357437477) (lf 55528357437477)) (node (lf 182524098199564) (lf 1117018059967332404) (lf 182524098199564) (lf 182524098199564)) (node (lf 16175177905) (lf 1130525561656688652) (lf 16175177905) (lf 16175177905)) (node (lf 1008892087498440732) (lf 7010510428015306260502) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 79791760605864921497911300) (lf 1008906381418037302) (lf 8781623053369664536624) (lf 79791760605864921497911300)) (node (lf 12819243183) (lf 1080983764853276712) (lf 12819243183) (lf 12819243183)) (node (lf 48934106603593) (lf 981902372551442490) (lf 48934106603593) (lf 48934106603593)) (node (lf 3219847) (lf 1130525563401519142) (lf 3219847) (lf 3219847))) (node (node (lf 10182981059645553156100) (lf 1080981567373705302) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11584834533905444192282) (lf 9150503889449974857772) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 140202699612375) (lf 1144030862041055304) (lf 140202699612375) (lf 140202699612375)) (node (lf 3391797) (lf 1130525566756962392) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 1116978477548339228) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 1144019866924613684) (lf 125908377182403) (lf 125908377182403)) (node (lf 16644882660) (lf 9372063005305799114848) (lf 16644882660) (lf 16644882660)) (node (lf 3408231) (lf 7231790286609372577804) (lf 3408231) (lf 3408231))) (node (node (lf 88859811084653856798556166) (lf 954857684640038952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 1008906378532044854) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 1130534358286712852) (lf 2023603) (lf 2023603)) (node (lf 119855827861544) (lf 828753601236353050) (lf 119855827861544) (lf 119855827861544)))))) (node (node (node (node (node (lf 548869) (lf 9060565032) (lf 855785094605422618) (lf 548869)) (node (lf 819750800901554310) (lf 94565113888808) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 1116992771199549494) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 1103478675795738646) (lf 1859763) (lf 1859763))) (node (node (lf 106507) (lf 1116992772206690358) (lf 999906881764573252) (lf 106507)) (node (lf 12819226791) (lf 1117015860944044072) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332425) (lf 1144031961552699450) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293443) (lf 1130511270018580522) (lf 3293443) (lf 3293443))) (node (node (lf 14295408773) (lf 1035947770391609434) (lf 14295408773) (lf 14295408773)) (node (lf 532533) (lf 8486466138791496826924) (lf 532533) (lf 532533)) (node (lf 1144037465621479582) (lf 1080983764853276744) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3391803) (lf 828739306377019400) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 7527091322972686172188) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276964839618) (lf 123151745351732) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1630363545429098538) (lf 1130485978969063432) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391851) (lf 8781316788803793485836) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335431) (lf 1026915279751708683) (lf 882806693040783396) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 131948911951912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698602707) (lf 8265096208204882935862) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 1130494776270176282) (lf 7986667575) (lf 7986667575))) (node (node (lf 112710479093893) (lf 7114014731) (lf 112710479093893) (lf 112710479093893)) (node (lf 132504104607917) (lf 1026915279751774252) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 1144040757645852730) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 1130514568956166192) (lf 3162383) (lf 3162383))) (node (node (lf 12416376981) (lf 131950724382826) (lf 12416376981) (lf 12416376981)) (node (lf 106115691372719) (lf 1116987273641803820) (lf 106115691372719) (lf 106115691372719)) (node (lf 1859683) (lf 9371927886321861476428) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 7231799291609604079624) (lf 3293511) (lf 3293511))) (node (node (lf 1843359) (lf 1035913683047759900) (lf 1843359) (lf 1843359)) (node (lf 1035945575395639430) (lf 981901273039798324) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826438324327) (lf 1130512367248523272) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506547) (lf 7231817312605183361044) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630618117) (lf 116557292929076) (lf 1071957877524906022) (lf 4630618117)) (node (lf 26941055082509) (lf 918839882200645672) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330671253) (lf 954868679756480570) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130777) (lf 1130496975964553252) (lf 16712130777) (lf 16712130777))) (node (node (lf 1302667) (lf 1116998270033264704) (lf 1302667) (lf 1302667)) (node (lf 34638307680295) (lf 963864884029112364) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956382669815962) (lf 9371900858127027437632) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326231) (lf 138004682702958) (lf 3326231) (lf 3326231))) (node (node (lf 972878684649324680) (lf 774704901304713244) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953575609) (lf 1080963973643681844) (lf 12953575609) (lf 12953575609)) (node (lf 125909316706469) (lf 1117009263874359380) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473749) (lf 828759097586614280) (lf 3473749) (lf 3473749))) (node (node (lf 12013854883) (lf 954848888547246108) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 119853881704500) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1144046262788341934) (lf 1130500272888872972) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3441023) (lf 8781532965983954173972) (lf 3441023) (lf 3441023)))) (node (node (node (lf 188423) (lf 136348770959412) (lf 882806693846089776) (lf 188423)) (node (lf 3288719399) (lf 963886874261880872) (lf 3288719399) (lf 3288719399)) (node (lf 118211661586583) (lf 136347495497786) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884026638398) (lf 1130500274633703462) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14161191059) (lf 1026937272333533268) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 8486367059599694495788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451415) (lf 9150620994035402981440) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 1130514570432561222) (lf 3195179) (lf 3195179))) (node (node (lf 1286173) (lf 864776894657495068) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 105557948629044) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 9371972930014716657754) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408225) (lf 7969903241739952013320) (lf 3408225) (lf 3408225))) (node (node (lf 125905692565637) (lf 9150548916650155622428) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906480331) (lf 1144040757645852724) (lf 15906480331) (lf 15906480331)) (node (lf 811091) (lf 1103473178103300116) (lf 811091) (lf 811091)) (node (lf 9060122664) (lf 7969786155846221561878) (lf 9060122664) (lf 9060122664))))) (node (node (node (node (lf 548875) (lf 136348770959400) (lf 828753601907441700) (lf 548875)) (node (lf 8486322024707295297670) (lf 100059182432296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1966284) (lf 8043645207327418089526) (lf 1966284) (lf 1966284)) (node (lf 2007269) (lf 1130507970141470742) (lf 2007269) (lf 2007269))) (node (node (lf 1155211) (lf 105562444922938) (lf 1071965575314260038) (lf 1155211)) (node (lf 1450033) (lf 131948912394280) (lf 1450033) (lf 1450033)) (node (lf 12691792317210438565960) (lf 1080983764853276730) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3547567) (lf 1130522265135022122) (lf 3547567) (lf 3547567))) (node (node (lf 10256632915856606773254) (lf 1026943869403299936) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 434205) (lf 8486484153190006341676) (lf 434205) (lf 434205)) (node (lf 193520556818520) (lf 1117015860944044104) (lf 193520556818520) (lf 193520556818520)) (node (lf 3350935) (lf 5534689829625983565832) (lf 3350935) (lf 3350935))) (node (node (lf 1564831) (lf 8486322014807327686684) (lf 1564831) (lf 1564831)) (node (lf 8412670172895966150788) (lf 136347495497780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177957) (lf 1103473177297993736) (lf 16175177957) (lf 16175177957)) (node (lf 3539307) (lf 828753600296828940) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597579) (lf 1144008872412823596) (lf 828755801064947750) (lf 1597579)) (node (lf 96218878664867) (lf 1144014369366392872) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698569875) (lf 9150548930943806783542) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 138001058578458) (lf 16712130743) (lf 16712130743))) (node (node (lf 918828891447050372) (lf 136347495383051) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131954281685164) (lf 1116987273641361452) (lf 131954281685164) (lf 131954281685164)) (node (lf 1558297154224275482) (lf 1144046255204073530) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293455) (lf 1130525564072607792) (lf 3293455) (lf 3293455))) (node (node (lf 1777815) (lf 85765396955164) (lf 1777815) (lf 1777815)) (node (lf 140200686117023) (lf 9372062976718496792620) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504023779) (lf 963886875604074580) (lf 15504023779) (lf 15504023779)) (node (lf 3162443) (lf 828747002958528520) (lf 3162443) (lf 3162443))) (node (node (lf 15101075613) (lf 1144000075715264540) (lf 15101075613) (lf 15101075613)) (node (lf 40136939708425) (lf 1080980466318344244) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324271) (lf 1103503963624030216) (lf 69826438324271) (lf 69826438324271)) (node (lf 3408249) (lf 7969741118750436147220) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9463472261) (lf 119852807651339) (lf 7305793449980110340134) (lf 9463472261)) (node (lf 95119232770189) (lf 105560230330408) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002017000365523092) (lf 1026926274868150330) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056411) (lf 138001058660388) (lf 2056411) (lf 2056411))) (node (node (lf 1433759) (lf 125353386082376) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578662) (lf 1035922479140782124) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853149) (lf 8265123235300205346880) (lf 14832853149) (lf 14832853149)) (node (lf 3293467) (lf 1103500668712976446) (lf 3293467) (lf 3293467))) (node (node (lf 50031738724379) (lf 774704902646890524) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 4832313396) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 8412697199984778100822) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277145) (lf 909828288926007304) (lf 3277145) (lf 3277145))) (node (node (lf 8338730055520019054755) (lf 8043699236229295472668) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112163810721930) (lf 1026943867054456884) (lf 112163810721930) (lf 112163810721930)) (node (lf 202317723713584) (lf 1103489670241091596) (lf 202317723713584) (lf 202317723713584)) (node (lf 774704900767711243) (lf 6125012669280108625942) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1237127) (lf 100064886734902) (lf 7969849220534656024624) (lf 1237127)) (node (lf 4228243499) (lf 1080980466318344232) (lf 4228243499) (lf 4228243499)) (node (lf 8191327264458147414166) (lf 1144026463994478650) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1148555360443678910) (lf 1103489671985922086) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14161240211) (lf 1117009265149542484) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 9371810775139363586092) (lf 136902151184567) (lf 136902151184567)) (node (lf 105785658228184424664121374) (lf 9372026958916594040896) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326251) (lf 1130534361642156102) (lf 3326251) (lf 3326251))) (node (node (lf 10537361549) (lf 963856087936040988) (lf 10537361549) (lf 10537361549)) (node (lf 55531042086981) (lf 981890277923356724) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175128805) (lf 1080983764853407834) (lf 16175128805) (lf 16175128805)) (node (lf 3375461) (lf 5682263784414951669772) (lf 3375461) (lf 3375461))) (node (node (lf 125355399856260) (lf 1116978477548781596) (lf 125355399856260) (lf 125355399856260)) (node (lf 15906480325) (lf 1144046255204073524) (lf 15906480325) (lf 15906480325)) (node (lf 2056437) (lf 1130500273425743892) (lf 2056437) (lf 2056437)) (node (lf 3892641803) (lf 999900282413105174) (lf 3892641803) (lf 3892641803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94561892663303) (lf 7969741127546529169444) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 112155286732840) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839167571) (lf 864791191127326774) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 1130512368188047382) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 112159514787898) (lf 7969876249829001691198) (lf 1155085)) (node (lf 62126769446953) (lf 94561892728876) (lf 62126769446953) (lf 62126769446953)) (node (lf 14564384981) (lf 123152416636986) (lf 14564384981) (lf 14564384981)) (node (lf 3227913) (lf 138001058758704) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279781031942) (lf 1035953267681312868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956091) (lf 8412724198492798189612) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321437) (lf 1144050653250650184) (lf 15101321437) (lf 15101321437)) (node (lf 3195205) (lf 7305577260705321746440) (lf 3195205) (lf 3195205))) (node (node (lf 14966579355) (lf 864776894657544220) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 981896874993221684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 1130500272620437512) (lf 15906676909) (lf 15906676909)) (node (lf 3375473) (lf 828759097855049740) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7158066364012550996100) (lf 100059182432267) (lf 7453277330577507614758) (lf 7158066364012550996100)) (node (lf 94569476931722) (lf 117653516009512) (lf 94569476931722) (lf 94569476931722)) (node (lf 48933972254741) (lf 9150593966940080570422) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 1130512368456482842) (lf 16577781975) (lf 16577781975))) (node (node (lf 385041) (lf 139647305891898) (lf 385041) (lf 385041)) (node (lf 3959873587) (lf 7896026213243641315372) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350219) (lf 1116998268757803072) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227925) (lf 134703463465030) (lf 3227925) (lf 3227925))) (node (node (lf 1777813) (lf 918820090991149084) (lf 1777813) (lf 1777813)) (node (lf 1144019871287656622) (lf 918834384642424884) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15504007331) (lf 9371927890719907987540) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 828752500516749320) (lf 3342667) (lf 3342667))) (node (node (lf 2617548835) (lf 7896071240443822080028) (lf 2617548835) (lf 2617548835)) (node (lf 1477229061188648968) (lf 1008923970718318644) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 110621361578709332299202606) (lf 1103463281961631756) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3506553) (lf 7969786154746709934100) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000375941) (lf 126452897726516) (lf 7969903258232626429990) (lf 10000375941)) (node (lf 130303739076749) (lf 123151745351720) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775720983) (lf 1116998268757737530) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007261) (lf 1103492970386636836) (lf 2007261) (lf 2007261))) (node (node (lf 3288473609) (lf 981896878281670732) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 1144008871808286764) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804045) (lf 8412724209487914467392) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 1103490773510832196) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897477251082) (lf 8043555121041219354652) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13356277955) (lf 119852807700532) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219110) (lf 8412724221582542372950) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440987) (lf 7231979435594699227144) (lf 3440987) (lf 3440987))) (node (node (lf 29140078338083) (lf 7896161312436369653788) (lf 29140078338083) (lf 29140078338083)) (node (lf 1679437) (lf 1035953265466703924) (lf 1679437) (lf 1679437)) (node (lf 16175194289) (lf 1130514566540247052) (lf 16175194289) (lf 16175194289)) (node (lf 85765799510027) (lf 7305649325995941199894) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 40134926016521) (lf 954863185621057590) (lf 8191246178216592326704) (lf 40134926016521)) (node (lf 7449600047) (lf 1117010363385823272) (lf 7449600047) (lf 7449600047)) (node (lf 9076798001593970114710) (lf 1080980466318344250) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 1130514568285077542) (lf 3162371) (lf 3162371))) (node (node (lf 10182836931262867980292) (lf 1035945571099918422) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4228341787) (lf 1116987273641525292) (lf 4228341787) (lf 4228341787)) (node (lf 140202833862871) (lf 1026937269984591944) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211569) (lf 1103512764146368586) (lf 3211569) (lf 3211569))) (node (node (lf 14832345229) (lf 1035913683047710748) (lf 14832345229) (lf 14832345229)) (node (lf 97926681115943859833552900) (lf 105560230330420) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136355549855972) (lf 9371972933313251541088) (lf 136355549855972) (lf 136355549855972)) (node (lf 3506533) (lf 6493920523659648335884) (lf 3506533) (lf 3506533))) (node (node (lf 56628540153895) (lf 94561892663336) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793800333) (lf 954863182198292534) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056439) (lf 1103489670777962516) (lf 2056439) (lf 2056439)) (node (lf 112155286634507) (lf 7969885235038023893014) (lf 112155286634507) (lf 112155286634507))))) (node (node (node (node (lf 1335429) (lf 918828887084204043) (lf 828759099465662500) (lf 1335429)) (node (lf 58826892337187) (lf 123151745187880) (lf 58826892337187) (lf 58826892337187)) (node (lf 14430150867) (lf 1008906378532159542) (lf 14430150867) (lf 14430150867)) (node (lf 8523800663) (lf 1103503964563554326) (lf 8523800663) (lf 8523800663))) (node (node (lf 81000833945388945089052676) (lf 119852807700491) (lf 8191327254005001420868) (lf 81000833945388945089052676)) (node (lf 91882494649641645491159056) (lf 954857684640104492) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15101272277) (lf 1144039658134208570) (lf 15101272277) (lf 15101272277)) (node (lf 3178765) (lf 1130511270421233712) (lf 3178765) (lf 3178765))) (node (node (lf 14429905047) (lf 1117019160485757030) (lf 14429905047) (lf 14429905047)) (node (lf 96111964126363120197550110) (lf 9150611975841031946284) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843423) (lf 9371900864724097204300) (lf 1843423) (lf 1843423)) (node (lf 3162439) (lf 6051207670890045292552) (lf 3162439) (lf 3162439))) (node (node (lf 1302685) (lf 963856087936090140) (lf 1302685) (lf 1302685)) (node (lf 98531217821735768159698950) (lf 1080976068271767604) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929895) (lf 1130507969201946632) (lf 62129856929895) (lf 62129856929895)) (node (lf 3482023) (lf 7453376395475658784780) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 105557411659787) (lf 891813892429758502) (lf 2483101701)) (node (lf 3288703019) (lf 131948912001064) (lf 3288703019) (lf 3288703019)) (node (lf 119311307530437) (lf 1144014369366818870) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307161176) (lf 1130525562596212762) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 385055) (lf 963875882433953856) (lf 385055) (lf 385055)) (node (lf 3557187621) (lf 864785690750566444) (lf 3557187621) (lf 3557187621)) (node (lf 9224371956933029675210) (lf 7896161332227578953792) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211543) (lf 138003206307928) (lf 3211543) (lf 3211543))) (node (node (lf 1515657) (lf 1026906483658653724) (lf 1515657) (lf 1515657)) (node (lf 1581121) (lf 1008906378532012084) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 9150593983432754987092) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490125) (lf 7305658325498614562824) (lf 3490125) (lf 3490125))) (node (node (lf 11476967587) (lf 8855301932278463594524) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 1117010363385823284) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203773452463) (lf 1130493675819008012) (lf 140203773452463) (lf 140203773452463)) (node (lf 3416479) (lf 7305793440084505690132) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 131948911951883) (lf 882806693443436586) (lf 13221666949)) (node (lf 1062944631225090188) (lf 954875276826345512) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151126) (lf 119852807815226) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438225983) (lf 1130525563267301412) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812127763) (lf 963886874261880843) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 7896071249239915102252) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 9371954901322555981888) (lf 1826911) (lf 1826911)) (node (lf 3424553) (lf 1103503967650562116) (lf 3424553) (lf 3424553))) (node (node (lf 8043492070650799079562) (lf 8855211860285916020764) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 7114014772) (lf 13624729795) (lf 13624729795)) (node (lf 16040911047) (lf 9372062999808240975958) (lf 16040911047) (lf 16040911047)) (node (lf 3277151) (lf 7969876220142187741192) (lf 3277151) (lf 3277151))) (node (node (lf 55528894308389) (lf 8855392004271011168284) (lf 55528894308389) (lf 55528894308389)) (node (lf 1495237412451287052) (lf 1144039658134208564) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177905) (lf 1130534357749841932) (lf 16175177905) (lf 16175177905)) (node (lf 1116978478555529244) (lf 7305658333195195957270) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 9740205152082650513412) (lf 1026920777309929483) (lf 972881985465417790) (lf 9740205152082650513412)) (node (lf 16040468655) (lf 1117012562409111592) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882133) (lf 1035945568885194810) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227907) (lf 1130534359494672422) (lf 3227907) (lf 3227907))) (node (node (lf 10537312403) (lf 1117010364392734806) (lf 10537312403) (lf 10537312403)) (node (lf 532539) (lf 8265096202707324796972) (lf 532539) (lf 532539)) (node (lf 140202699612319) (lf 1008923970718318664) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522869) (lf 1103512765085892696) (lf 3522869) (lf 3522869))) (node (node (lf 2080595991) (lf 1144000075715215388) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 112155286896692) (lf 125908377247941) (lf 125908377247941)) (node (lf 16644964582) (lf 1130480481410842632) (lf 16644964582) (lf 16644964582)) (node (lf 3424615) (lf 7305577262904345001996) (lf 3424615) (lf 3424615))) (node (node (lf 88859811120685952419553286) (lf 963864884028997672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 1026920777309962294) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 1130488178931875862) (lf 2056419) (lf 2056419)) (node (lf 123154362794024) (lf 7305658335394219212826) (lf 123154362794024) (lf 123154362794024)))))) (node (node (node (node (node (lf 286727) (lf 9329000488) (lf 972878684917268506) (lf 286727)) (node (lf 1035923583015338118) (lf 1080958476085461032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16175079629) (lf 1144014369366425654) (lf 16175079629) (lf 16175079629)) (node (lf 1728691) (lf 1130500273559961622) (lf 1728691) (lf 1728691))) (node (node (lf 221195) (lf 1116992772475125814) (lf 1071964475802632260) (lf 221195)) (node (lf 16040452263) (lf 1117018059967332392) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 1008926169741606970) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 1130512369530224682) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670533) (lf 119856096428122) (lf 117108525670533) (lf 117108525670533)) (node (lf 532525) (lf 9150548925446248644652) (lf 532525) (lf 532525)) (node (lf 1144037465621446814) (lf 1144034160575987784) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3244351) (lf 7305541231908302716936) (lf 3244351) (lf 3244351))) (node (node (lf 6375858207) (lf 7822239228152575868956) (lf 6375858207) (lf 6375858207)) (node (lf 954875284410613892) (lf 126450682888244) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630363545428901930) (lf 1130488177992351752) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3441003) (lf 7305586270103599759372) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597575) (lf 94565113888779) (lf 891813892295540772) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 136347495333928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134467) (lf 9150539923744552026166) (lf 14430134467) (lf 14430134467)) (node (lf 17114800375) (lf 1130496975293464602) (lf 17114800375) (lf 17114800375))) (node (node (lf 112711552966797) (lf 9329000506) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995961004) (lf 1035922479140732972) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232909840411) (lf 131948912394298) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 1103500667773452336) (lf 3211535) (lf 3211535))) (node (node (lf 14563860629) (lf 136348770959466) (lf 14563860629) (lf 14563860629)) (node (lf 106115691372703) (lf 1144008871808679980) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913040483) (lf 9150593979034708475980) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 7305586267904576503816) (lf 3342663) (lf 3342663))) (node (node (lf 15101075615) (lf 85769020981276) (lf 15101075615) (lf 15101075615)) (node (lf 126458200121478) (lf 1008922871206674484) (lf 126458200121478) (lf 126458200121478)) (node (lf 61030076833871) (lf 1130514566271811592) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539315) (lf 828753600833699860) (lf 3539315) (lf 3539315)))) (node (node (node (lf 2483200005) (lf 116553870114827) (lf 7305766428382346068006) (lf 2483200005)) (node (lf 11068262641749675245580) (lf 954868679756480552) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9003002018649834406084) (lf 963875879145439290) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16711884985) (lf 1103478676735262756) (lf 16711884985) (lf 16711884985))) (node (node (lf 1433739) (lf 116557292929096) (lf 1433739) (lf 1433739)) (node (lf 34638307680279) (lf 981879282807029804) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101305051) (lf 8043744292016778559552) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 1130511271360757822) (lf 3162395) (lf 3162395))) (node (node (lf 1269787) (lf 6715389547731715719196) (lf 1269787) (lf 1269787)) (node (lf 12953575601) (lf 1116992771199516724) (lf 12953575601) (lf 12953575601)) (node (lf 15906676933) (lf 1144030862041235540) (lf 15906676933) (lf 15906676933)) (node (lf 3490133) (lf 7969786148149640167432) (lf 3490133) (lf 3490133))) (node (node (lf 15235080355) (lf 1008892084880998428) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 1080983764853276724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139654017630382) (lf 134702523580428) (lf 139654017630382) (lf 139654017630382)) (node (lf 3473791) (lf 7969885233938512265236) (lf 3473791) (lf 3473791)))) (node (node (node (lf 319495) (lf 139646432870411) (lf 891813893100847152) (lf 319495)) (node (lf 4228259887) (lf 981901273039798312) (lf 4228259887) (lf 4228259887)) (node (lf 122609976533143) (lf 954875276826345530) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310257855) (lf 134702523793446) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403111059) (lf 1035944471588290644) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 864785693569187884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451407) (lf 1080969471202246720) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 1103500669249847366) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 85766739230748) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 918839882200645684) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 1035947768177016922) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440993) (lf 8191327221019652587528) (lf 3440993) (lf 3440993))) (node (node (lf 94569074278532) (lf 9150566931048665137180) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758980237) (lf 136347495776308) (lf 13758980237) (lf 13758980237)) (node (lf 811059) (lf 1130494775867523092) (lf 811059) (lf 811059)) (node (lf 3489988619) (lf 882806692101259286) (lf 3489988619) (lf 3489988619))))) (node (node (node (node (lf 286739) (lf 139646432772107) (lf 7231871364596804927524) (lf 286739)) (node (lf 26940786663461) (lf 3892740136) (lf 26940786663461) (lf 26940786663461)) (node (lf 16107962572) (lf 8265006136212335362102) (lf 16107962572) (lf 16107962572)) (node (lf 2007253) (lf 1103489670912180246) (lf 2007253) (lf 2007253))) (node (node (lf 1269899) (lf 9060286522) (lf 999917876880851032) (lf 1269899)) (node (lf 35737416605737) (lf 139646433312808) (lf 35737416605737) (lf 35737416605737)) (node (lf 12691900403601495457864) (lf 1117012562409111610) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3383707) (lf 1130525563669954602) (lf 3383707) (lf 3383707))) (node (node (lf 10256777031044682629126) (lf 1035951068658057312) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 368669) (lf 981879283881033772) (lf 368669) (lf 368669)) (node (lf 193520556818520) (lf 1144037459110920264) (lf 193520556818520) (lf 193520556818520)) (node (lf 3440961) (lf 6124985639985762959368) (lf 3440961) (lf 3440961))) (node (node (lf 1826975) (lf 819740901202378780) (lf 1826975) (lf 1826975)) (node (lf 1026937276964839556) (lf 139646433034292) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175177933) (lf 1130494775062216712) (lf 16175177933) (lf 16175177933)) (node (lf 3285391) (lf 7305658327697637818380) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 1144008871808172043) (lf 8781415882289246978086) (lf 1335443)) (node (lf 783720904639398026) (lf 105557411708968) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1744981) (lf 9371909859828724056118) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 1130507970409906202) (lf 17114783975) (lf 17114783975))) (node (node (lf 918828892453707914) (lf 136348770959418) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1466419) (lf 1144008871808237612) (lf 1466419) (lf 1466419)) (node (lf 1558297154224209946) (lf 954868679756546112) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326223) (lf 1130534360165761072) (lf 3326223) (lf 3326223))) (node (node (lf 14564139159) (lf 819740897712603164) (lf 14564139159) (lf 14564139159)) (node (lf 140200551833775) (lf 100059450884148) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789635) (lf 9150548947436481200212) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 7305604282303086018568) (lf 3195211) (lf 3195211))) (node (node (lf 1843393) (lf 864776895194464284) (lf 1843393) (lf 1843393)) (node (lf 48933166964745) (lf 1117009263874179124) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438291535) (lf 1130525561388253192) (lf 69826438291535) (lf 69826438291535)) (node (lf 3424633) (lf 7231889370199221420052) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000343173) (lf 123154362794036) (lf 7969876236634862157862) (lf 10000343173)) (node (lf 97318390243469) (lf 1144019866924613672) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834291348) (lf 1035933474257109050) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056429) (lf 1130507971080994852) (lf 2056429) (lf 2056429))) (node (node (lf 95668115947654) (lf 126452897726536) (lf 95668115947654) (lf 95668115947654)) (node (lf 11437512784544503578646) (lf 94565114003500) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305045) (lf 981890278997311552) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 1130522266477199422) (lf 3195173) (lf 3195173))) (node (node (lf 50031738740763) (lf 7527046286976412385308) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 112155286782004) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 981902373625217110) (lf 1892455) (lf 1892455)) (node (lf 3342681) (lf 972878683709308936) (lf 3342681) (lf 3342681))) (node (node (lf 1351717) (lf 8486421093999130017820) (lf 1351717) (lf 1351717)) (node (lf 119860459298954) (lf 123152416636980) (lf 119860459298954) (lf 119860459298954)) (node (lf 24696987696) (lf 1103490769752735756) (lf 24696987696) (lf 24696987696)) (node (lf 85765396856843) (lf 7010456384819777716246) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 1368199) (lf 864791193073483830) (lf 7305793455477668479024) (lf 1368199)) (node (lf 7449468971) (lf 1117009263874179112) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061571222) (lf 963886874261880890) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1148555360443547838) (lf 1130511269750145062) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7748434236364146507923) (lf 1008923973335646294) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 954857684640268332) (lf 16711622839) (lf 16711622839)) (node (lf 105785658223678075989245982) (lf 1117004865827602504) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391789) (lf 1103500669518282826) (lf 3391789) (lf 3391789))) (node (node (lf 86322065875085) (lf 981870486713958428) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 1008911876090232884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16711999717) (lf 9372026973210245202010) (lf 16711999717) (lf 16711999717)) (node (lf 3391845) (lf 6051198665889813790732) (lf 3391845) (lf 3391845))) (node (node (lf 1026915284114751620) (lf 1144000075715657756) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758931085) (lf 1144050653250650164) (lf 13758931085) (lf 13758931085)) (node (lf 2007267) (lf 134702523645972) (lf 2007267) (lf 2007267)) (node (lf 105562176487464) (lf 8191210135125922136086) (lf 105562176487464) (lf 105562176487464))))) (node (node (node (node (lf 1106053) (lf 94561892663307) (lf 6494019616045590200356) (lf 1106053)) (node (lf 1333091880732508196) (lf 116553870114856) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6107603027) (lf 9371810780636921724982) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 1103492969447112726) (lf 8121147479) (lf 8121147479))) (node (node (lf 24740152582149) (lf 116553870163979) (lf 7969885257028256448574) (lf 24740152582149)) (node (lf 91880723694654925561987088) (lf 864785690750517292) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136904298930391) (lf 1117015860944044090) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260681) (lf 1103486374122078256) (lf 3260681) (lf 3260681))) (node (node (lf 12282159251) (lf 125351439925259) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956087) (lf 8486511174787770613804) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321437) (lf 8043735291414593568844) (lf 15101321437) (lf 15101321437)) (node (lf 3260741) (lf 7969660047360073564168) (lf 3260741) (lf 3260741))) (node (node (lf 12819095703) (lf 85766739279900) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 1008918473160097844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906480301) (lf 134702523547656) (lf 15906480301) (lf 15906480301)) (node (lf 3408241) (lf 7305703363693911605260) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1089541) (lf 100064886702132) (lf 7969786164642314584102) (lf 1089541)) (node (lf 95668988559498) (lf 119852807700520) (lf 95668988559498) (lf 95668988559498)) (node (lf 1531272257522516036) (lf 9371954895824997842998) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577781943) (lf 1103492969715548186) (lf 16577781943) (lf 16577781943))) (node (node (lf 647185) (lf 105562176553024) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 8264961094718503436332) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350171) (lf 7822338327135587500096) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277077) (lf 138001998348358) (lf 3277077) (lf 3277077))) (node (node (lf 12416360585) (lf 954848888546983964) (lf 12416360585) (lf 12416360585)) (node (lf 1144019871287656606) (lf 954863182198259764) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876069) (lf 8412724220483030745172) (lf 1876069) (lf 1876069)) (node (lf 3375437) (lf 7305649318299359805448) (lf 3375437) (lf 3375437))) (node (node (lf 2885984291) (lf 8265006121918684200988) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 1035945568885194804) (lf 1663051) (lf 1663051)) (node (lf 110621361574202983892762670) (lf 1130484879725854732) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3539321) (lf 882806691967041556) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 126450682724363) (lf 8191327237512327004198) (lf 11074117765)) (node (lf 792728653582860428) (lf 125351037042728) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106488855) (lf 1144019866924613690) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941725) (lf 1130514568150859812) (lf 1941725) (lf 1941725))) (node (node (lf 1204243) (lf 1026932871938015243) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 864785691287486508) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803997) (lf 8486511185782886891584) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 1103492972534120516) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897410068490) (lf 8264916049926136627228) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 123151745237044) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238163494748198) (lf 9150593984532266614870) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473755) (lf 7305766411889671651336) (lf 3473755) (lf 3473755))) (node (node (lf 55528894275619) (lf 8265096193911231774748) (lf 55528894275619) (lf 55528894275619)) (node (lf 42336231399437) (lf 125351439925300) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194289) (lf 1103500665357533196) (lf 16175194289) (lf 16175194289)) (node (lf 85771235573788) (lf 7969732112650693017622) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 9740061023700435124228) (lf 954863185889493046) (lf 7969903263730184568880) (lf 9740061023700435124228)) (node (lf 11879702699) (lf 1035947767908483112) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 1117009263874179130) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 1103500667102363686) (lf 3187075) (lf 3187075))) (node (node (lf 10182981046450943836164) (lf 1035945568885194763) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959775259) (lf 1144008871808401452) (lf 3959775259) (lf 3959775259)) (node (lf 123710025162911) (lf 116555346772040) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244337) (lf 1130534361910591562) (lf 3244337) (lf 3244337))) (node (node (lf 121506572181645) (lf 85769020932124) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111747289283) (lf 1080969471201902644) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355549855972) (lf 9150621011627589025888) (lf 136355549855972) (lf 136355549855972)) (node (lf 3539301) (lf 828743704692031500) (lf 3539301) (lf 3539301))) (node (node (lf 56628540203047) (lf 864785690750451752) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886822541) (lf 963870381587251254) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 1103490770289606676) (lf 2023651) (lf 2023651)) (node (lf 116557292929064) (lf 8191246163922941165590) (lf 116557292929064) (lf 116557292929064))))) (node (node (node (node (lf 1597573) (lf 954857688062918700) (lf 7010555471708161441828) (lf 1597573)) (node (lf 58827831877675) (lf 125351036878888) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 1116992771199664182) (lf 14698586323) (lf 14698586323)) (node (lf 8523800631) (lf 1130525562327777302) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000834017446539126980612) (lf 119856096297018) (lf 8781623064364780814404) (lf 81000834017446539126980612)) (node (lf 106114751783085) (lf 963864884029063212) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711885013) (lf 126450951569466) (lf 16711885013) (lf 16711885013)) (node (lf 3195149) (lf 1103490772168654896) (lf 3195149) (lf 3195149))) (node (node (lf 118209782145171) (lf 1117019160754192486) (lf 118209782145171) (lf 118209782145171)) (node (lf 96114251527134608856825886) (lf 9371972904725949218860) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101305049) (lf 8043744298613848326220) (lf 15101305049) (lf 15101305049)) (node (lf 3211591) (lf 6124994647185017716744) (lf 3211591) (lf 3211591))) (node (node (lf 12953313437) (lf 981870486714007580) (lf 12953313437) (lf 12953313437)) (node (lf 127008023044291) (lf 1117004865827602484) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826572574827) (lf 1103489669972656136) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359091) (lf 7969885229540465754124) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630585349) (lf 9060286516) (lf 909828290939273254) (lf 4630585349)) (node (lf 26941055131661) (lf 136347495383080) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 9372026953419035902006) (lf 117112149942421) (lf 117112149942421)) (node (lf 25233924214) (lf 1130534358689366042) (lf 25233924214) (lf 25233924214))) (node (node (lf 647199) (lf 1008911878707740736) (lf 647199) (lf 647199)) (node (lf 3557072917) (lf 94562832302124) (lf 3557072917) (lf 3557072917)) (node (lf 9224371956933029675162) (lf 8265096213702441074752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227927) (lf 134705074077790) (lf 3227927) (lf 3227927))) (node (node (lf 1777801) (lf 85769020833820) (lf 1777801) (lf 1777801)) (node (lf 4362592305) (lf 1026920777309929524) (lf 4362592305) (lf 4362592305)) (node (lf 195719848296484) (lf 9371954912317672259668) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375445) (lf 7453232278088559411208) (lf 3375445) (lf 3375445))) (node (node (lf 12013838499) (lf 9150449837458353291292) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 1144031961552699444) (lf 58829979607107) (lf 58829979607107)) (node (lf 139654084813030) (lf 1130494775330652172) (lf 139654084813030) (lf 139654084813030)) (node (lf 3359103) (lf 7453367392674450538516) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221798021) (lf 131950724382772) (lf 972878685991010346) (lf 13221798021)) (node (lf 1062946280693858444) (lf 1026932871938015272) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110881991) (lf 123151745351738) (lf 122610110881991) (lf 122610110881991)) (node (lf 1720444884563640414) (lf 1130534359360454692) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10134659219) (lf 963886877818667092) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 8043645201829859950636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034775) (lf 9371972915721065496640) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457321) (lf 1130525565414785092) (lf 3457321) (lf 3457321))) (node (node (lf 981871590655615114) (lf 9371720694350722990108) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161600707) (lf 131948912001076) (lf 14161600707) (lf 14161600707)) (node (lf 16040911015) (lf 8412724223781565628506) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 8191237149027105013768) (lf 3318163) (lf 3318163))) (node (node (lf 55528894341157) (lf 9150539909450900865052) (lf 55528894341157) (lf 55528894341157)) (node (lf 182524098150412) (lf 126450951569460) (lf 182524098150412) (lf 182524098150412)) (node (lf 1974449) (lf 1130485979774369812) (lf 1974449) (lf 1974449)) (node (lf 94560953106439) (lf 7969741119849947774998) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 9740205152083120300038) (lf 1035927979182309430) (lf 999903583229689918) (lf 9740205152083120300038)) (node (lf 11745452199) (lf 1144034160575987752) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348809) (lf 117654858416186) (lf 53332287348809) (lf 53332287348809)) (node (lf 3252619) (lf 1130500274902138922) (lf 3252619) (lf 3252619))) (node (node (lf 14295408787) (lf 1117010364661170262) (lf 14295408787) (lf 14295408787)) (node (lf 483381) (lf 8412670155297269645356) (lf 483381) (lf 483381)) (node (lf 140202699579551) (lf 117654858416200) (lf 140202699579551) (lf 140202699579551)) (node (lf 3359031) (lf 1130534362850115672) (lf 3359031) (lf 3359031))) (node (node (lf 4228112411) (lf 819740897981153308) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 116553870278708) (lf 117111747289221) (lf 117111747289221)) (node (lf 16644964580) (lf 1103463281693196296) (lf 16644964580) (lf 16644964580)) (node (lf 3457383) (lf 7453151215494289850380) (lf 3457383) (lf 3457383))) (node (node (lf 88859811120685952352403462) (lf 981879282806915112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 1035927976698921014) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 1130493676490096662) (lf 2056403) (lf 2056403)) (node (lf 125353386082344) (lf 7969741122048971030554) (lf 125353386082344) (lf 125353386082344)))))))
set_option maxRecDepth 524288 in
private def p34917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x457e05d915da2a245628adc7bb0d914566327825b04be02441409154a2af097c8aac1bd046d454e3dc871ca2a30634325827b068e0ce205dc0bb1d89453e326914d811e057a3e3c6010bea01b403782e50f8d02ee05d914b8c9606341a28338a28f064c58940bb8c960ed43ef8e91017609ec757823b1cbe08fc6ee82851cfa06e413080cd05860b5c710805703ce00bc5898e3f02fa03748a3914b026e36ca8a5c067042604340fc91498d821e3c36b51479c7e03740be80671bf604f46d9803b042603548a2c10d00ee1aec89cc7b90d210cde3dd86b28177451476283431d5e063405d83370c9607a472f820f1cfa44e416a833aa28b06343258339227302ec19b828504f639f4757820f03d2397a595c3d5078127fe3e0879e8fbf0244595466587ce0f3a111c0d701ba44e20f8c6870db102ee326864b0bfe17d450589ff03e202ec0cd81931e0238fc27284a713fa3bdc110d0f908e902ee0f88a0513ea1f8c5958e910442088c19b8aa50a521f7c3f0864d13fe192c50580bb0c0217d418890b3066a0ce4161828504f639f41728eaf03f21b5433f86a90cca030c06a9143827a36ca332c82d077a19942c191358f861e163de8784a1670d147624b2d8db2030c34386ac9637193458d4b2b850208ca591d0c91e0102ee05d8e3f02fa38840f8cb211d8907a60f4801d03e12c8632582d7076b0d1419a40bb82f602e40598337154a1934047815f02c605ac0b2816d003600bc06b8dfb1bba010404d869f0d4219ec33f86f50d6a02ec0f58e5f03ba03d205dc17b017a02cc32580bb06720cf41a382971d5d05260dc81f8817705ec05e80bb0c9a192c063828504f60a045908e7d1d5e3a4478081b90a1214142288149066a0b0c0fc86d70d061b041da8e3f02c6035c07381111c410ed60be91351c4105260bd80bd017202cc326833d16460a5c71f86f30cee1b8c0d68225029e05244aa4337876a1f1c19b4b238c9a06b40af4b218c9a06140c08e211c7e2c6e073816296130a5c57bc0c30de620c63dc86a4905b193420083fd10573bb487c8ef68f8f192c06480cb06750cde19b864b06221f1c142827b1cfa3abc4158a092166282a415c2130d1e36ca3e3c3b50c96063419d479b9cbe1e660dd8204866f0cdc1dac3b51062191c762468b8f8e1734344c68b0f350ed61da864b165a2c9418887991b662824415856d164214ac30d882d0efa1a243e28660905b45142aa482b94122ca44158eaf04f60aa2415c29515d60bac762479990561a3e3478080876b20c423b864b06222c1c1da86150c2e2c8c584856d0c962cac57b84991636172c3cc86890f5e42ba347c64f0bfa17b402880530a990ed6188883108ee2c1c3258af7164e20b431e87ab0f661a3c34587790e56450c595856d14162c8c2958555228a36cc32785fd0bda0ed41b2808100a215328a2c2130bbe3aba8a1c83108ee450631e913f8f5e1a243cc85ca960f184c8908660906320c489f8b07164944fe2fa85ed05de192289dc01f0066079a583c8311dfe192c57a8b2d160e2ca42b68b210c3614ac89d87c50d121df42a983af075636cc771913d80a6432a89dc64b165a0c443304b078c9a20c4588864b165a0c442ff85f50b961e5434787830f7e199433084dd09ca1784583858308de129c0cb811f227338fc589c64d1607023c0b148318622192c8598af70c9619345898ad510623bfc32885ff0bda120c2448b091606112488a80ff02c2257c0a68e3ea167184c859513785aa3b1289ac2d71d8944ce309863e866f192c19a82f11d890cd619b80cd066944c614485c6a25f16e4336512d8c720bac08e82b705c544ae24591088d1b1a3438151298c1e124c32441c7838a071c3045121a2421efa893c11d05c9449630a863ca247184c33146fb8f7a1bea890c68f0f56190222dc6210726116a552cacb05fe2a9288fc6130c8144760df8034a237187c33151198f821bfa88bc50d0e821ef43b251158c1e107424a84d702061122889c4170871444626586588f471e8c2f447438f621d0a887c64b0c4e19b23a8c7c10ea144363a887c10f551d263e08748845f0a04117510b8cbe172c3df87c10f29442631e91078a1a44163d787b10ecd440e30f83170599440623d90ff882a10da87ec01b00620e1a87dc35d079543e6049835d07a543de14c90f58da21ee437950f38332119c28150f18c961962877c071074618d41d045618e4615663c786c0838301c41d185590ac218220dfc1bf03821822876c071074143ae04983d2a1d3063c28150e789c21442872c0c90361438e2cb8658a1c3182c3138648a1bf147420850dd819a06c286dc64b195543661a482aaa1af189c31785748b8b09f42e243cb81260f2a239c5f508de31fa236c4730bf211b286ac5210cb1434e28a8658a1a3369c2538daea19f11bc23686352199431604983572189433603883550745432e0358080a193063c863c51d0a0943161f083caa187136432c50c1850608ca85fc3bb0b0d42f631f853b21771eb43b7c7bd0edd42e62ff85f10b2e42de2688658a16b0eec25850b38c7e19843d590b18f821efa857c48b0c8526f64de830318a542b62108423006942ae26f90a9883612aa852c47f214932c66588481090632ca658ccb10916332260dd0a91836122c61550a98902120c60e50a783ea085a852c3930765) (ReplayFast.packedGroup 6 0x2e490747e39c4e160471c40b9851a1f8c41480b91cd2083c1098e4d00a236623f1c0b90c0217d43258289031a0cec90682e50fc639a410981291b3143468688d868fc7063414480b90f8e1f8c06744e9829e13a471e517780ca3a3c7439197030a45da8fbc40107fa47da909c64b032e0b5c19d5211842a390a907c9f505fe27ca05cc28d0172020c144914aa41b0a24904c64b240f157c2e3520585fe25228f3c64b05e20bbc19a40b9817245c61448b218c9619ee2e985c2817304f405c45af959e0bfc55440b98b5e02e40bd826500ce1f7c326867b161e2814567821323de053c6c88d8703722c4c113802f003600c406b80e10dce07ac8758d810f52152c6d3867d1b420d4402480148cf716bc05c80b301761f7c590914b018e45c48bd8d91042619ea8b8c26503e6019c32685fd0bea192c2c091e7042645c4505854f0ad6167c87c90f6a3cf05ec3268d851b4e05f41e98d8700622c4a2d7c0bb04ca019c3ef8b21240a481c9048213027a04cc6c28d911b0202240dc80d9021a1b043c786e90b5e089c8f491e6a417043406e80d91bc116be03386ab0dae030c2d781fea413481405d826503e6019c32685fd0bea45c450287e10ad6167c2d590f915ee04f48f352078c960b0c1da46e38f721b8a902c64b15aa478617f8aae9b7b47846de8dc0a273066c067467f8c9a3a2487c8e868cef019c13480c30d5219fc36a86a50cee1bcc32581b92352052489c854f058645cc19a8a8f067a168c14e520381220a041198237047206cc89c5201837215440ff51ff80ce05240fe85511d0d47f63d486d4a3eb03540698d7ca3cf03548f385811b4d47be10782131b154786122823f1c891a563d48694a34b19346d390f91b493746033821323c1020e5908829010647bc326864b1c0237440c291f48107020c04380891c4a39840c991a49ba320a47008dd100ca02ec8fc82690c96030c354867f0d7e0d1419a82c3021947ee2c08e74a3f319341ff840323ef39d487c8e72a3eb432473d51f3835614128f8c0650186463408a51ef81aa47b609e8d8e9ba3035c06e8dd0a3d71934325845108b2142473d51e981aa034c3328d7c9ba3451c7124ce38c9a024c87c83cf07ce3742670c64b19c2338c2d18ceaa3cf1f7c06a91e5827a364233dc7df03262c4c0708de9229e059403382690c960d148b483351b820b0c020809b0d3a1a7c33b867b0da21bd40fe82990b3a168c59351e388aa353a6dec23b1b79478601d8076a3bf192c30085f5031a452c172833aa3bb39d42a88ee4a3b71eec34f4af795ee0a628ecc6651b7d475e1618148a3ab19347128e390aa243e471a51d3a1621db28e8c53b13ff17a44ff876ca39f015c05451cd811647340338197233e3a3c3258181239e030c58486a9067a19fc19a86d5058607f28e7c197233e3a3c25381810116019c8e480c3239b03548e5c1291b21472611c808b00ce192c35386a90cf619fc364872f0daa07f40fd82c3001e004c19d81530782031c0b283d5013202bc6e051c78112019c0dc91a9044e1b4c8e2c7bb0dc9462e8c586d4a387019c8d451c18b3e35aa87bce751b4e46a406a90f6a37f1a943dc869ca37b034c1228298a377192c652859f193d46161ff84031dc91a1e36886d90cee1a1c3488725230946e633f91b78d52030a8dac0c30d4a1aa433b867f0d221c848c2d18500f546ce3d48720a3631b643af8724a35f019c0348e72a35b06cc11b51ab96423b028d4c1b903f51996046864d0cc9469e1a984590739467e326864b233d46965898281234700bc11b51a1850208da8cfc4670a11467632683ff0806466e75290f91d4146662c08353094e0f1a58dc08f16354606044823f01a6001a676d0f91dd520a68c091590fbe33b44148e80a32f035c06e91471c4d464671a90f91c7120a68c880bb230233b48ac8285031a20a46e4519580ee0004086405180a2432a8c4d189018520a6037823f019e024c41485811d71464e34f87bb0de946466768e94a31f024c0674ced850a452a111c2230185339e3d486be99c7192c6768ce70b4a338a8c6c6bf23171ea4354422384461aaa8c4c6ad05361be634386f8a30f05f40c08e1ea30b00141cb400784d2193414b8b090de6001c03280690cee380c70a86e321f2089c2c08e18a307021c0448e26a3030a14046806f22ff0634067517d8b4a2a9a8bdce2702fa380a8bcc7b90d7520c603b80c310621a428bbc459022945d6142806f05aa08128b9c64b043e29042d28a38a2e3192c5028a0b0b4a280a8b7c54f073945b6325834322cf0b5419a5165809a02028b1c2c3067a458a8afc7c7019d02ee05d91511d5d1a0e02690ca84471a0c360810c8177088c05d864f051a0964140914b1d8944e613280670c96030c58486a9067a19fc19a86d5058607e2111c18d044544de89c86d0a16719343258b09105a2c8a111d15f0176093c75791651b6642cc1118213226e39f2111d15f22d238fc85982c322ca36cc03180bb049e3abc1268e9104c6459c33b86bb0da2052473e82dd1c42088c8b5c17d0219459e859915f0176093c75791651b660354031824d1d22098c11c864b0c0217d434886f300ee459c14b803b067a37ec19c8133050a0b928b4c16d229d42ce32590b30669459e031812300ee00ec6fd5165827a3b128b1c29721ea07e28b0c7b90da1)) (q (ReplayFast.packedGroup 6 0x2ee47695285819a192c1fd83ff1dd63c04941c5670b8d4a062c08ef2a41b08545844de7807200ec6df920d1bcd47de32691f6a4ff09d4748516fa48a1e64722420d819a0324062864d1d9643e41e98ec900660d3422c916f041949f622c8c848f33033406487988f370b0c06680c90f3549ee1d68396a4f3153c103527782f6033432e85b50642172493ac33d055548260669208a28b018c8ca875f0db207e400780032289465603186990d864652939c4051059462e8c581fca4e319343258c33062a2fe2937c0c306421aac3c78708a4db177c154526b819a48da934d2511b71499e32683fd0802386487c8e14a4cb3a641648e06849f03446dd8349049e177c15652638c9609ec90b526181ba05f404482f9059205448a38ce70d95497e61e8c50a4bb1ab411286eb8ebe1baa724ce491cfe45560489154a4b7192c0dc925b063a0c8417c865d17ae38fa92dc64b0e0e1c2c3d4875f0daa1ab40ff80c30a9e1014416827d0b8d496692c8e3ea48706f4921525985f23a4292bc1bd04b5495613b8e608e4f1c3439352538baa0aaa928c08d049608ca927c2ff132d46fe8df80c2a49b015c12681bd03cd492e35380c2a49339fc17c8e98a2cf192c8b352458122483a921c091049208d28bac1bb22e948fe03180d1013601e48aec6950d41451e06e810c964f0be41124a2399220bfc5e5475389be35d2387c64b032609ec19c4217882e10da0afca230dfe490c924911b02be2c9c8a382168dc30d0436ec30505fa2d721a0c75318a1085e58d808f0c0217d43278189162645a4011915d05c60ba40f9920f04b60a341a482790556081c2b882170dc21b7438887b10f6e1c3c8998ce919520c541a04b2782be446c0478189162645a4017923e82bf446c58d9243249648540478a230dfe193430085f50312057c8b48e4d035249341748e4f164e36f49228e48a49b454416a8e490426390a925d11b0dfe492c0f39147963618042fa802f0376451c174524b811e193400d818902c549263258be90c96491e17f8caaa48b09e4153523ba4762d72921ca23248607641808b5ca487446c04781cf031245a4589802f247e16ba920c2ff159d48fe327825f04ba48f613b8236a4770bf45ba523985fe0c1462847058f7a1c1288dd11b1bc204cc71646a38ebe1a8a91ace232443093c153520b8ac60e9a88dc6ff0586288c0788e2d05d604ac09e81411bfa361c71d80650076446c71792210306482c35d87b90d2248d47148279246f177c155523581aa01e41d783b11c6a38cc919c5632199446e16a91512235269e17f89a6a463184c270912aa45f023412791cea4474544714520f838609fc11b511b9c4a084c7144e958dd600543af868497bf387c32e8e20971309e410246df8f3a1b7a3a0c5f50bfe04ac0a0846e8dff1d045c487410dfe192c18d923097af09f45dcc5d70b851f2e38184ac8e831bfc61e92230e82229c3e582f11952229c32885ed0c9a17fc0d181a9035e05040af8c9508922f5c71d47cb8c9a1f2c71647418dfe229c61e92230c9a1d0465482f1241e38b23a0cc0121b6187c3a08bdf177231ca5efc48918c11d06078864d191619043d687bd0e822ee48898c729773040c5ae830d134d2e6e13c87988f7f085471146ff8dfe2e6c9158e2f0c9a229c758810b1d2a2ee40af86510bda17fc3df8ecf089231cc5ef81ab19292f7e2428c608f7f1934758810b1916436c32587bf192a1384768850109362f7c17947bf89421efc1794bb98216193464590db0bfe06545dc8ed09d2b193464590db0bfe038458981951da2139409d847297bf042c3df8eb09737288c325833517be064c19d828504f6446c5cd8e691d2a083c726511b8c961bfc19a8bdf16361efe3268c8b21b617fc17887bf19512f7e1a28e2c97af121c6394bcf8c960d0c19a47bfa2661eac3e087bf224613745dcc4e509c231fc239849919291bfe37f8b8985fe2d0a37fc2fd0ea61bfc5c48eb1173738b40c69151228e45a4017801b22b2079a5c4c3451c5e023c32687cb831206a40af40838106399237fc2fd0dfe1d4e17f8b748e071ef43a946ff85fe48cc91a8be70dfe19345e2861f0e061c443e58663060613844bb81ad179d1bfe15a86ff0f821db43268bc50c3e288c32782cf059a042c0fa8bdf0ade2f5c5c48bb922361f0c3de87050ea60bec1808303043612b4554897704ba1794053853906d22e6a5dcc64d178a17d42ff8bb88dff19345e2861f0bea17fc37f87bf059e198c0858bb989ba13942708bb9245e2f3a91ac61f056a193c17f863f0f5a1ef438282fb06020c0c10d8aa912ee097412c80a7054a1032919c64b24630bfc5f4522f892e11ba3d7c7b10f5d48b635680c2a45738bc58d8e0ca4532c6c71652278f7a1d02511ca3b05fe288a912c3d31d95487e11b8e82987b0cf461e921f21b52c9e3258acf164e0c545735223987a31428d6c067029207e48d68e26a443389471786010bea37f417482c9187a3002675c3431c5930f63258c3d06260c6c6754c3d8c9630f418a8c14a43f0c5c600521d84561b9c37287a90f761b5437a814923520c5c2a7921b853a17242df52198c3a138c3315215811e485290bc1930675485611a8233005e0334589520f831203840b14b1b83222c6a906c08f0c9a03840b78160a32f1f043df91228d671acc3dd86928173) (ReplayFast.packedGroup 6 0x46262ae8ea0a303333c71450b38c9a0ff42008ecb21f23b22722ce4504e609d47354e459cfa09c47694ced8cca3772670cced1de5305e93d8ede965b129c7524a498bbe1042516c2f5192121c62a8927a849f160464542218316063c110818902f6033406280631bfa380470f8087049e499c4388e03046e00cc0de8dff042228b47108273149228ac06a80d124d2381a524c0c90a9e15441d18e14945b08840c48dfd031e387c06280cd10e2380c11b8e01037a37fc1089267049e021c0bd80630c96171c2e1854f149228ac1328a2c94572cb40fd48718442063c70f92671c02093c0c48dfd010e05ec06680630c9609ac4388e210b8e170c2a78a2b03f61b643af86ad0186292606a8a2d8bae381a515c213199e381a438c2211c02063c70f9267031237f432688711c32129c444c58105ee322a438c24f031237f404380c500c6193487c83d31c2a0d341ab85511c2200fc1d683970e3e1eec33c801501b6377c0998e0a8e83192c5dc424f819a03140d981b9046e380a110c6010bea042c1108741145a0c4416482e9049e21c44448ce101a2063c1648a2b01ba0b2413880cd018a018c3258a4905f230c40fe81f90a9e06cc0da85c7046e39247228e911b821974917819f182d30c60bd864d0db21b543af87a90d861c1c08a832109c6139460681a7186133860bd82c904e2093c8a24a2b9d823ab41a48c0d246a2fc2444c2210e8228b4164810b0c0217d418882e9049e21c4138806301aa2224670818f1e02021c13890b31d1e0be451550b382f60334062864d046e08cc019823907a62c241ff8ef299c3018c13882c9049e03544448871010e06240bd80cd018a2924670865d080a49ba670d0b324b208e41194889819a192c2e385c30a9e172444481fc90e309c40c4817b019a03143258c21235a1b4436a87b90f521bcc38383210cba38fc2e185c9199e38a406a829c849f0b24138818902f6018c109821119c230847168e291c460d24921824f10e2496c7134ce18422084c164818f19c2483476083491d593386066864b14920be47248ce10692303460b814d09c226040d08c0e99c33a049218e4c949319348c48bf8945b088494b8a2d04263ac474c834924d528b60c492971c5e088490f810b019a063c516874100c649c4758918114923b4c667926501aa4a1a667c64b019a2ee2524c1891c5e021c90f810b02f60334031864d04e610146709265149207ec36c875f0d5a1c94061929d01a23b2c6e584a724a2333c8e7c5811d05292632685511d9243e476584a714913386139806301aa030c35286a90f721ea437986d5053a07ec2e4859d0a9e33828c0c1891c5e021c90f817b019a0314031819f0692499406a8265250e3b4c2028b09047208cc74191810476372c8e78e4ea50f0994066864b0b8e170c2a785c903f6222687a829c8e83042c0c480cd1112063c3a091df1c5d1d06444833d0442042c06687410426477c935d26b1d311d06066810b111228b4110864b252e49c43a0826504e64a1c93247419d62487c06e80630e8207ec36c875f0e4a4a7476584a725354a76062864d21f20f4c764834d08b210041ce4741819a0324325854f0b8e3b4c2a88ec90e820e9a94dc08702f61b3494cc30902a51e863de87a10bd149c690f817b00c64a6493881f8a5330334325826504e64a1c74c5297821603348ef52718db21d7c3619146945b477c7684889867a088408586010bea0c4416482e91112063c9068a2ca46b021c13880cd018a018c17c814d1d1e08dc1199251036608e46ed81f901a200e404d86a38d461b62516c64b145a0c54515520d819a084c91b8eac9843063c71e4889987a0b249388271067a042c0c480cd0bea192c2ff84dd241a222432e831509ca38fc5fb85c70aba11d2444c1890c96222422a84df1c76148c61b48898c96222426e810b031205ec03186510c9a17d432785ff185e11bc23a90f91c720ff41dd8c21252e030c8f886a9001e1ea436a81f903fe48d42a790cd07f14a5e32690f90312033406a80d11c5236ec92885230fc610442eb8e3ea41b49c43259189062a05340ce8992a313192c60384e1034a2fea110c10b03120334062864d0c0217d432585ff1c4a477c0c782e91cd639ec1108cd3094e39d487c83d31ce611d40198459046e398417c8bf7062e3212669c64d0c9649c41898317192108860c78e7b23ee033408591df1cd618042fa82e903123894043817b018a018c326864b241a39f42e185c90442398411b8233006608e41e98e75094e30341528e6501aa099c8c44c0d8c9a192c6068cd306363122110c18f1cf6033408591df1cd60624712864d0bea192c2ff82f9252e315c62484a709ca39d41108c46a52f033408591df1cd609b4325920d1cfa170c2e4818f1cf647dc0cf92971cca0d24734529783123894043817b018a018c06a9189252b08e411f823b1c8736fc8e78e42a41b063c73d80cd0216477c73581891c4a192c32e920d1cc20be40d18c56a41b063c73d80cd0216477c735865d04ea47dc0c48e25010e05ec06280630c9a192c11b8233006606f411c83d31c8639d42538cd31cd20d2473280d524194a4e0318211007a01da948c6950ded487e06680c5036606e490f528f8a9e171a946ce912486397a91ac189019a084c10892351c514a2e3328e88a51309b41318e98a50f))) (q (q (ReplayFast.packedGroup 6 0x34411092450c9a17d432585ff072211d491a87bf250a4a2c17c8c8b18f6324494e85810cba48843cc8e1ea53b3c0422c8e20a51717fc2fa839108ea19347688e0d1da6372c22c866524b2353a942c5ff0bea0e4423a864d0c963a0c7018e8f1d22116432e8d528f7f48d42ff818f0bea062c1c88475031a001c06880d50442491460b8e9523320be43cc9221094e1efc756479999da1e6492dc6651bb51e663258798a4433bdc779865d25391efe1109245000e03440c78c17031a466417c818b1d2a037491a80b50312460c0668353094e3c046ed85810f7e3974917819f244146667688dcb094e496a74ad2a90cca36e260bce8f1b82129c9454b2d8bae3714756866516591efe031803d036e3a54115400784420624066864d182e001c71a90f918424a6a003cc17000e06241109245230605ec06680630f7e062c0c6818f25464a1406186a70f761b24372872f256e308495c81532562466295cc64d256e43e495d92b525724ab295ace21256a3b4a95dce03257303741818156a56f38547438ec9256b0374959c2f902ad4ac60a9815501ba0be470652af800a01e2956ce0d1c324aae416927ea503197494046af8d5e030a3dfcc17000e06241109245230605ec06680c9018a018c326818b031a063c94f92a324f64a1417c80c30d4e1aac3dd878f0d921b9438492350f7e43e495392a9255603740a852ab85f208a4779865d06120c7a114c2f90b020c3c11452a99c3e129c70c52a79e02129c41547bfa48a49ec17c864d1dda3bac253865d1dca0c8c1e982c30f7d4a969228e8718424a82951d2a304da09bc7648c211da54a8e9228e831d0e308470843a188a20e82950c67f07fe3a42934ce1124d14a16066864d0e8249cc775928524e120ae326882aa53f19347648ed121f2129c765527b8cfe129c7474c1783120884922918302f6018c91a927b182e38fc713929f04de030a92cc5811d95466606e8e02982f466460b923507220884922864d0bea17fc0c6818f22da3a0c76992591c1a11d422c8ecb0b02129c6a752699d0609bc7695199982e49ec91a8189044249148c1817b00c6042c0cb92691d063b4c13780c30d4e1eec397925923323b2a92cc189044249148c1927b02f6018c60b92351da63a0c13780c3019a0324062864d07a649e41ab8ec697bf460c326864b24b232440ab80dd17bd496692c82f91c063a3c32e845909dd4a7e93d92350442062406680c9018a193494d83d324f20d5c719527d87aa0f3a93ac063021d305e0c48221248a460c93d817b00c648d470880c30d561e3c3ae8c17253649d4748927d1d1149d691a8c17253606241109245230649ec0bd80631c22030c35387bb0dca0be493a822504724a7a93ad235182e4a6c17c8189044249148c1927b02f6018c70880c30d561e3c3848007019a03240d992451c22081416185df24ea0c7294fc007019a49b294ec5ff09ba17d41c884750c9a192c6488c85094e116470c529b844249140c4929982be4a5e3f18e3ea4ff16041e3527d82f6062c0c78e031d1e116432e84a709dd3846136927e982f49ec91a8189044249148c1817b019a032406280630c9a0edc1e783d307c2305c7488e8504ea49e40614c17806649ec91a8189044249148c1817b019a0324031826d0186305c93c8ee31c66197417c818b09ba0e442fa864b0bfe11d493e8e10a4f31aa43d48721069a00cc03183ad24f20e5a60bc189044249148c1927b02f6018c13680c30d521ea439080cd0192063c93c8c16a50f38cc01f83ad00f14a0e1618204a4f748d42018401031e3c02937c4512413037408751b587a63a228b6c18f031a3b423cdd16d1d81001e11080070f363a6490488288f370884003879b233a4824757479b844249140038e7f04da062471482f9230605ec06680630c9a030c35387bb0d921b943cd8ea121f23a946108eaf22df16041158229001e0c3c0a84c218c964a0a416c26d05f200440098157077e08aa3cdc189000e38a411092451cfe0be4904879b1d5d1efe01982048f370e442fa864b0bfe062c0c78e0708ea3ab43ccc4590cba3212003c2212412001a106c0632369001e0c48221248a460c0bd806310524834003818f1c5e3b4c7418ed103161e6470680c301ba1a9c10687bb094e1b2417b8156800f49bc1109245105248343cd80070f330ffc93d4007831e08844149245241a49bc3cd8189230605ec03180c30d4a1aac3dc878f0de61c24003865d18423a3c17c831d05861e649438e5c800f06241109245230620a4906817b00c6030c355878f0e1249bc19082c3063e1a943dc869103161e6c003916f007a085403b400783120884922918302f60be40af821f0f321efc003479b83120884922918302f6018c7489259031e3c0441680c30d4a1aac3dc878f0de61c2418e879b250f085411d8296a4df018c0c4822110524914906833f24dd305e06280630c9a3bcc87c83d31dd60d341ab8c16a4f719342028403031e3382938d0f91de549be922918302f6063c7178ed1031642cc70680c301ba1a9c3dd86c9041a129c94c420d82f642cc06186a90f521c843268ecb041a43e41618ec908b247c2935c581244946168c28eed07f63bda934ced103323832933c6a50185496e3328ecaa46b4824110520da512099c74151ada306389c0dc8a2aa32319341fe84012321) (ReplayFast.packedGroup 6 0x18c7488e611d0609cc6ea92b72372305a6eac0211d22398413983d11d0622c4049864d04f60f4c1ab9258982f1afc003864b06760b0c8bb8e0324263a021e8c8b1012600849398181010e018c326864f07a209841e783d307aa00cc00f834d06ae3754922827924f63a1473f803f075a035460b80c3012a1a9412d87b90d3a1c4c04f83711b7a14dc0f54dd591620f441308dd504ee4ae495dc6651b894ae601085f50c9a22c487c85fd0ad6024c1e98357079e49cc0c0808700c6192c2ff80c30d4a1ee434892790cba0bd46558ca50b3a32b42038c9909be321423a812d08d549e60318e7d1dda3abc7718213007e0eb403d4dd58042375474843d19162024c01092730302021c031864d256e0f44037924524f6384406190c51d0a49e41e952b78126001c0688c87182d0f4601083111c8a1934458809324e60604043806301861a943dc869d07a2375490ec23700660f4a86dc039013d375632e80210bea193445890f90bfa15ac325927b1cc2154417a8ca487a3024c043864d1d2208cc11b8239006606f41e88e5f07aa0f9c01e809f1bb922c6253802124e606040438ef71162375474490db1d960a1413d8e57256d436e2538dd51d1222c413080211dee49cc0c0808700c60be432e90db04f23a9406a80c30d561e3c38491e3867e0c7a86dc021094e3bdc32e8dd51d120be473a90db062218042fa864b180e451e174812b05c137564588261018e00842538ef724e6060404380630502483c13b8ecb1cea3a9432e80d501861aac3c787091baa0c8c86dc2c921b5375645884a705020bd476548b18042129c77b92730302021c00380630c963754744826f11623b2c19d82c31cae030c35386a90d561eec3d4878f0dca1afc36a8709228e487272bc0d523c522c6744864b05f2197445a88b1019d375601084a71dee49cc0c080871cae03540688ea524a2375295bce751d4a4ad61098676a43b09bc003864b1cea4ad4765833b06720b0c90e52b59cea06e41378181010e0be432e8225060e0c7a72bc0630122483c11b8e75004a00cc0d981bd04e6395c1088a2b0a9e0e8c8ee521d80c605241098eb906863a9286dd2a909cf04ac75c4021810e001c031864d0042139c86d809321f21d6c1e98eeb1d1e0d5c76f803f075a19946ed80d1236a098413e82871d5a39ec11f81b90426089403d86950dcd436e2738021010e018c3258ef31642098413e828705120a0c7568e7b1da23a3c06a81b9042605fc95a83bd243a436a95ac0630c964ac69428a2aa53716fc2e4823d15ed43d6109829d21ea0522945c3431d81451e16e91472551139e043864d0c9606042538b21018e098413e828705120a0c2738e83253e3b2c74c83cf07c20f4c06a834d1cde4a162a787078ba616fa273cb2105060a1c13e8261018e129c0c08021010e193438390f9079e19941f083d3069a49646e285d300c6192c2df854f1cde39cc750821309cd39be0318401237239ba6e2c0d501a23712737c0630e421b541cb83ad1cde3a740dc821303f549662538181010e018c60b8e7f0cfe398474280d10072100410992588e0f0a0c143827d04c2018c7448ea51cea035410985d309cf06e432585bf0a9e07ec51586d509ce1ea465686e70e0e0894149831ea4b30eb40d2c1a5018548d61d6820ca443084c51551b58c9a46d28f1d1511d4946d60498efb87a6009c8c74e958122321e11b80251773024406745d7800201e2010c5d70042032c1448bb91da100860108ed122963b02010c2f917723a3c0128021046d175e0a6814f010e018c2eb8b2104c209f4144828323323a0c8598e9901a200e411f91bf0135308611d80b88baf129c32682f90bae00940108027019608dc8da4bb9800e0be43cc8e8e965b0a2406745d7800e0be42eb927b0f33024414180ce8eb702441418237006619341e945d785f2129c0a6814f010e001c031864d080208847448c1701260f3c0688039019e0f5404e8261237d088632582830cf50696354869500f5001e32580cd0312001c06a80d1034a38a46dd866517724a6a0d2c00701a2035411080cd0c9a06340c7879919c6069423985d70eb63b447798f0105f2093a3adc5d7034a001c068879919c60634326864b0eb6322c6488b2d0cba4962596c64b034a19343ad8c91019a088400380d50f3211cc0c58e21165a31ec22a84e31dfe148c6434b2d82f606241109245230606940c5818d0bae033400380d50f3211cc95a86cb0f521afc71080dd00c61efe228810e8eb7175c0668221000e03543cc8473034a0344671818f031a062c32685f50bfe0be47068ed31d9616043ad846f23c63b3a3adc18d0442001c06a9245165a49222ebc2210f3249140648e8724160334110800701aa1e6423992451d220634741818f1d1e19740c58e0301ba069405b817b00c61144277875b0f521afc08744738c96170c61085d71d41069600380d10f32338c0c7818d031603541109245019a17d432585ff253e49ec74a82f90f7e4a9c0d28ef30cba11cc2378ef108aa3212239c799000e03540688ce3034a2cb475241a58f32063c0668221000e035406887bf254e491493d818d253e0be40c586010bea17fc253858124423bec23981a3034a314464a8c3d09020b8c1778ca8a443001c0c780d51d5a2cb62918a488f7f192c59685c28f33063c0c6818b000e)) (q (ReplayFast.packedGroup 6 0x197451644ef8cba13ba1dcce61077236fa909cdcb07723a0a907c17f0042021c008835302ae0be4191518d81864634087467b8c96098433d5207a48a193432585050a1217d42ff8e830a320cec16e8470a3c709e43a051d984f646d273cc4030722193432580070a12114428280631cf20d341a991b923ba3bc41cd51b98c9a43aa73cc4030c9a192c003850908a214140318395073a0ebc2a88e78994346ec65051ab84d209cc732519980de09e406751879d220ee46ee4efb8d921b9477d4edb875e0eb476d51778c963182383c70722df018c2a78a2b042646220a5c17f010e052a778c3af0a323bc28a2c30f04493bee17c826d02fe021c8b74edf800e018c326864b0a1214142288395073a0ebc2a785c70a323bfa1e8d24506a6001c031864d0c9614242828451072a0ebc1e84ed3800e018c326864b1ce6467c700926f0a113a762a783a29d1b018c93281131c0d07860f08305052d39e628c8e789cdf0d4c03180c30d521ea439080070c9a192c7374c8784ee321a676c275010e05fc03180c30d521ea439080070c9a192c7448e611d1a3a1c8cf8ced1c053a3600380630c9a192c1a98e6f8aa232ae655839c8043008472ec64d0c964322676c50901ba0b2422891f0995b14642824cab88a21422653c6a50f721a447488091241e39f4949928c8cef192c33b8c61850e481a33bc00702fe08a443886771162467c3cd8e611cfe380c5ebc213151f0b248a248b19162088474348b187f60c8a438c26704e2399233bc007045205fc04380630c96030c35487a90e421b5433b88711d0e1b9c141928e90e31934325850908a205fc043919f0f3639840a58e028f37192c141855d0b8d1b9e0318e731d0e3a840488283046e084c0d981fa8cef193432580070a121144282806306460d4c1ce83950a9e0ebc2e3828307a31464746432384423a22114c64b17ad052e06e80b5859247c2010c64d00420c8c05a90f91dd6052c114820d1da20cfc8d59186867f3c041e8826f0806021c03181b9067e15443738a2a841b08a4043817f041908a6068925a841b3c04137864d21f23bac201809300c6030c35287b90d3a08347568665182e376a106c64d21f219dc7808eeb080609bc03180c30d4a1ee434886a90f521c846568f011dd6100c0318e7b0aa24abc1cb414b80420c8c780864d016a43e477584030126021c747920f1cf609cc2a8820d04523b440bf814a841b0c8c74780b501aa4adc13b8eac8297024c9078e7b0cee193487c8eeb02960834373c2131d5919de32690f91dd60eb48628ede8297001c13b91b4816b00841918f01010e3bcc0a580d501a23ab46ed91511da20ee4747858105f202d413c85df21b23b0205ac64b1956035475680d11bb60ee474780b51e0239ec0dc822b0dce1ea436a86770b46177c6534677816a018c8d4807518c113a62a88c9e877309dc928414b80420c8c7808ef307fe052c76882291d1e16041dc83d19cf61e6c41443b980420c8c78082291d1e021c0a3864b067e3ab41098a8f0cee13a451d433f800e192c13d928b067108a600380630c96024490782810fbe39ec11b833b067208e413981b3037a0b0c19e8e5d042207e436887b90de60a5c8a88eac829700841918f0107fe021c031817f04ea030c35387bb0d921b940a592451d1e160417c82290456003c0a8414b80420c8c78083ff010e05fc031827501861a9c3dd86e51cf6052c747858105f206e4115414b864639ec0108f0107fe021c0bf806304ea030c355878f0e12052c7568213067e172420683d505ea478c1ff80c30d4e1eec397859f0b460f0c0098a2a867f09d406186a50f721bcc19f829c8297024435387bb0cf21a943dc869d0646021c031827724a208cc11b8ddb047206cc01c90db01360ee40a580148647008400388b107a221c41918ced01a2466414291b499db0f4401088b110e20c8c6ea826f012649cc0c0808700c6193406186a50f721a7467688291d32305c8cc4ced916221c4656c007194b09e48da43238302021c17c8ed304f24aec049864d1da60f4c1ab834d006609e4136821b21f249cc031864b0c9e030c65286a90d561ab432e87a90f1e1d7c39087090f220c8c18f866504b62b5467685b5195a0a4c7504ced858601bc2a78208995b018c2da839705260eb474e4ca5a4e609b403180c30d4a1ee434e8eaf012619346768c17847e49f486d487187a222c40108efb182e21c4068919904f64aea438c02111620f4477d8c171baa024c32683d306ae0d3413090f924e60604043806301861aa43d4872110e209ec8bb8e6f0aa2020a438c0211baa018c94f8e6b10e23b1a60bc0930c9a0f4c1ab834d04c217d487c85fd0ad6086c9398181010e018c325831105f20a2c60b80c301a2338c676865d194a15448ec4c1784c217d42fe856b0302192c60b865d194a32ac2ce85df1959305e355878f0e121aa43d487210bea17f42b5927300c639f47768ee3182e0eb427283948107020c73451779baa3b2473992b51d413bee4588ed38c9a024c0038efa982f192c652832303ea29021e8c02107a2305c9228e8322a220a260bc02107a23754458809324e60604043864d182e3b4c130828104ee0f4c94f8e6b1d320d5c2a880d5042648d47634ed3982e22c432680932439375605d8ed2982f0f4432688b121f200849398181010e) (q (ReplayFast.packedGroup 6 0x3c0b28225047208fc11d8e4300c6030c35487a90daa1a943dc86f30c96084c0a4916f062e486a33dca2d044219ec764879b1d0519ee5168221024e0b74010808700c618042fa826701861a9435487b90f521bcc36a86e70cfe3984109867b0b920a748a38cd28cf7021c03180c30d4e1eec39782dd0042192c2df916f081a004c595422184420b7494481270042021c031864d01861a9c3dd86c90dca19ec73582f9113e055c0aa800f02ca4a54112467b8d521ea436a80630c96084c191d285235108860938021010e018c32682210cf63a0c0bf80c312161a9c1d687bb1d0a1b2439785d3218a483c191888987820f542064741836608e476f412785ba0084003864d024e1d047578c612336329c4448e7e994f0a0474a4c6190523994757864d0bfa17d432783910aa215ac6b38c8914ee0844630821b0b02087c7528b0d0cca096a630ce7f050239223a0d171024d175e348807e824f0b74010808700c63a640bf81271d5e09d406186a70d521aac35687bb0f521e3c3af86c90dca1cbc35f875d0f22175c750919b0e8249149558e7e8e8301c474c8eaf04ea05fc0108e651d1a3ab4276c4ef0cba1144276850b082217242da854f074d175e16e8e9902fe021c03181271d5e09d406186a90f521c8435387bb0e5e0084003864d0c9631849228e7f0bae1d041d7820d195a3aa2630ceaf1cf2329a093c64b18c20b7474c817f0042021c03188711cca030c35387bb0d921b940938ea10f3639fc9249144824f0b7474c817f0042021c1108e7f2492175c0ab83af01b6037409351c185f20b245fc519b8c9a466a041c213010546ae228846302963882002c08700c6030c35387bb0e5e1b240108037000a000400180390782054c76f8ddd07aa059411c80b09dbf021c03180c30d521ea436a802104262c240fc82c319a53a36003864d0c96142423384511d19354e3d0877a8dcf192c141879b0b8e153c3734d4fa382359a653c3910bea17f42b5864d0c963a647328eaf1d5a329632e85511ad5175e043806305ba4a2406186a70f761b2435287b90d22086c01092490bad242e043806301861aa43d486d50d4e1eec36486a50f721bcc34880210c9639847418213246a01ec2a78001000616fc0ab81f90b920c4c14e49079d5a116470347c78c9a192c6b78d6d0b4a35a23a0ce99067e3aba239ce45235602ea093ce071d52049c6f642dd8042001c326864b051a1f1c037827905ba329495284730e823754067890b0b56241a3a0c021000e1d02652c279072246d4114918485bb0b748a88a2d9cba20b216ed15105ba1f1c13c924500de0a340108087000e018c23992a301861aa43d486bf145a49c43a085ac945b37548da927d019d1d0632692088b5b19343258e911d060f4632e890b019d0cfe326864b05f2197464842dd8f8e09e49228021010e001c326864b07220f44188833b05860b7411480bb0e8203742d6833f0a12481c228826f23e116b61c885f50bfe137423a85ac8e830f443e380070c9609e419d82dd248a008404380631c0646d41378e1901863adc92d86a68b5b021c326864b01ba11646a78d530b5a47c21e8c7c704f249140108087000e018c326864b0e8249a406186a70d521eec3d4872f0e42329c5169255041a141465283d11de20d4c75b8ede945b021c03187c7248a09e43a09269018601bc01080070c9a48245164ca79d0637548da8eb71d9528b6010864d0c9628b4653527da39e3b2a938c279248a01bc01080070c9a192c12785091dd6482617c889f019d3bae22880631d0e119c9048e02849f19347758e8f1e0243e417c824f1de5495635487a90e421a9c3dd872f0d921f1c9228021010e001c031864d0c9608342848451194a0e541e880112565083601080871e023a3c1068ef31d6f0d4c93f433f867e3a3a482c459021d0f4635487a90e4249141e88e88905b05fc0c08ed08f8f20b413d80070c960ce41a187c70042193448291b50452033c73a80bb0122241c2c08e60920b20b40108229017609ec003864b06720d0c3e3864d120a3adc87c8eb9019e024448385811d012416416827b000e192c19c83430f8e008432685fd0bea0e4411480bb0ad6154448280cea317462c061490984d60522416c82d0042001c32682291baa2424764807121f23b2c8e780cf04ee222474151cf8c9a02448e7890692133754735864d0bfa17d432583910aa215ac48189051ace32246b580cf0b3e09dc6b48e830542087c586482d8042001c4168e5d0c9a08a49398f0108060ffc9389250905b397401080070c9a192c114882d1cf639f432e8c911212242c06782f924a920b60bf808700c608a472280c30d561e3c3ae80210c9a192c93e839121f220b494f82f919164a04648529f80e2001c946817f00421974276850b149120b60bf808700c6030c35387bb0e5e1b9436480210c9a329c41582f9037220b41e0889f02aa08941ea809902ca08e40578ddca4fb391401080070c9a17f42fa864b0ad6494493e8551120632246b582f9251f1974946cbb91d1d49f635387bb0dca1b240bf8021010e49f2945c65d09de35ac1c98d06a4fb329c17c9145837245140aa526f8e3e496e3dd872ea4b3024c1e745d78bae055a928c64d0c963bac776865d1922242417c8e87177309dc5dc523580c6030c35287b90d2201ec0018a2a945b) (ReplayFast.packedGroup 6 0x49c6ea8021000a03446e586651d96160432683b980ea340a16ece6b1baa19342fe85f50ad63b242a88d668183193401080c102a9088609582e882ab008400280d5024e193432581551cba3a6475782211d5905560038021000a03440938e5d24260554037924504f216b47474155800a03441dc8e5d024e461c00380210c9a192c0aa925100e24a34110c65d14fe0014010864d0c9601d468341558c9a17f42fa864b072215442b58903251e35aa093c00501aa0084003864d0452049c74c80c185f228dc00280210c9a01d462e40058042001c16e80050182055437380bb1052088420191f9194e4a8410984ec8dcf45c40aa467b80c643d233bcea507fa3ab20aac0050042193432581550cee49cc33d82f9191632442d58b228cf7001433b92730e5d19de8bb867702aa001405f80c1000e018c326864b0dce1d748598e6b1da23b24109850908ce114470680dd24ea1aec36087b90f1e1a4436b8077235200fc2a7867a8ebb193432590c90eba1934010815505f219dc73d8213146d1d76002867723ee084c0aa82f90042193451b46e78cee055400284010dce1cbe72e8ed08dcf001420083fb05ba008417c8e5d043619343278ef30cca096c6ed86e5847e2b1a33bc2dd000a1934325867723360ff48648eac8d93334c6064677800a0b742008e5d1d590556002864d0c960554939847308060ffc86484ef8c9a3382239c64d0c962c8a110d19d1d5d055600281551d06088433f83b707fa19dc74742218802397474741558eb61e6c45841279cfe020e1418e94800b0b740108127000a055405d882908e6088404184ed80c601cc32685fd0bea192c51b8a7f14f2169410f85810b3e29dc87b90f90ad5088616e800502aa20a423980bb024e00840438147000e018c32685fd0bea192c6538e61042629fc53c85a50b3e29dc2b583910cfe47348bd80c323922bda106c5c90b8505568b88005824e0b740108087000e018c3268a2d000a491490680c30d4e1eec36486e50e5e0884276820d02aa375476490f91d96473c2c0927f078a004400983d502a6089c0b28239047e02bc6e54155a41a28b4043864d05f2322c44f815702aa003c06d80dd02ca089411c823f0476338c27792ad067e1604127919f1dc908362768221145a021c031812705ba0014922920d01861a9c3dd872f0d4a1ee434e80210c9a08346ea8eb71d96024c3328c171b9508362768221145a021c031812705ba0014922920d01861aa43d487210d4e1eec39786e50d920084003864d0c960be46458c91113e055c0aa8011001e036c0b28225047208fc11d84ef067e1694655820c89df37ec6ee8e5f00b602a2276c221145a021c031812705ba0014922920d01861aac3c7875d0d521ea435f8e831d0213b474384ef0d5b01bc90544ef9d2200842288eeb09de093a276c005248a3a0c1108a2d010e018c09382dd241a030c355878f0eba1a9c3dd86c90042051c326864b219204ac5ef4221a2ee001651681270042021c031864d0442391406186a50d4e1aa43dc87bb0f521a4436486e50e5e1b54373800509da3b247358dd521f2084c76591a924fe153c1a8867ba19a3b1a276c0211c8a28b4043864d05f2322c0ab800f044a08fc67184ed23f639f2276ca2d010e008417c81570002018c1098076800b1b9c516808700c6088472280c30d561e3c3ae86a70f761cbc35287b90d22049c010864d000a3b247358e8300e243e41098ecb09da4334763803f06a201ec1e083b107aa0e9c767840b08a2117c28584eb1da113b604880c30d4e1eec397854f145606cc0098235078208e41ea8af707a3172420640058dce28b404380630442391406186ad0ebe1e44355878f0eba1aa43d486bf0042001473e8e731da601c42768e7a800b1b9c516808700c6088472280c30d4a1ee4379812700421934325821307a2024433d87c70196153c0028a7f0c9a16942d18c8b062a0a72002c1270426021c03180c30d4a1ee4348882b1dda0014866807b1dc60ec41d391ab1dfd0f46373822105ba0084003864d0c960a2c748867f1d0e0edc0388ced07a2093a3e3c09101861a943dc86f3231628ac16181b319a608d411c82968cf7024433d81268dcf28b404380630442391406186a90f521b5435387bb0dca1b2435287b90d22049c1c886e70f8e0be47358dd5042615448d447c78bea17f42b582dd0042021c326864b1916324444f815702aa322400780db02ca16941128dfb24f208e411f805d0e8302a46ee46e78bea08842fe83910ad6391451681270042021c031864d0c961b9c7358e831baa084c04885511ace28ac6b581b30b3e1c1e11a823915ed1b9e01082210bea17f41c8856b145a021c0318e4501861aac3c7875d0d521ea4390864d0c961b9c73e8e79251639ea373c021044217d42fe83910ad628b404380631c8a030c35487a90daa1a943dc86f3024e084c37380910e0e172457b829d0472334c11a82c3036607e2383c5f50bfa0e442b580210c9a192c38385511a9e1f1a383c02105ba0e44043806301861a9c3dd872f0d4a1ee4348864d24f2431477b835311111b9e1c8864d0c963a448ff855119120c6c6b5467b846e1d041194221945a0b74043864b044219ec94486e71cd606e438346e7810e018c06186a70f761b94364812705ba0084326864b05f2324444f815702aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4048800500c64a4c03b8e23006e00fc0de803506aa38ca0a4c4ef018200140af8149248a29dc58d8903111229dc326808f000e058c0708e1107224614031864b0b5a19dc7448df9011200ec06186a50f721a4403c8ef10a0919de326808f000e058c06b8b1b1c2200140af80630c96022c2eb80c30d521ea435f87bf0a1116b653b864d011e001c0b180d716360e448c2800502be018c2d6808b01861aa43d486bf0bae19dc2c0929d021d19de03189051d1d175e4158e208b5b018c7448e191de6022422c918c86e33a9473f85811d5d05261c884ef0182391433b8b1b124203042778e450cee193400385f516360e4432585ff0bae13bc72280c10cee023c58d89030c9a001c0b180d707224614031879b01861aa43d486bf0fc613bc0608e450cee2c6c3cd864d011e001c0b180d70c0217d41748903072246140a48371242a08e42d6479b8bfe17d41c884750bfa15ac0458ef71c323bcc8ee845911ed16b610983910bea17f42b5806314f22c2457b855123760c4c8c543719d4a49947038907011647c20a4c6771636240c1c8918500c605242d683711d4a02240dc91dd244119de1c885f50bfa15ac8c280050c9a192c71f8e391c4a19dc2a8808b000a38a410980d50c9639bc71e865d151513be8bb80050c9a192c2778677a1920082277ce5d018213bc3cd808f000e19340b18023006219dc739855d074519de06084ef0f36023c58d8007120619340b18023181a0a0c06b803110e219dc1098bdf182e0e8c5958a8f1c31305e5478e14965706e404480630a9e45bc8d483fd0db2387c3af82c9232919de0608ea51d4249947038677011647c4595845107513036438864b0b8e15748c48e7312422f5e5eb8e1497bf2a3c7014b2b9cfe19dc0dc916e8f3721c400280070c9a192c7148e391c6a389406a82130f3614242338dfd1643060c547479b800a38d43cd8e270372022c714821301aa018c32580211c7a46448b7929a89df45dc1c884ef16362484060890310e22c8414181491d4a248e73a8bd71c31248600280070c9a17d432585ff0bae0082481c00722d237120a4c35307f6022c438864d011e001c0b180d71636018c06186a50d4e1aa43dc87bb0f521a4433c86bf0daa1c740a487e39c0247ac08741498c9a023c003816301c2035c58d80630372005401d8ded1bbe084c16481488e3b1934047800702c6038473f8de91ba239822ebc50912461412277c0051c7245dc1a983fb0182001471480d5000e19343258e25042613bc28285d70a3238ea2ebc64d0c96001c284845100c60ebc1ca871d0f72175a277c0051c4a084c59082831c4e06e41fd808b04ce0354031864b00424ac2165c55f040d0b16944920d1cfd0306002815f000e193411482c51c5e37540478163006249ac16280c104ee3a0a162c229000e0b14922827907721f8a162c005000e193416282cb012643e420cc3d31c6a00c40b142cb858a08a4722800502be001c031864d0c0217d432582cb011e2c6c0b183b905d2008c01880d704ee106428484510eba240c2c08e751dca38640dc82c909de0442481cb1b1d12380c0c183ce8ebb018c7108e911cfa3bb40c182c9037222c4277c6c10f1e1b5c74e81fe883309dc326808f000e058c06b8b1b000a057c031864b00420dc41e7867f09de39d470c81b90cba0b24603810d043e1b0455d878f05421b5c61f859d03fd0f3e326808f000e058c06b8b1b000a057c031808b07fe16047308e0305920434360878f0d56030c06891691b810dc600280210c9a023c003816301ae2c6c0318e911e0222c404492730d821e3c355875d01850b2e00280071c6a29dc0388bb8858b08a47228005000e018c326864b120614242288921076e024c1e783d307aa00cc018834d06ae2c4c7198e3f1c4a475401f83ad08060e7438e871f0e4a1ee43dd875f0e2619e436c837106de48f4002815f0a52018c8c18e27037246a4900801504220b2c162841923a12486326864b000e240c28484510a0a0e441148e450bea17fc4908b1b1247126423849218722461400280631c7e389471c8a770aa20d4c921839d1c461c940da82110ebe1b640fd49038bea08a42fe83910ad63914002800700c61934325802112060edc04983d300620d341ab8b131c6638fc71e91d5075a100c32e839712461c843d486a9018603443328dba920717d411485fd072215ac722800502be001c300864b0bfe46144908b1b07720ba423a82770b5a022453c858123ba3bcc70c865d120529e6326808f000e058c06b8b1b000a0084710929d1cfa0b248f8875d81a21d72490c5f50bfa0e442b58005000e192c71f8e251c7a29dc32e8551012209dc49080ce877319341dc4a77800a4a62485c08923e11f8e002815f000e38fc8da87e2920711646ad45ad8bea17f41c8856b1d1e1b9c2d648b180c638843e38e7c9113060c7108e191057160470147c7859204323aed1691bb91b9e74885511cc116b63258e911cc2380c32e82c9187513b61388e608773023c0b18023019d05561ca8127a2a61a42060c005000e19347178e83011e468c0b140218306061c70f8b1b1c790016003864d0042001406a80c1024e371404686651cae055405d8ca71cfe16041dc8a7882ab0a248a5915e824f4544060c1550042001406881270c9a03046e58dd50cca3b2c2c08a7902aa) (ReplayFast.packedGroup 6 0x169477981ff0a121b64228875f0d86045204bc2f90c0217d417480730c9a025c0a58c8b0bae16041648e7c8297025c326864b02961424228824f1cfa380477d806501ba1eec35e810e849f0be416485d71c1630f41a48c50844b052c12786c9067e0d24762414b894e4aa41648e7a812f0be4326864b10d221b45fc8c01077a129c2eb8581077e037473e8f0103721424228814b022a1b0435f878f0f521a0437486cb002a08940a88037012e08e40b2874086e325fc18b899483fb08a40af86010bea02f4174864d0c963a0c7308e031d220b240fe839121920c8e326864b1d1e49ec106c65d186507f62fe85f51d0e15ac37382f517fd030630085f505d200143268d8f1b0a367486891c0817b02f4114815f025203020afd297223505262ef868f0af10306002864d0bfa17d46c78d9d1b4e36cc17c8581191643448cf856b09d2369205ec005239501ce039826d04d639aa039c4ed1d05001e13e9252800b03048a8800503fa0302002c0070c9a0c8c04983a10646024c06080050c9a01cc7138281243901ce0a480051c523894109864d064643e41db80c102be17f42fa8073017615ac8ea9173140619948ac407380e602cc05e80c1000e192c10643238182001c3268323011e058c01791a10c9a0c8c047800702c6006c0178149018200140af83cf06e245a48ac80b903ce36f21d2c78f0d6d0c8e0a48073016602f40608005000e018c3258e251c52084c19180910fbe0a0411b823906720cec0d991628647001403980b3017a0304003864b14ee389c106c28906720cec19e82c3041a19ea0fed177105101ce039832303fa0ee4003807301820c8c1d281fc86470304003832323b2240a0fec0730126001c32683a100e6052432690f90182001403185fd0bea389471a8e29042609940fe80bb0ad6100c2a891ad1006480a039c0c100e6001c142806f07a6106604780ce8773001c060828507710f4e0608073000e0e96325828506760b540028e2c80e7030430085f500e60c8c58d89030e1e498c1a182e4864703540608005244501ce060807304c20c8c58d91de86470304003864b04c20ce40028e2504ca33ac71440738182001c3268323011e058c01791a1074a0524060800502be018c039864b07a602ec1b8840307fe47e42d385a10b5619fc1098a41043e43da1e9c323079f030458d828923bd0e9619180c1074a0a041e7808901163a221e7c00502be05240608323074a0a0414483710176018c06186a50f721a4438e8581256a39d21d2cb1b23be0302191c149000a38a471c8e2506460ff472e8e3c8647084c0028e390116030400380630c96030c90186a914ee389c3d482890daa475c19d41498182001400386010bea192c13d833906760d0c91482e481830014003864d029238bc047816300624894002814902be030473592451d0616048bb8dd482ab018c06180630d521ea435f9283021903060028149245603040c2872e818303040a48e99000a48ac717864d011e001c0b180e11be6240c6e886910f721aec35282650116035c031864b0186043c1fe84510a123b420a4c0c1000a001c326864b0292055492282c522ee0c8c86380208647193487c8093000a001c20c864d0126001c19183a1000a001c031864d0c9638a46fe91831c7e035420180c30d521ea439091b9069a0d5c71983ad072a114422c85091c790c8e0028063163638a48c18e3f01aa100c06186a50f721a448dc8357250d0556326814921f20304002800700c6192c19180b3017e008428491b9124211441a68357163611847198e291c6a389476d803f0426055403d4323818221c4326814921f20edc0028323233638d473980d516362f5a191c0c102921934049800706460e860b1803107a50c8e43881fd076e00140318e3f1c5238948ea840301aa084c8dc83571c660eb491a8687001607ea0fec64d21f2001400380630c961d6c8dc803106ae2c4c7198e291c6a3894713803f075a0354109807b0d221ee43688322829300140af84ef03fa491453b8b1b111213bc0fe924514ee1934047800702c6035c01880c112062c6c708814900c6192c1d28ee51c323a2404483a1018649cc8648ef2874301bc03186a90f521afc1d043a589de07f49228a770c9a023c003816301ae00c40608903163638440a480630c96022c1d280c307fa0ffc59143a5800a057c92285d700de018c35487a90d7e0e942c08e8707430e8408743a58d521ea435f806f00c63bb408784510ac60e920fec14909de030400280070c9a192c72285ad229e07f48f9802083fb030427781491c8a16b44818b1b03fa248c8cd41fd89de391406081490b5a2c6c30085f505d20f3c0fe83fd07fe11ca0fed2150472022c326808f000e058c06b914f02ca240c58d806301861a9435487b90f521a7434886bf116219dc0fe8de7013636fc03b824d242107f6045806301861aa43d486d50d4a1ee4379869d047200140af821305322c242ce8cd3145607f41dd8003036a0b2404f8dff049a36e233bc0631c0e1f1c73243cf8c9a023c003816301ae00c40118b1b079e1d722d6c005000e38fc53b8e291c7238d4712808b07fe16b40c18021233e37f22d6c21301aa0244002815f00c6030c35286a90f721ea434886d50b5a37f4164918b03f216740d987068b5b084c06a80050b5a037c6e88de08b5b)) (q (ReplayFast.packedGroup 6 0x23405840ad811a02b2102c06f04090f3604983cc841301bc104420780de081a105c06f041508de0488236846302441184233812208ca11ac091046919ce32586728ce3192c338466d8c9619b2335c64b0cd519be325866e8893183c22444bf8c9a12fa260c64d0981130e32684c2897b193425e43a380e20e8a090c06d024102ae04680aa8153023405440af811a02ba2a6c60d0a99113e307844e8897183c22544478c1e111a226c60f08991926305864882bb023c0ae415b811e056a0b0c08f02c1131632684c4874f01c41d346a5812248f234fc00523491a3e1ae90ec8cff00146d9467b800a36ba33bc0051b5517b60028da68baf00146d245c7800a36822d6c0051b29169e0028d908b4300146c744ef800a362a276c0051b0913a60028d8089cf00146be4473800a361a1e9c0051b390f3e06a8dd0877f0fcc86a43bd8b2619621d4c59704b10e8628e90e8867f148c208422180e20ea2106c5050a0e109426141638ebe1c2a061d15100410306386873481030c84010827b068648da039c7b90d8d00861d08eb900420e84758402180e62c6c1d08189028e18042fa82e30dfe0084922864d011e058c011802f040a0a1c110402180e6051c30085f516360e8417186ff01020d2c36483bd067e1934047818902c6035c8a79169011617b432585ff0182083443890c9027e0084324846f0356382c08686c10f1e1aac06183bf01a637221dfcead1d52115460d8c2c874302040398005027a369c6ce833f811606248a7816b02ca45a458d80050c9a192c6ca8d8523ea35f46c0826700ca060c020833f01361a7c3dd86a701860ff48648dae867f001411c823f242a3642040c08104f201bc0398b1b011e193430085f50312058c0178b8905c60b2e1a49236810301cc047864d0312058c017923d00e62c6c30085f505d21934047818902c6006c01181470dfe0b2c0408320841b08347054321800a3662165c13d000a369c6c88581045236ca110ce810b023b12106c2c91cd1057e2ea82a88293077485e40c180ca019c700407380e64914060917702bd03060608eb10292030619080730c0217d41068221027a04a417182cb01823b12165c28700de18042fa82e30abe082a110c20d04420efa106c073248a45dc106422580de0b2a060c0c11d710886039806f044249141e783a10c9e08948b2825c844b09e403786010bea0a9c1128349003a0cfc5c443cfa48a0836002864d0c9636cc864820c874304f41d043b98316033a1d0c06f0c0217d45cd833f82520b8a190c073000a49146c8813d1d01093e0dd81ec822f045c077422580de0202110d1e300e701cc7168005027a361a0a5c199233d025e04890c080e701cc04b4149800a04f46ce40738c9a192c864807281830be4112407380e600140a54073818201cc0028149079e36ba0a4c6010bea129c0a482210d9108360028d9121a20cfc6d740c180e600141a580c1027a369a060c07306960304002824f23da0e841dc833d00ce083409e800521a236bc32e864d0c9629fc92691ee841b0ffc1dc887102fe021c09e80051b5e47d432e80c30d561e3c3848321058604ac10643b9800a04f46ca424f80e60d2c12780730696030430085f503160ee2127c0c10c0217d412783b985d204f4106424f849e02340608073051601b406743a1800a450a16ec0910c9e455c11940c18742193c03980c101220a0c1198237037a097c0d9802510e218042fa864b0316171c174854f05ba45940c7818b000a363c8688daf23de36140338cd303f603741648c308743020c06042dd804a007400280811b29093e03983a105ba093a060c0050182052e6d3813d1d71030603983b90182052c326864b2192129c1e7c13d1d810efe09e834a8183193432590c900e6001406090d10256052216ec2f900e621c40bf80870c9a193c12d83bf05ba08fc0698ac7102a2b3c25383bd1cf6030c0dc925c877f001432690d10dca35f2127c64d0c9643240028d95049e3ab21dcc64d0c9643241d0ce8f094e052400291e486471aac06142dd9bb6093e253814b827a052630085f505c20d2c364407380e6031406681490296057c11b801d000a432c6c3414b851a46020a4c149012f001404b414980e6033406280050c0217d40a581491b4e39d412782e91c320b2419182dd1d110c8e77b864b05f2301c600859f0bbe300a127c4e7029301cc0c78148844b160492f41fd80ce49820a4c6010bea093c174814b02920e4403980cd018a089411b81fd041b0014326864b1b1e36146d990d11b5e0b24106422586460be411283a086473a447308e0305920c8a1d0c64d18022fe42c092a685bb07f411b414b999e01ca0a4c08700e646bc114918502923b2c7358dd51d92487c1a985510316383406e814b0b023a0c90992431c9e010c00a86790f761c7c8d3916c829708a416e84a7031e3b420a4c073031e17d403982290bfa15ac06481490295093e0c5807283fb009400e808080e701cc0488c86829717d42fe856b000a19343258d8f1b6636948688ca51b5d02f68df809e80e717f42fa80730452057c0bf817d105a3b2c7358e831baa38348cf85810ad63b2416e8551029e327a039d183000a02f4114815f03fa01cc04bcd9d027a3ac2039c6010bea0ba4039864d0c960be404b8e751c323bdc03381b901ba0b246038c010cba) (q (ReplayFast.packedGroup 6 0x37cc32c85911bf137ce26b8e1116d1379e17e830305fe1e540d4896d12c2138c18d92190f921c74287847f12cd1e565bd81a912f917163138df31bce0c343ca85c5035226b26f3c6271be606bc5b185c516ad1e566f9830d035206bc4d045c59be61e54186830b0b8a06a44a445c58f2a0c346f982f10c52379c316862b0c4e06a44ce84e30b8a0d2c18892190f921c74287847f132d17164bf82a5053e26a4498820b0b4607d42e290448f2b37cc17886291bce18ac3088b5309c606a44b1830f152a381c1a582a51bfe2d7c3ca85a31c19381e271831124321f2438e850f08fe2d326ffc28d054a2d7c2d185cc9be718a46f3862d0c56189c30885eb0bea381c6f9830706120c1454a896316a62cbc18b8e0b16ae138c90c87c90e3a37fc32c84d71c222d42705cdf3060a0c240d589629be7189c7038b4b1be6382c6254df386162af418689950c56311c3148de70c2217ac2fa84e31c32197c3e4871d1c2a19642c88df318a538662d28c509c2b135c6228e1188f21432705ce0b16953836858865e9c170c340d589949c0f315c1828b629c072d8c1858ad49c032d5c1858ac89bff16446f98b5e9bfb15cc204404f809e432a6fdc1ab16dd37e65bb8df38b46442a6f6c5270a7537a620a84790871379e5ad830d060a26940d48c4e9bc3133c2234ddf884a12fa6eec0e102b5376e2cf86609bab107c2234dd186ba0e8a6e5c5390e5a1e1a1c7c64d0cb10e161c2801f071d372634485ce9b8b17f432c4dc180b20fa41ab83869b7f13842874dbb8992107c2244db98f5a447a6d9d2270ede14e42f284369b5f183432c4dab883e11326d3c11d0c7211d26d2c63905c5368620e844a9b3b137432f4d99883a11226cac37d0a9936462cf85869b1f1d942864d8b8c72047424a846e895f13842574d878f5a19026c2c60d07793606083844c9afb14c429780349ad7121c2894d67811602242c34d5b8542033a6a9c5bb019d06860d080ce9147040c224485790ae0bfc4514d4f8e121d5a683c1bd0461340e045808507b533b6045808919c533ae3d7878699c714a42c44ce1856a0c6c17d44b1882e12c2669c281242d1c960338725236607c48db800b03f5333e04680ce995b006c0f34cab8996130a652c35521d9327e6a98554992301640554c8980b607b2643cc8902fa321a644cc891f9e06148054c89830605fc0c38fd2990f06040bf8fee98c30e5c093807a987f063c0674c3da2f21a7261dc60d03d930ce6189073076241ba618c3ad075e41c260dc04d0155305e0c880e702b530362cb83f897bf18c4336410d83060b240864bd7884a131c27884bc973703840c4816b02b52e2628f8658965b196c2844b2b89aa2c9e30786589647135c32c4b1b86c20d7c304479f87e205d4055425384a61e7a545c2bf01e929fe0da9293226e07e253cc60d03d129de31884f50cdd28ae8ae809c94070d0c199415f84fa057a1dcc06d0771248e2ef840c8bbb177432c49218a3a06c2484c19b0665241e2c78658920b0be40bf81509207164412e48f784f644e2458c19b165922261a7839490e3119c1d3486989aa1122416c03900ed20ae0878815a29207fa401c10f0ab21a021dfc3bf0fc7176432c47c782ee0fc405547c180660e223dfc60b0cb11ef608787bba2f21ac23dcc45902291ec621a80f68f471e8c19947a9837245840fc82c306651e9e26a86588f4b19a419c47a3851219aa3cfc3f301591e76318866a8f37152c1c547518ea212aa3c9c3f10cb11e4604d878f8ee61a822f4c2cd0d1a17a23c4c3ef01591e0e1aa838a8eff05d432c435b89a206c21acc35b06b2182212ac05704aa0fdc056477d86660cd414487798c6213d433547738d2a01da3b8c4170ed70d9c21b47698c8e15f21dfc411077e103216fc2df0bf60b9a3b0d1b1072d055603781548ebf101493b40bd810a02f23aec06714551a1e03486868eb70d740e0475981122c9a3a7c08b1d6d1d3603492008e970ff48d34747810a48fa3a0c071019d1cf604290da8e7709ac8e3407b80c601ea03bc06300ed01f6031807c80f3018c03c407f80c601fa0a8c08702a107e603381f8813f021404f40a1810a0282113c089044d054e043815282af021c0ab439980d20e621cbc069072d026e042809a8787022c1e1439580d20e521cec06907390e6e034839a83ff019c0ff41fb80ce07ea08ac0650229043e032810e82230194088411380ca044a086c06502190f0604583c0878b022c1e2409d810a0272115c08904550f1e04583c68e731ec43d147358f621df2397c7b10e951c063d887008e5b1ec43b8472b8f7a1ce2377c7bd0ddd19f63d4867c8d6b1ea435a47218f72499a33ac7b90ce91c463dc872c8dfb1c4437e46f18e221bc238ec76b0ed11c6e3b587588e2b1dac3a3470f8ed61cf2386c79d0f111c2e3ce877e8e131e7439d47078f3a1caa37fc79d0ee51a163e086848de71f043c146e98f821de2373c70d0f251b9638687608db31c343a746d58e1a1c6a368c75f0f211b3e3c7874c8cf31eec33c46c98f761c52363c7bb0d9d17a63d385e88d831e942f446858f3e17a200ac68500291a0634080148cfb19f400a46798cf2005233ac67500290c7617c817f04da0c7235fc281046d1aee03389088d6f0374032916a8d5701bc5c446a98c5644a2353c64b225d08be048822e8163) (ReplayFast.packedGroup 6 0x11fc3f84eeb80de01c482980cb042648dc83a4ee580e201b40358f671e56115c7b14ee391ea0bc403682e700e211b476dc8bd060a212247ac2e71db601b4038846d00de423c8458fed2086115c32486290c5a21e647a887903ea1fe276fc42508e13b6e06486491cae3b4e3138506922b19342059111119f10442c7840a85cf126c32382e7019201bc283904305ce233c06485070c8e01c4743908b0aa24242467c64705ce032424f849b0a0e009c00b84110ae215cc46788e7122a0e2c1b590849da3489c21d47ef87d619623f2c7ef060a1f92767c4cd0cb13b26037806b1e7640c410a900c9d8b084c108901c919b07d446742e78c4e11dc24f849b0c8e0b9c76247ff860a20fa173c4111d92189c2b885730ffe3b1c0138017071601ac76782e7119e239c48a836b1e92084481242e7804e005c1c581f505ce2332767c07100d63d2c108902685cf1544038806f00da01ac32283930cd20b9c43c47ff804e005c1c580710ff21fc43fb88010ffe0e4c1b590809d9701c40358f4b0426419a466c06f00da232446388cb119e2334310841503ea149c43982e5055e1e846c74ec980e201bc0358027002e40f479d84110bbe15cc818838b20763b1c1d6900d042a1fc2763c017004a07b2762ce870cd51e9e2c787a69d83120c3f84eb98c722c6a75bc2650e493ac6132875c8d0f1a1c0fd4eaf869e0eac1ca4ead836a3aa613981fa9d4b0d5c1e54ea181b6059c0a94e9d8c6619b225cc4b916053a661e185b10da21cca748c4a702ad3a3e0be80dd02293a3613581fe9d0b060c08a4e498706016c2a64dcb860a2d7a493c4911ce6048c7424851924e1ffc0ec8850924f077c0ed87e4924b01bc103802b019d247e317866a9237107431c86089203179c16048f986d6234629485389107047431c8882910f18cc194866e9107109425e8dd108e922061b4853890ff0634703487b8c7211aa42cc5291b96160a41dc4e109552026294876d0de6160a3f4c59d0a56160a3dbc597014e096a2a1c5431d1a20ea2a1c54310f620ea322d0871ea60eb484645439076150c17f88588a8720ec15a87b710261fa4724860b018e00ac1028e5f011a00b401480910c4607d440485950c8a097415d854b00a2150c1d18609082621fc2ce852b193d21fe46888379e7640ec1d6903c901320244094645902621b406385c10f6e20ec3f48e490056081419980c5005a0244315862704420cec322887f110220dc2ce902e90ff3f6c82590472092167422b88f8906f023c18d82f9208224047e684571ff9202643685788fd3031c01582051076204c43687b70126023404885770b2a170412d825d051a073c3f488831012246c49281f5101b40b481f858120891fa6063802b040a1fa448f8887101a249c0fa859d20891fa643f863f0f661b7c17f883710b2429c3f44e8d85fe1fa241dc83b061a06a43eb4e8981e20b0273cc1af0821206624f86489027204c73c8818913f22bc44f46a78c5e1a9a743c5d30821125e24b8e5690270c044094e85883a13d4318846e9d07166c33846c18d8239f638a84369cc3163432c4865898e39823dbc2f110ca39f43db8e8310270bfc4094e8390f62314724828d0c32372631f8dc90f653a060468019012200ac0f6825c9c9321b417f885e918b0234048825b04ae16543e8486d811a024415288c08f6f0bc4432886d1cfa20643db8e490fad1ede46281cf1d0203c441d82b105821bf43db8e749d030234048808f02f20d2473fc65704b539f61808e789cf7023404784d7020605e273cc30b107539d630c863e9ce7133c2488d989cdf16d4368922c90ff186430a887e9cd7076c732c5290a753986049808f09e6130272fc0c7018a024c325833b004124a61dd84aa915f024c04784c91251219643288ae9cbb0eec2c44929883e130a462c08d01220d2412b42cf82160b3a460c59104b522ee37f85389103220418d89288fa3006401581ec86670ccc72e830305fe1f42256c4e1095921de21284c28667397401480c5024204b409588c510ee031406381a9066521ee17f883690ef06a472f91150122023c0d5887720b60bdc802487790f6121c45d831310ed21ee460831310f5397e048808f200e417c17c907c918b00a4062812d024239740d4812b1cae0bf4462486585fe219272ece490fae06a444683051075395e31586489c9f18ac24d86489c930c3441d4e4384fe070c1034e3f84f238e271ec059015929765358a5d06d2294a0e5c1c90396182271dc08904c648b271cc1bb040d38d61fd8353073a49bc1e34e338a36141a717c3ff06a615441ce4e2d81ba37ea714c08b07fa1c82713c19302b5389630d86609c47177c1a482ac9a0f09246834e21a32e1eaa70fd0bb0c7d38460368e109c33173470ac6890f653846038846c9c1b129c1e04e0b8b020f0a153c27b054d1ec602487b08b6716042d94e0781220a040674dff850a0812359c3b1086a01e435980f68a2f145c0ba81b09bf701948c64df980be152c0f64df380be00d26f3c5330f9318dc30440b18a9a164c2ca80b08323098c0db823b044d039e0c880e702411e560c98281066517162e2830305fe1e543e481af035225c23e4c2ff06060bf46fd89648f2b189c31685c505fa0c0c17f83010f2a18ac31486110bd617d46f38b7316d625945988a9709c60c6c90c87c90e3a)))) (q (q (ReplayFast.packedGroup 6 0x3ac247dc8fb117a0a4c4104d85804e005c307860d0715243e038806b1ece3d8c1d58f5f121e3086013801707d611141c3490f80d601c47b18f6707563d7c33d8dad109f1f8c32c83ed08191e6e10687dd00d61e6c28c884e921b011411f80bc909f04ec7a847fd9842169a3edc06b004e46e4040479b841a1f743cd83ad00e214643ed479b841a1f7428c879a8fb704ec845479b8a3e12743cd813b21091e6e0028027002e0e2c6c28386841b08340fb89111dca1e6c23b87db121e0e4c30a88ef0c7a1eb4913884f075a11dc24a87fc909f1e6c3ee813b041a1f6c4878ee500de01ac79d85511d0e3d4a3fec43b11c11f6e10687dd1dca1e6c3ed806f00d6213c79d84110bbe15b47a287fd041e3b1c79a484f8fba04ec3cd47db804e005c3ed8443071615b420847db875a104403787fd027640ec2ef8ed28f371f6c10681f7122201bc03588e109121e6c7a08ed11eba0dac427890c9da308340fb891111c212241b28ed10c85213e2088e870ada3bfc487479b841a07dc48888e109123b94787879b082201bc4274f0f875a01bc82784110bbe3c646184ee5841a07dc48887dd00e201bc03587db11c2122409a8f6120a210442ef8f1920e5213e77287fc8fb708343ee81030fb60c344274ed19da21eb23eec0710fba3f2428e820d0fba01ac0388f1500de3eac20885df1e323eca3eec7dd075a3c3c78dcaf700d613a448a4f1984261ff2787c7dd075e14742918fca8fbb08340358f190fba1474788806b00de3c3c038806d1d0e3c6c2a88141121e18d42b5860308e13cce31e8f0d8d0a1eaa3eec06b1e3201b47868f11041a050478b84570a3a23ba106c06b0a16083479987dd1e22050478b4f478e4646cc2ac91b70012043a3eec50b0fb93cce28581f7019201c403684770916121423f88eb11fa11b446485051b761f7610681f70fba01ac09981351e9d3c06011801709aa13640844eed8c0617dc238486190c21962461c57f0afa14b42a648618196176c2bf8595055108361068eed027621841d788e711853bee92d86d2923b09c454748c3882221841d783ad1dda07dc03780251e0224744618f331df63cf62a58c889e673a1c84f4f0180de00942b68c891df7202c772cee5042208542ef90369dcb405410985df2045230e1d783ad118601bc2a88e771de2413a430ceed03ee3b943eec48b090a23ac0818861061a1f72772c1f700e201bc82884110bbe3b948394ef7919e1962778c40b119e1fba776c1f71dda10442058ef108ee122c242847f11d623f4779c4d51b313bc603780711f56177c7d98ee584263b92776c8c3075a2bdc48a4ee591ce202a57bc027002e183c306838b1be9245620584110bbe3a1c0378edf1f523f147d880d5042624547718fbe922b01bc7d4855104e6100c0368fa308160f5420885c9119e032c06480610046009404583531d3216047d7823104722bdc32c891502fa13640ae8fa49dc70f8c3f1420d918601c41068fb91bde104420583ad1f6e3b7e1f587e2841b04d44618071041a3aec84483ad0816233c3f79082841b01c446181f70192122c1d7848508fe0ec484588eb11fa420420583e107d623245cd820c9da7084c832479b804e005c3cd4ec99d8a3b2275bceb7001a0e72716c07100de40f42ef8eca9bdb152c76348cb8996232a47ac6130cbd239e8838642887b10f425148e586a60f02466c17d1c59232e064802321860572464c6311dc9231e264865891870324035864b0c9a141433d48bf804e005c2c785470711223e2c783cc90e709cc1328f530baa3d12437c0130006318242ac5270a71116e20a845a90a30bfc447484591f615c443c47ff804e005c2a3838a8fe3165487847e5856237b22f4c1dd1e650b9e038806f00d63cf48088215206507de17388f510e63bb417781f70fca1fc477187ff10a23b4c76f88cd08263a1c887831110aa3b9443a88e7108a23943118527056217a242ac0c90a06107c46d88c708fe2382428ced30c160324038806d08e224542814801900211e424288c89003232c23d88ee8fff1f943f88ee3002e00940f68801085e01bc013801707161ffc242884f121a07741b5900e900322fc24288b68fef11fc24287f91dca1fda3f8c8cd0fe2200418288c2900307d4182886e8fe320cc0fa885483ef23d4177887305ce3bb40fb47eb841e08447a341f7819601bc0358017004a10442e4857303da07dc7a09015246e174c01e8851206e416410a80d504d23bdc03b41f7802e009476984110ae607b42b881f70fd6084477947eb80d63ce41098ef083ef172406580710fd620040fb85d31dfe48dc3f88efb20e53bfe038806b1ed215447b04efb802e00940f6807101aa1fc4815885125263bde94882988fe31fc40138017075a15441c9909f0ff23b941c54edf819201c403685071dbe1412779c06f00d63d040658017004a48dc7718f4703da083c79c4ef18196005c01292371dc607b48114eeb86220ba26f6c5271bda188c4ff4ee580e201b420e84709da703243158ed29dc715cc20848cd8ae21042439c8f505e20b9c439806f20ae3b8c77280cb119a0b9c038887321463b8c20885710fe20e4c40048cd842648dc83c487385ce3b8c77288f500e201bc0368eeb1fc23fdc1d782ef08221fc4439857111993bb617888f49dd723d41788ee308ae0b9c7728eeb0ffa) (ReplayFast.packedGroup 6 0xdac23d9098852701c4149847b1f6e3e7a738cb210a4201c403585d70f361962590cdbd119e39c41a28b208f3705043cd4b2180e201bc03681411866035475b83b11fe2413459090929d6f0354038806f00da3fd482890971643084c1328b209ce301c403585d702821e6c738840b06b61962738c07100d6175c86a4dbd8692032c91b435b819213641ad4c218cb2134c20548eb80e2008c13282711c4e41aa465c3151c411ffe46587e289d30fc43f142e79ea201c41738211204103de038806b041a3d2c27480f68f7b02240dc867881ef01c403580f702823d823c9c63905d103de03580710192009c00b80f7085e121421a84891eb60e1c3de879309a206c417889108f7b03dc2178027002e01c403584351eb60e1c26c87938ffe01c40358da31b7903de035807101e2032401188eb0f7a3c1c07b8f2f04ab05b40ae40f780d601c407888eb0f7a3c1c6d185d7002e03dc05580a90b2e1e4a07bc06b00e201b479380d902fa043c35e83370f7a3c1c0b280f70092011c7ad8f3704aa01ac0388da30bae1dfa3dec06b00e201b479380d918423cbc0be87bd15ed30860648023160523ae23b807100da36ec46d846d09ba13c40fb88e191c2122c4754af78082059c07b49158d6a1b2a3edc4d1120d13a6274806b00e201b4793851d0a463d8c22a8f6089d31144035807100da3c9c7a58da30bae13a47b0840b0822191c3d384a28f8f180c22644e988aa110623f848303ee2442106c7db0282245420884e908820834038806f00da01ac03080170642365c7888f4b1e763c8c7a48401030a11641a78e870bbe19147a28551073a1c9c57b8f050f8e1f8a57bc08504ca034c35749158a461f6a430c3f31da61032274c7db028213a43ed8071026a3ee2410c63508e91f76122809e8a8f148c467451f8f66190a274c3ad041a100422087db00e201bc03580610a3e061422c84e92076148c2088e870bbe1914832855101aa084c75b800089d308343ed8441075a13a428f806f02762bdc7d48f1b0c8e134424c88611e7a3ec228fc06d1fce04ec7d144e9841a1f6c22083ad09d204ec28f44e980da3e8c22c84e88a3f147c1d68441041a01bc0368fe72076103479e85df20c9147e3ed8499081513a6200800500de01b40308af71f463ea448a840d030a147c2ef8ed31f623dec042800088831f6c00b80270fba0e242a3806b070e110c274844110411f763ee87db02763082430c06b09d22182709c54b03d5308603584e907d630823eec7dd00d60c84610c8bf1043361432c47dd8fb6009c00b844107d60e1a3edc027002e1f6c3ee882118420fac1c384cf08153086038806b121e3d2c1d89080921f0ebc1d58f4890431f743ed807100d63eec7a7908918420eb484147dd8fb6009c01180170fba134426984cf070e2084084890e8c83185c32048218046005c084807100d6208478a83b11f7920861d783ab1e251f763ed820d09ba384420583eb09aa1364410890f0fba0bc4872490f80e201ac78b8fc7075a3f02410c7db1e02102a3eec8011ea6236a3edc7db041a01b448780051d963c6470983ad075e3e3c41087dd1fe520861068e1308b21f6c4878005075a0ebc73884dd1c22208477f8fb4904311641d783ad1f1e001426e8e110fc610344108eff186139c67c784dd1c2201bc0368fad1fbe413c22c8fb29c2708343ed890f000a1374708807100de01b470990511f563f7473883b108aa41347d9c7e31f7d384e10687db121e3b2c78c800500e201b47d98e131fea0ec43ee8ff09f671f6c487800500e23ecc6198e9f109d3efe410840c9f6f08fc8314fb3921e084c1068ecb09ba384477b807102663f1a78cc00509ba384403884111e323ecc77387e29f6713747088f19082200141d68f8f0fc5000606a821304ca1c846fd8691000201da7afc69100ed3c661d78f5f075e01c4037806d08aa11fc7f18f191fb93d7e038806f108a04cc7d54ecb921e01c43ed820d09ba3844037806d1d9642247f5904120d23cf622c8eff84261fe2765c071041a1374708806f00da0ebc7f4903d1d963bde22a87f8921f01c4035890f06423d2c7a78d9707563d2445f90d51ded3a566d486771ded243e099890e9b7b175c32c48218196032403580251b0a22fc79e83ef04be208432c8e951b7a16b2772ce152265243e038806b09d23bfa422c41111de172424588fd05de21123edc07100d61f6c4878ee51dff3c546bf8f170756213c7894ee5921e1f6c77283ad075e2bdc4278fc09dcb032c03882cb1f71243e3ed807100d604cc4878f4b1e9e365c1d585dd1e921f74208490f8fb601c42ef8411121e422475a83b10fba4202487c3ad075e3e3c84187dd917e43523cdcee707623b52106c7dd041a1e6c4878eff075a0ebc7728f5e9f5f3e3c06585df11d21032772cee50a2a42727afc90f1dfe08343cd8f5e9f4b06e43ae4f5f875a0ebc7af8f8f9b0a3b627afc3af075a001432c88bf0a3a42727aec26b238522fe1f688bf08193bfe487820d0fba1e6c28e8efe91d3438c15448b987da1962149c8b9052623a27a9c48308f623aa3c7cf5101aa01c403790111f1e00f4122878f0e793d46146821305cd3bfe002807121463ba41d8909b1842213a710ce2122653b960138017088a13441c3490f8fba08343cd851d121d3b4e00b80ad1da3164432c4ec7841e)) (q (ReplayFast.packedGroup 6 0x214c42185290a7221161b488408b0f161c43187e7010a022412381db10891c6e2c3884f10c5161e043808b01121c6c43785870b3621cc41a86190c7e1eb4382885b0b3e16742c4886710ae179c317866d06220bec41c4587811602242c3885a90e721bc045808910c2219c6c8885a90df1e1c3d7886f0c7e186441a471b810e022c41e885b10e61e1c3c587850f5e1c6c3cb863f226617342f186110c2e219c2cd884b0cd613ec26e84b3109921ce67688530b2a0c1c408486f8f0e1e143d7879722661734433859b10c30ca474e484f81161fa4676884990ae21162b78852906709e41054823805e006c0f6481f85a60822405c349036120160dd82089003173c70a86428fff44dc03b4399869e0e623fdc2830b811a1e43786868ff3066c33485048fef06e474647f3899e11223f7c36d06d62942322c0390c8912e607684b88fb306d413881f88fa706546ee47bd8a6a00d23cdcbdb0f230bfc64d43cf8c260f3a351c55d07451916068879089db12ec2824441888213b44a281dd12b113b60ec81db12e51106495893d03be24b2106c4d31da107de01d80d500ed03de2d186610f8a1c0439a82cd0bce155204fc279040d01ae786863e80c31544754401780de01b4035820d01ee018404f84ed03ee005c1d7803b075a3f7c7f9879b0c8a3e247f280d1042611042058e8707aa3fe42a88ded1fae1f743518eac888307dc04f80f7041a018400b83af00da0eb47f988bf1c3601ac27690d4802f01b403584ed01e201bc7948f1f07563c9445f86451e42005c2208e111e56114c6f68f1d041e1fe2220c06d00d6360c27690d2802f005c422845308811e7e26a844c8ecb05b405546e58b2618342f4c4d121e1151e91384eb8eca144a1e7d1210cbd0efe0da8ec686b71464252850285cf079c2a6409f813e07de0a08060813f0b9c0fb851d1c22148404f80f7075a0ebc002806f209e42747d78f3d18610b9e0fb852101ee027c1d783ad1f1e001442741f781ee018417381f709ba116470888fd05e23b6a0fbc0f705ce027c03081f7075e0eb47c780050816233c32c806f06b60fac1a282eb209e4254164888485cf03dc04f83af075a3e3c002840b08220b9c76f8f0e85cf03dc04f83af021b190c013c7b50e3a144a00bc0c900e201b4013801708da04341c38dbb1192141204fc20d013e03dc22b806101e20b9c28e81af0356384445e83090fb10b9e037806b002e00942058411021a200447788db0916135422488fd089e17e4177857106fa21240f687f710f217a4479410d80e201b42368ef309ba07dc47084850912244204fc06b1b5201bc7a0867700c203dc106809f0816233c08683451eb2196416482eb0352135443a87d301e620ca086c06b01ee083404f840b06b63a5204fc0d9019201ac01180170a1614747088f67030a100422c82930d8a06ac37287d909d612940ae8f3102ce129c7848f6507ce02aa030c06b021a03dc173890f1e9e148c20580f700d60b9c086890f1e9e148c2088d970642027c7828ee300c1027e1f883be80c303dc035810d1e9a0fec04583d5041a0b9c7a48049069e243c7a7806d1e4603640378f3b1b2e0c84030809f0a8e148c20888730bbe1ffc7a28f2d01a605f4925409f810a01bc0358f3b0196018401291db0cf21ef40da8f431e6a08c411c8249013e034c7a2410d821a035406880f7075a01ac19083cf20ca1e6c7ca43cf821a034407b83ad075e177c2068411079e0fbc2919082879f148c7cd410d841a043407b83ad075e01ac19080cb00de1e7c8418eb320764a4c1e7902520ca49b42ef8251171210423cfc20d0076043403b806b064219146f68ec88c8b22fc6c285df0fde1032086c10d05cf3614035832105ce148c77842e780d60834078806d02890a4e0c28459021d043607b83ad075e420c29180f7075a01bc81d86990df21a448b080cb00e201ac01284111d0e17242ef864520ca154413482130532470c11c823120b903de106807100de01ac2eb80f7021a3ad481e82930a46102c2088e870b9238b42ef908d20ce09a406a83cf0d321be414e833d06b61f8a149c20d00da043403580f10289043607b820d01e201c40368027002e36f41498141021a41cc7f1879f08160e1c1c4851d1ce6152c83a82e71ded1e7e038806b0bae1e6c7cb80d100de40cc1ea879f0d264a4c6f690208f3f0344038806d1fc601bc819803b0046476c04e8ded02ca059c1739021200223ac53f8e27059241aa086c1410526083407b807100d6175c3cd810c8f1f0f848628dbb070d04363cf8dbd01e201c40138017021a102c2068387071239cc2b98dbb0a96431417387f90fe6202c3fd88051d820eec850410d821a37b4173410d87d60f841ea80d51b0a00ec038806b0bae01dc348869322f2476c6f6878f04ca043440f87e321bd04360388025013e1f7411c823f021a08bc80d481f80e201847d08f9d030a38a23cfc0d5007601c403585d700de01b400b80251fba084c03b86930d32476c37c879b1f0e1e7c1ea809f047209147098fd48f3f01b4038806f1fba09940138017081a0e242e4854b053209147ea479b9b0a005c3cf83be821b01c40368fd520520364086429381ee08346de807100d6175c07880cb004a1e6c0a08c331642148428e844f1c2239c443085d9081a164c2cb8231035e23ec1498823103e) (q (ReplayFast.packedGroup 6 0x3ff687583f8846309dc1184e618c1a39827fcc35707993fde2cf88f496530c2c5944f1589be3c548554ff589ae11dc7f04ff3a27e447a7f8c59f0b95331e2718cc69fdf38648994feb883a124c2234fe98b46172a32fc4e50cbd3f9e0df81e69fcb0c2c1828ae09fc7164c8614ed3883a3b4a7a6c3051e993f86081844e9fbf0c2c5864b1786162c5a6a6c4e11a993f760ef81dd14013b4e2498ed29f6f3edc5bc45358c6e14d43044fdb83be07745044fd789ca13846ab4fd589ae1e327e9c6030bf2080c2b54d5589ca35527e7c1db14513f3685d863c9f9301741c44fc78c6a1822540c1d915013f16264841f00be016c22643638b1a0d8a535c1df14d5291e2948149148d3e56309870f1ea53d8e883911e9c3f387c4684e7d9ea644d47dd4aa99f2a2aa23bace7d0ee93d2e20a8d509297252c7a549f783be07744fb4f4b9e963d8a4a5c305061a252a4adc30d12b53f065b98307154d3efe242836b086d2bae1828aea8d6b017c1c5415182a21b2c35a80f492ab0c2c4aa4fb59f6a2dba7ddc5a50c36197a799c2b11e653ee61b68db295d70c2c5754fb7860e2ab27dac30715453ece5b6830715413ec67d8830506162bb27d8caaf060e2dea7d7c40724b129ae0ec8a6a9f5b2a74187896a941707745054fab861e25827d4c30716cd3e8637487aa9f3f0ac431186849f3b1c747cb4f9b8912121c4e34f9789c614327cac30716e93e3e31c811d08dd3cde79b8b7a9f1345f45574f878c4e19aa4a5c30b12953d8e4a2830712c93d8630a863e9eb725444b543638066007c1b14f538a5616942c14f51861e2a6a7a5c3091e95254618589509e9f0c1456dc30b15b53d361858ae69e970c3c54b436386c60d5c1734f49870e15327a1c05701553cf614682589e6f16945b94f2f860a25c2796c30d16dd36e66d98db89e5725a41848b669e5318cc3374f2783ba24ca792c36d21fd3c8e1ae83cc93c711f44f1406b882e01aa790cf1b1e3f0c3417f87d49e371f3c18188389d93192c3188608910b2214186924e937f26fc7644d4d89c6353245ecf1b1179360626a837f1b013c763c3872d11a13c6e18282ff1881234e00b88d2916f005c45b4f1985fe314a78bc03121d53c563818d8e9e270bf45ab4f1185fa2d6a787cb571e1b0bf45b74f0985fe31da783c30505fe312a62ac2ff18a93c1617f8c569e030bfc62442c185620b0277fc42700693b8e2438ee30c853bde30f83170cc13bc60ce80ce9d9711dc7654ee38f6a1c746b54edb860625ba035c52b0c2a01aa769c62b08d5324e295861b19251c5638a87749937326c3e24ecb823a11b2685c4870912342a4dfc30d060a26fa764c97b06122de24eec30d13b927c618689f09d8f0c344f64ec19b22184c3874ea98f5a190a618cc310fd136167548d849d6f1e143cb85ca9d530c3418289c093c30c344f04cf18902122c678483b882e20ea74ccb6d16d22dbc5bc8b7b1c67105c41d86131c653a5621486089d230dac746cdb30f5926e618689b89d0f13847104e71803e07b2719d10d0c7d38b617f8ca8804b009406582369c53016c12f4e259c4a389e17f8305188938965a88e1585fa2da2709c2fd16c538466ad825e9927324c29585a50b1537b639c87870b1123ee1b59100919323ec4644ddd8b3e2c1a6dec97906122dda6c2c97d06122dea680c38119d707942a64c9b8f5e44ca649c7390f0d30ce2d18e24907f005c41f4c3199d644923f3c7e70f0d2e26242848713912d7624284871a212c8613b82aa91c323cc4704af7860625924b9cb71061225ca4d9caf7061a0c144d94af792d60c245b44a7f85fe320a528cb5f060625e24d0c6270cdd25de070810892b3121424384791a0124f60c481b09243324c2d28c98922f245c48dc30d05fe268248bcb57060625c2488c8fd121f0bfc186899a91fb25ac1818b5091f70c344d348f3860a0c3417f899491df184c30c8b4891d72d64181897291c3236445f48db890e11e45de48d986120bf44b148d785e63aea467c485090e2e32464cb5d060625da45fc96506062d2a45ecb6505fa2d32442c96706062d3243cc3ff1d3121d606d8af68fbb010c3ee487383023a4242ec60f1235145e0c7851690b709ec8bf481f831e38ca3acc26d0eb11d3e1fd874e8e9b09bc3a6474b80d21d2a3a3c0390e8d07160e2881e89db0654276484f831e248239ec0d10e7921163268161006245348758193004112e60ca84b8903b0bc472747f58aa21a1a3f0c41f0f1b040c226478b860a0bfc445458787ba161c17f88a48e6f209c2ca89168b0f0bfc18585870b2a205a387c7870f5e18fa2c3c2ff0b0e022c04280890e6e16243c5870f07b51cde29488a08e3706ec10245878b0e16542c9871a8b0f161c46b85970616209238dc30b1039161e185871b0b2e236467685290f0e1cb42c387f48e37209c67685290f0e1cb43f0858783ba14ea1eec3dd10ba161c39b88430b2e1c6a39bc78d10a6022c04283db0e6e1bcc676885a8fcf1cb429d478d87ba21742c385950e37204414887e68de3048c86743dd811602142c7858d10b6210c4298ced0f161c3c42283dc8b0f0214044858710ba16442c6881110b6214c676878d0de2091c0ed87e68b0f216c38d878d0de2213c2c3885690df167c2e6484f8e361e143cb859d0b99161e38d87870e5a161c40885950b2e) (ReplayFast.packedGroup 6 0x445426b808d03fa234c856878c83fb135c081844d084242b403781fc844305b401282e700ae079c60c856d0066307488a8aeb1f620c447108ce90442307c23b81411cfa331a60ec05703ce306401981bb249a3ec488a81fd82ca14041108c1f028204b40fe8c1d198d307e26b8fe09833135c3f04af599fa122c60c48b7a0522bd240dc81b060e22da587c36707bd0b9e173858d0c1a009460f8da700ae15342fe8d2c961b2c3c2d28b0c9d973c4c6964e998c9a34b26d3c4070159369608e8da71b4a0a141034e7d9cfa2c1c5754ce58c9a3982173c2e70b1a33463068d2e85cf3394173856d0b1a18347654c5799a2315c74c4ecb89b20e8c1f38ecf066a33a479b8ecb12b13cde34186591e270c840a086769d9f00843f14ce599ca015c60f80ac95bf2b7c5704ce58b1a00942a68ce50bfa36ba73ec2fd060e4182674c19b0a09339626c840a85cf307c012858d05cd33466688ce91cfa3392628c4cd18a134be3268ece98a310b40ac83cd098531266978f4b1a65307e0d58f36983b0c145e58f12978b2f1427085a517852dbe5b782ff188a31046258c4918a2353c6214c19983230742438c1e9e6b18dc3c486089d8b00ec03c4ccd999a3cd4762900c99af107c66b508396d20bfc622507f89163162831cba705fe31c25f3cb61043e2f9a64ac50f1929308631c8e9495df2bcc2438aee9197232c1e74789856e3082065c06f0196420a012c02500b21e22573caf51632121458048cb95ce232c830cacd0b4a2b3a804c2ff15912b9e8318ae69fdb008432c4dc1884a335a6a8cb1909c22c42666d099199900962a5802498430ae401a41fda0c2410c7f6900903fa41fa1c7c287040d00060338000804b029c2c6860d004a37041ab84d7071e0f2a60ac4e31aa100962c680250bbe0962012c02500b2023460a84d702063084224849d1e6f029c205450fa2660f3c71087b5062a1c742878920984342b41168ef0982b0164053858d0c1a0e1c0198237050200846104c13982a16946094c95879e2dd417f8c510b4a313a5bacf3716e924864908c94a13308541078f3aa123175412c507d89ae42b401a81010891343e68782fd060a283a68ac2ff1481343e83e8a10833b05e40ce8b0299f734546878cfaa11f32d4808c305119d369e31c912685bf047416f42e18c0e0b826a5cda709452fde18a831717ed336e8088c269987121c5fa4cb5995e32d4661848519b532be6578489090e32ca68acd151a9612146bd4d0f8912121c6874f458912316a666d0311d8a3d12663ccc71999423615d835898ab315418282fd16c1315662a8b789813311418d8c0898cb31dc6478c6b192e40a46324cd199a2138466d4c7b882a31ea782cf0516f5422e38087c4a113038c0728608a10f063c283508589b2303266bc4cd097933366598ccd19ae3324272839321152dbe5b78b6516da2d9c5b484e12051315e17f8c569c672a140fa8d7698af312c6248c451c66315a841c06d01920ce416f4d3d8c7e44cc69e508196be0bf45bb4a3f85fe28fa83ec2ff145d41d6598831b169541ce0fa8b2e9937326c47a4d2d89a6196267fcd2d091211f467f4d2d99ee120c696507187ca1962837cb6520d714a4440481b802e206a834c21b20d119161228644a0d30edc2c450678a52160a22ec61d08b93bae30c8e1e9c33167c70c911e99df0db41b58cee9a5f105c20d8d2e8f7b135c22447498c6a1824299c5330f79198e1858a0088bb1d24858841b09ca1174331810b1dd53f961bb844c847b167c11e451f8a3e14ea7e7c7110d39147e37f851e847b08f43cb876f0f0a3994120c24120bd3c7678e905e9e6718647994fb58c7a42ec73247518ea21db2505cfe51f691f9e2498d988487090c1858fce8487282c557423d8a52173411e82430fce417a832c103093e1122663c4e1198d418e2d28ae4a0bf14a42c2505d8b3a2f9282dc52b0c461674829c1f50aa93d361dd83d895533d345544adb95b62da256ccad906162d9a828c50508dd1c3e30a870f0fd11d5e3aa87570f5e1c3431f85e10b09413e141904aa09b0a54400504b97be140c33850478c5e19b2764c4271d9140ce1b288c2a05f109c304502b852220025f7c48517dd40a61b38485222e085a813c05902f140962cf8ef6a0430d9c880501d8f661c2c2aa501b89ba14326c7c59b0cd52fbe20b836717de085c1dd9227178a363a6a7c417077612145f7c3670e1310dc1ec87090e8920ee5cf8bef171a2f245f383bb06ce20ec6a783d88f2704743c94fb7882e42d27a7c01d00660e1a3e4c60d0a5a1f2269fc3bb1c6512b620b84ac95bf138456f4aeb95d63eda695cf4f1a5533ee69f848b19f53fbe1488fee81ef187c07b5011986a121460f4d57856218641664caf995e32fa69ec61517c934ae54e830716d134366b184171a79233e4678b8d17a612145d748cf9a1a233c2458b7e9a1b2e142448ba6995f122c6574cfd984a122460e4cf19aae20fa4acccfd12b233c48084cfd9a5633f46864d2b9a5634f42418cf299fb11f42448cfc9aaf0c1445b4d0d9a1a11ec6ab50119a5e11fc67c42e78066007c29782e697d30eec7d94bc597d213845e2500f89ae040c71e8178a01712045c04fa99f522a6a803c52b0b3a1612802ca9f060e2daa5e5d0051796137c5df500589c613845d95001883a3b220e6c5310399)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x362a3a8c4170a520db429c83bb0ea140a647c84891f99403e73984cf0922402602e84468d8f106c49445858b3e16120f0c6d323fa1b1c37b81e09feb135c22642e18bf20b823fac4030fe93fb614182369fc331b4337406187560d3c0dc840300c13f5e5438a2703be28227e0c1d903b62f6a79bc03d1e6d3ec610986d69ecb00b41c4409b8072026a7a5c0dd021d32260df8c88964f133c593415d894a057214bd291052d3d2631d857e9e8f156c3044f37842a01da422c84508e53c5e22b848c9e2700e403c40e981d20482765c01b1d953c1617f8ad09d9f06540ad4ecb80620e2275bc0330062423274cc1990a0930ce0e1827f0409004e00680130eb91a2e2d18c33052a1a2a74ac59104b139f626384f3097d3806143820a9bab0a342e741ef80be07ba6e2c64d099a1efa6d3c42908e1340689987b30d123fa2386c5290dfe1c34680853a8b073adc2c14419831210626cac18902b5069603181a49aef061422a8bee9ac710047574d51812209fc0674d4b87f60d4c1ca46b380761aca3dcc1850f7134e61a783ab086a0dba693c49f21c11ca691387289a1b035403d48a389ae228a428c2b5059920fe41f801710a1342e77b908b22050ace15986849a03417c0e7821b04b133fe2ca87c70a990e3e2b3838e99fb029c8424cf789ae4192678c64b1cc133962cb8d0099b7164c6ca48d9860a23623eec0d30fb9335e2648dd48ebf09d43af422380ca088a3d4c26b0f511d860328f4680c315443b080608daf1b5c34b8077000607ea466c0871199331e313866b0512268262bc76f0a7d16f631785bd0cd92d0e62b8b42995b166c2e547cb894219220a6c14d0f95326e3258ed08fe712743f94c958cda19bc1a58c7184fa30fa636c32d0656033a62bc2ff1801308667f84f11a1633dc2458d38983b097c12e829f046d170e06685c2982b023404983f897d3023c04984c29783047c586c3a308e12c1e08f82e496031e246104af58bf217ec0774adf862a2d3219cc19b06712b5e57a8cda854f0f2c0104025804a0a9c5808ad709b218340288adf160e421207ec15901fa05e2583c7e30c9a0c840998f1703392b7e153802515be2c060d5840a95cb3f5c60a8d6295c304ac2364adf8a962b5e26c858d0c1a2b5c1c090cb0a1e00bc32c864d15bb0c84099819c95b714c460e4ad985fa0c5c5974ad78b1a097412f854d054214c411b49218c7240ba40dcba7042e2f02287c25d04be0a8411b436385fe2c02153c1a915d6206c15384770a1e163430689211a5a0d8c2ff8de092430a9c0d48c1912412aa617e8a94924322f42448ada903706a428782a7103611dc847837d1fc1232e509848b1439206e40d88cb054e11dc0818dba919720ec153481b83520a9c40d8ff5211d206e0d482a7211e403c1c1837b011e11dc40d907d005e1ff60c48b0286c717fc224913d02660c82153c363080e18342c683631d320a9a05cc5ad0172139a153d2590c1a16341b1850f03520a9c0288eca854f16343068d2d0bfa15341538c711a590d8e1b18c568fc30bfc63643cf86f6108422643638ada0f3c28780250b1a1ff41be83f906c61f847fe47fd83522bac2878921079e06a43f087fd060e2aa41858fc115b23e523fec7fd15be232a490c1a915d60f3c1b281a915c2248466b84dd1929248656b83070ffb232c3fe8315160e2c342708920854f0a9c7f64ad7a23e1ecc38387ad15ae2b7456ccaa915b20c2c5f44ae18352447c1b283b718321eb456ec72b15ba1cac17f83d916cd2b761ec8c4295af2b5c5728ae1214a445456e4c938c6a3a5260ec58d183931c689e82e695f3024c57c43cf879e315e0d48fb091a70c5c18a8ab08ffb1ff456443cf9832143c01281a911a60f3c672856d0b1a183462b83b707f2152c89e87e305cf16b401082e709dd0f3e30681a90a1e0f3c32687e298bf0bfc6234c19860a0bf41838a9497cf0c4c5a448d391a6143c67248d383520a9c287860d11a600842ee4b6f86c60f3243dcd4b10f5143e26b84d30a1e20ee0d4908e8a1f134c0d484d909ae13341e7c56d1f622dbc41d8aeb0a1e19741e748d386c643aa05cc7df017208fc2d343cf879e234a5e2c19316052c660178cac961741547b2821320ed2be61ab803491a72be470043cf879e13844698be706022a82580cb0118be12246384b01890e41fa57cd11f0f5a489c1808afd15f22bcc3b88b0a916f0f2c29783570a9920ee41d88b71af2325c58c8b0117a522de4908b0690772f1445b8c1910752f1688f8b070f5642c489184e1178a0c2c5864b019a1a349c6bb8d63043e0acc5804c658616402260fc30123c120ee41d8bae983b00740198f4898330bfc6474bef81b2043a588c2a504bd2c061dd8c92916f22dc270830118c9248649082ff06022a8a45bcafb16222c046a888b697cf2d445aa8b4d17de2d3a469c2ff06161ff68308ac709c2326a3c6cbe715590b9e3ef87fc84434334238416f8b02089a012c1a90049032e8dc8020804b0b9c081860d0b1a032c17384d7004a11342ff8d2c81970b9c01280cb02dd07f678283051c2505be26b858d0c1a37142a640cb85ce135c012808d00ae08840f18c19019605bc2268423215a032458140cb804a0b9c1108c1903c6015c2b6808d03fa0cd43c684d70206050422680cb21591e3626b844719e242b20fed24d00ae) (ReplayFast.packedGroup 6 0x35e604481b91a8b0efc7678eb09a27098413c827b1ee23de40dc82c9184307fc8a48e8e8b573e14201840507fe3df47c18f7f08be3e0422f8f2321f23bcc27884fb082215c467d85ab1842344c6bc84851a89428612b823b042a27e284cc0511edd423e2b183a2a03f0ebc6f9c5191f0109b6044826d236d1bd60958f768b6709941358f7517723dca1accb1b21d90c661ac8df28537060c7bb82d91ed5098e2c082630112064411d86ed238a1b9c37a924b0b660c6414d50199866405e16a8f769fdf1adc7b64fa581123e927eec13d1eed3f361078ecf84263dbc0288f029d2f050c7bb4e8187c23fe2715c3e11ef5337e25d90f8951f2a3c7b54c399b6e36d432c4c11803e432a576c551069e100c1ce4abd8b2a230a183ce0506020c1c5a54abb9872337c1898c9c95672acc608831b18992ace18b831517f9234e4698ab3157a0c6c57648d391a62aec1898ad4981f303c18d8c4a95830bfc5604e2182360512708c63908dd3816182830b05fe2af2133ce05202e099c80c4e0584c609b480f424f8c1a093a6d8c56b0af5366e02a8108947301740844a2194420bfc51c48d78c16235a6b9c059213516ce13785b28ec337ec3b08011072934de290840a9997065425b914c998b0c5418b8bfa985330a463c8313198930be6428c2f0626332a525ca1113ee292a0f7c38b006607ba478c5911d01238e063808d01220aac12d48df91be11f424388f091bf237c24088e28873105423e843899eb164c26a837d182933ce26990f092070234048890283cf23140f34ceb8b2e430a460c08d01222302645c44307152f362cf8fee975300cc01882ba8f7f16443df47c789aa0df43e38cda971300c42158cab1d9e12f25bccfcd11a12d763268c8a95bf16546d74a5b8b2a0e0c6754a5581560972529c53103c6336a4fdc4fb0f3925961b688d09077457439e47ff8c1a182c2bf443390da204a199c0d9030a043a14bc0d500f1053625d90e881f703ec0a6860f0c16233c14b8b89061a271214bc60f0c1620ea07dc0fb002e182c0a6860f119e11dc4ac90990bd617c423882970c1a194c2bd857f0ac60ccc2198e6d0816177c3c183ef00be097c7208a81090a27ea219c0fb002e182c0a6860f119e11dc4ac9099052e0ccc219860d0afe259417581a9068a0d2456b8b890ffe084c537848b14d11ffe74b82c90ffd2596305814d0c1e423a40ac0d902211ffe2ef8e048e8f177c723443388ee17c42f5860f029a182c4ac84710c1a15ec2ae85630a9e04f46c18d8d1b62367c06c827308661e0c179805f0586362408881b510290cce23b85f10bd6183c305895908e218342bd85630afe04f423780f106ca10d41d88d831b1a102c2ef8d93066636240f488230866213c67e80a7216910ce09e860b0c1e0bac1a28ad70592366a199c60b0c1e34dc107848b14dd0a5e23b80f10c1a182c32981450d060144865857f1c9600640298eb3086a38444fd40fb825604a46cb803b0ffe03ec0d4814d171203ec0d4812b0252365c01d84770c1a183c219811d066601b414b81e91c9627ec50b90db17510a5e130833d04720a7c1a58e93050a0354733807904260a5a219c60f17460c344ea40fb886604ac0948d9700761ffc52a814d12ca03ec06a8a491d2503ee0b2812b0252365c01d86b300f2036c3498e2b066e05b407d8dc706161d1a4b2c60d0c16183c4678cf512ca294a3ffcd970c1a182c30783af076215ec2bf8eb51d661ffc2ef87832466017c6664a5582560534306860b0c1e10d452d8a550912233c6b9896515092956305860f119e29544b290a094b704ac306860b0c1e121424388cf16ba296c4b2c1dd21a510ce0c581b1029b05340d581af11e505365e68477035606bc2f585f119e611bc27a84f10bd611dc2f8846f09ba182c3078adf16d22de45bd896516da10cc89987ad029a2d2a56fc60b137e17ac23b85f108de13743078adf1762388418a8b5095bf17ac23b85f108de13742448b8f15be3882679c1ab035e2dac184896c979b04ac0d781ab0c1e2f3421a89b2979b3acc306860b0c1e43442bf4b15943a2f340ed8aa295ff12245c04a819fba2a0458a4a6b84fa033a4fdca6b0c1a183c57f89fa94d718343078a6a9713182c30788cf01e62e244f5848919e543962ef857e95ff077457f50db83b62a7269bc60d0c1e34dc53481dd174d434e306860f1d66392c02f81ed00660e2a868c4070709433e0938d4a9d5b0f9c20649ff93fe14e20fdc26503f533ce67980f3138d1ffe2a7909b0aba158c02c805f1d86399c6e38e4b1d5a03443ff50c787de3242860c5271f3d42ee8ed809ca16b19540bc84bb033942ce0c18bee80db426403680cea14f182c30788cf0c1a2b9c0ef90a59a822d746b9509f8912427a850c60d0c16183c684cd0916ba33d284fc48b1a6d426e306860f0f0542662f585f1031e062c237406d8bd617c4036807108e134e60248d38a0a7188c829508d8b3a172a79ec21b1e791c36146870c9647183c591508b88be1a3a3e0cdb31b0d007600e87c0a10b13541be844696032c0401a507f8c6213fc3374db986ce36e2428c1f510a10fde306877f07ee165471e50778c9e09641735065883a418631c811d08e1231e307864d118d23d627088f4a0bf185c26f9108a0ab12742274acb95962a540ee89f4a05f04946cc4d8b883a)) (q (ReplayFast.packedGroup 6 0x27c7b6803102a903ae0098f83013e3db401880eb02ab022c0a3cf7f097643aa075c6f504463daa005c0131f0604447be86f51ed6019403a800d028e09fc1428279050e3dcc7bc8f751f0a02240c181ff0d5e03040ab800b08a2115c6f985028017055437a8f6b028e09e47ba81ff050a3de40c1809f1eda03b40758db71b6a002c31a8f4682af027c7b681111efa129425d874f1efd05560a3827f1ee6022403a82791eea07fc37a8f6b00ca0a147bc81830d5e03041438f8500263e0c04f8f6d02223df40aa845108ae3e0428d814d21d23dfc252874e82ab051c13c8f7503fe1bd47b582851ef2060c13f8f73011201d406b802f0ad1051e04f8f6d01da00c400d8023005200bc6db8db5040a081c2ad8f348027004c7b88147050a14d20a3cf7902223df406b86f51ed6051c3dc86c50e4e339c0098f71030a1164032807502ae47c4136815482af07fc7ba82790a69051e0098f710b663dd40ff82c30dea3dac0c281111efa116426e809f1eda03b40178209040a2084005401380263dd40888f7d028e3e142a8853502223df437a8f6b01ae09dc13d8f731ef20b2436687b8828f004c0ab8f7480271bd47b5818502223df422c807501ae07fc0098f851bf600bc0a3401383fe1bd47b5818502223df422c80750aa23f34009414781123fb47b940138e4a004c1ce409f828e027a0fcc1431e05051e0a38f8502af008c014800d14d5027e7ba853503fe051c7c2809f1ee21bd47b5817d02223df403a80d700620a241418f791ee60b2417c81f90d96055c1fd8564828f027c7b886f51ed605f404381111efa01d42a884030a6a09cc7ba81ff077e051c78182c9123a3de2139c53502223df404f8f710aa21bd47b5817d01ae003413b827b1ee63de40dc8d1305f20b24139845108ae1d347c18f810da6456c1ad8156828f044436b8f7c813f00bc0a3828f03fe027c7ba428f828e159c017828f0d95159e0888f7d004600a400684031f0a0a1c0674147805e051c14290170409051e37a814715ea00bc2b381ff1eea1aac13c923705720d2417145678a9e3de42af856702223df47c286d788061b2e37a8f6b010e05f4111c0d700ea088a2b3c1111efa3e1420186f51ed605f4043806500ea035c018800d058616cc7ba81ff1866492c91686af1ee6456c368872705f2055c25290eb1efe0d4c2c08873073a16dc7c184511659044637a8f6b006236dc6da811102fa1b2a088c6f51ed6044447b8f711eee0b247bc8fdd1e06159c3ac854f058601d4006891d0dae1f665018f748daf1bd47b58fdd1e061d642a7807501ae00c40ff82130dae15643ec491d84f60a047ba8f7303fe084c7d248f78ac61d622b3c567123a3de22b3c75902221bd47b5803105923dc42b388f6923b1d64018802300520034067828911ef16ac87647d9821e114487641f18dea3dac0118029001a07c23acc031074507c647b8f7923320b247b84111803604448658f0282231d647ba81ff00620e8c2a790ed00ea04442ac8fb103e1044637a8f6b01ae114408847598dea3dac06b80310a6a09e413d82771ee23de47b990ed074611442a78e850d9b45243fb46cb9eda03ac07681c08b6709e40178e3a8ad347c4147c2c3041107e636681630dd61b2c8fe81b905921d640fc828f0639159625290eb1efd0efe0ff8551077e426229ac0230052003406742258aca15a430440758a6a098401782050a6a08947c2827500e9089629a8261005e089229ac0231ee200342d942cb856e3f4c29a427384e611642a88c20852f084c6864061852e3dc40308fcd1ee90a5e01f834f08060eac2a783970e4e1a6c16582971ee90b2e13c82ca80c33f747818db71b6a3dc42ef806104223ddc7b78e2304a21cee86a841080c3177c7b8854f1eee4364711827704723dcc39d80610b023dec3afce811efd05be137816e8d6f390c7b841f18ac63dc20e1c1f10fed003600681c2819310040648f7c801b00340c68f78822700fc41840c9880a0ff47c280c91efd0036006811281930d74351400d801a3dc416480c9001a3dc406686c303e21adc1098f7505963dda35bc00d1ee20b240bd80cd123a1f6435d80d51ede3dcc6838f748737072c11b41ff81aa070e7ee8f0281bb035479b40c9831606247f78f6a801b062c7ee800c80eb405c7bc400d9ed63c0c0c68f79031e3e0c0c48f6d019a003410382051d62153c1618f850d6e101413a86c301ba058c36880d50ebd00360c68f7903123db400680cd019203140e18f7305f23bc40d18931061228ba006cfdd019a3c0c0068e391ede08547ba8075246d0036006811383163daa006c55f1f0a158c7be84031e06044c006818f1f05044e78180cd040a06ec7b782151eea3ddc03a82ab0ae20bca03acf031eee08541a48f74801b3df422c8f850a9e05ec16181130d8a1c9c1cd839d00ea0034008822304ea09bc0ff8f789d6303341124e9787323dea3afc75f1ee90e6e22c839a9d1f157c2e04155801a3dcc1ce854f1c85037606e808702f603340aa4e3b85860812001c75d0e42000c7af482b9d2e3c0a0ffd0191ee5002e2a7827f1ee609e47ba82871f0a01941308e3b04da1b448d9800b0b6a16dc2e485811efe158c7be839d069e003e715840c8017033432d865d1f0614742834009830601941648009236e47c48fe800f03fd0026004800b1055) (ReplayFast.packedGroup 6 0x61c7b58f8310e2119c86f851d0d4e141a01bc0611efa37442a7800f001a01847be8071231e001c1468f8500de0a2c7bc835d0126004c7b8826503fe002c6db8db50d1e43bc22880091ed6119423381cb0ce600d401b806f1ef201847be868f0026001c0ff800f1ee2099422880091ed6119c7c1865d030e3f74781821300c6203c418406f80c23df41ae801300e23f747818007001e3dc410981ff001a381c7b990ed1ba2153c7408f5d1af23dec8b0803f0d220a5c1d88f8108c6422c7b581851f05004e0308f7d002601bc7c283ff1ba23dfa037c0611efa004c7c283ff1efe16ac347401381923e0c003800f1ee209940ff8fdd1e06084c37a80b51ef201847be8071002622c2030c06f1fba3c0c003800f1ee2084c132806103fe1a1c1d780751f0101862a8806080df0fec2008f7f1f063f74781806f075a407c715840a80df001c0078f7104ca3f74781821303fe1fd4030c0171f09003e007827f1ee60a1c7c280071b6e36d40308f7d0ac61ab41d18dd106c23dfc2c0806f100a24840e28f7680df3dcc1468fdd1e063dbc12b821500dd0186030875f001e09fc7b982871f0a16040308403050a3de400381ff1fba3c0c031815700fe3dbc131807b0b92049a0abcfdd1e0608547b7807f837637e2030cfdd1e063dec1d68061001e09fc7b98007051a01fc40290a11edd01fe7ee8f031ef60eb401f8061001e0a1c7c2840304fe3dcc04482851ef209840038157042a3dbc7bb814100fd055e0ff8fdd1e060a6c0d24061801e0a1c7c2840304fe3dcc04482851ef2098400381ff1fba3c0c2a7820102ae3dfc7408f7b007e0d3c1d6806118c1055e7c28f7301120a347ee8f030b020d4c0308a59075a3dec6fc8f6f04ae01be11d8a0480c3153c20181ff1fba3c0c03182151ede3ddc6fc8f7b075a01841cb8f81236604bc8db81831ed5003e037800703fe3f747818063001a36dc6da918f1efe022c0ab8f7d001e0fec1a98215002e3dbc7bb8f851c7245d438d82d905a60b6c134854f0ab63de47b58609030646dc8d98397073a1d2c1d783ad08a23e0c7c08f7b203e191c21e415780de0034067802d211d003e037800d1aa2033c7b980171f0a160440340079eea00340078157000e3dc20abc2790ac62492003c5df001e36d46db8155002e3e14006807117723dcc137809f12460f5400381b9055209ec61c8f7907ca0fb47bf8f7b07fe16041a883c30e621ccc8fe86eb0da21fdc115831b0b6d003e0038db71b6a3df400b85df1f0a103404f800f11d20f542018fdd1e0609dc7b98c3907ca0fb47bf8f7b0b020eb41e1926f072d003e1a9834f001e3dfa0aac40d013e438a0a3c3e10819049e7ee8f03075e10442918f80822b1b442da4007822a3dc42a78127000e3e142a88f7d1ba2177c49190cd055a027c60641278bbe04547b8854f024e057c7c285511efa43342bc8dd11246027c2c983f8824f04547b8829f0a9e003400b8f850aa23df43a0802d074504562a782791c7e390c2ef82a904ba16542bc40eb838e081a05acf6b03062a3a03fc4031f0209a40ff83af00fe3dcc04480b51ee23f343fa40b59f020ebc8ba88051ef20b647b5845703061d8203fc26903fe02d4721807e80f700f413481ff0fea01ec7b8869100de1b8c006826903221fd47b98d511ee102d61d787f50d6d005e05a8f75002e3dda03fcfcd1ee1005e0068fdd1e06005c1098f71050e157c492401782223e040ff85d3002e01fc7b9869101d63dc41438e8e8223174c19f407f9fba3c0c03f83b1075e3dec06b8f7c81d700348b086bb02563dac1648f7905120d143d440179fba3c0c2e9800d01220a0c3cc83b900e2005c7b58f7d02823e0422b807f024e352c7bf87fb0a9e3a0474b40d786aa1a8a05ac5d31b6e36d413e840d11d2027e20684d1082101d60a08f7680472c0c7b64013805a024c7bf83fb0d463df2005c03102223df404f8f6d001610041fd81471f05002e0118029001a033c075800b1ee204447be86f51ed601d405a801302aa3e142a880091ef209ec1408f751ee63f347ae86db0e4e38bc5768f7f218a3dea009c0eb00163dc40098f8302223df437a8f6b01ae02cc0ff8f7503e209f413b81151f0a3dcc361855103850556075800b1ee21bd47b5807501ae0a241418f791ee6060c164890a816b03ac0058f7100263e0c04f8f6d0dea3dac03a80d709763dfc045815502ae3e141448f79030602d20abc155013e3db40098f8309763dfc25280eb00163dc40888f7d0dea3dac03a8551001238d47bc858105023dca0aac0eb00263e0c37a8f6b01ae02cc0ff8f7503e209f413b81151f0a3dcc35e925b02ad03ae0058f7100263e0c0888f7d0dea3dac006845108ae3e0407581ff0a6a3dd428c81f104fa09dc2818f851ee615443fb8efb02ad03ae0888f7d0dea3dac22b8f8108a2004c7c1809f1eda008c01480eb03063de461f851b103e43a41958159127903ae0058f7102223df41118f7901d609ec14082891eea3dcc7c28089037215446a240eb82aa1bd47b5800b1ee203ac7bb82c304463de40888f7d08ae3e040328075001a46dc34a826d045e1f6410981f8845f002c7b8809f1eda1bd47b5806500ea00bc7d2875d1ee606d411787951ede490c11c833d16123dd2136c1f5072601fc41542238dea3dac0058f71059203aa0aac0131f06))) (q (q (ReplayFast.packedGroup 6 0x35f258ac83f1fc12c4641f8c6c883320fc20c4b09907e31c257cc83f15f12c0641f907c8f1320fc3c4487f907e21fa42dc83f10b52bd641f8d5a95e720fc66741a1907e0682576c83f1aa52b4e41f8c3e916320fc4584035907e00d255dc83f21592ade7de8fc308b23e8a559c7850ef52a3e14a85ce940b20fc31384f514092a063ba89af061a2d923bac3050612259a2f0c59721e115a61858abe8a730db42b485e10bc61dd429c4a739f72361a3f2c1dd0fc91ede3258ceb0bd6177c47487b7037a297e11b8fed050219b252eca5d06020bfc54c4a5d957e0c2c5a64a598b2e029c12e470d8d121c342e640cf907e033a42cc3bb10b1295e17f846494a3137448f4a3d8b361de2517cfb91d512816402877894070e0c724844c936333e46778d10932720fc2798865100a2606279866a92f713ec237437786ee0b4a0bcc83f014e23a415084d9083205e24aec7b50e3a1ecc34489538a1a172c26e8d8e927b120482f4925841e363207bc1f501ed24861488dc8923b404c81a82151e7d245630784cf21e1242e1468dc8920313246d548f78b2a2c8a29ac4810a6923a60538112917722ec3a248e5816601e245dc5271175228e7b085272039220610a8f4090e70174813487192ba0c3455546e785021b9a103c20718da2f7a428c487153920c65408b14844b11243288224801b0f54006482da15a1132415c9211601208630d844a86e710d4024837284c7185c131481f8c9a182440cc42d085600d2407c66d0a11201e23e848714e50a3e2b8828e900b003c337462d85de18b440c43f587ea32420f6c05703d91bd679583050de909ae18182ff12f5089e0dc826b044d1c0622a823e86e30dc438089ac8a7b149c0ee853c8ff735546ba47f78912121c57947f5861a0c2c90247ef884a11ba3eec30d12a51f663368c710cdd1f4e2b0823e8f8312e43e98ccb08911ee605385971ff91ca623d91010e520eca3d4c52711010d1631984f30cdd0a3e2b9862b083a124c7f583450d520a3c1bb83a28f4f124c03a47a3832a45323ccc41d092a111c86686408f2b1f748c991bc8ee7107403884950c82186c1aa84468ec300647b2475f8a56414a100c21304011d7604682568eb30e8c776474f96c626b40798c788e9b017c2a5878286e30dc4380c70113820c6c4c0474b81a220b23a0c41d1bc11c965f38b628e370aac12b4701862a0c4c4c940bd81a602f237ac30d13610d1631583450d511bc65598aba8dcf17ec2f986010c0e0e6a371ca5105fe0c344d446db89162cca36bc16109851b4e3698b53060625b2369c30d05fe2672368c2ff18d51b3630787a68d972b946b8461b81fe041401a42d98c360b6235dc47b1f390f261e48b888b6f03342db46b787f62392183c239060d1abe26a8fe48173456405c468781a23c4a339c2a51d29190624a90648c4b114c6b141918b222c420b9c173030505ae0b581908ba31074807450f8b22143a2dbc32b209d16d6750891510e916ce02d911c847f05f47a5409b847e026a1f4c05906ae0fa41c44187830e197473745b1850a082a2d5c355071115a61b684870f81159e746864288cb119491d456589260a3c354455f8b222c8a166c7010599156e31283930a4e07d42ab4027804e18f22aac62310a114ee2dc88608a6b441c32044658352232221ec64b16450f1630b848722110efe2c788c6877314b466d43978a4e414a1b0c6f11bc10d6e24c846c869b174c3384345a05e11c219fc4891b710b8e079843a83df017c0f741e18996164c1e4837907f1010e10781b5048a034c02181e085b718d423842d98a5616942aa42d389aa111a164c52308150ab602e8c8a85533a045eb429b8a5a3f1a14bcba9163503ae17182e5050a03aa093c527024d0a3e20e8d99088e01741c48355024a11c2141c2ff15a509e615a87a084ef1cd4829427385fe2b0a137c39108e109b61778e4e84c712047da423b85fe28f2117cc6305fe2e2a115c6692261088e2e88658840f31b483f8d5282c3056c0b08195097900361ff800c8403080452f8a5d04020d9c52b42018fde29720ffd1d311a107e63d1866e816f1c7c3498395016e01e20f8c0db0d6507ae1fe8e0c838f018c10982651061071606281b08387039477f41a58b22231a0c8c0e102c1060e02a80aa82bf2fdc605415995ca35ea0abc02f003607aa0a7c76f0df6240429d412786da14e2089c59704bd03261f39258816b065458140a58bf2181c171407f854a0d2a03dc5910b2e103203ac41d210901c624a8d9880df16542a6406188ee228a01bc47d1e49008e55b830b1679005e1808b568027135c052837f07f1003e144917e801b0d44705400b8a360532003c481090e32f2001c01700c23df47ee8f03000e003c7b8821303fe002c2a790cd1ef600fc00187730e61000e0308f7d0016153c1d1834d006e3dfc7c2800d00e2000c0378e071ee616040098db71b6a0f0c1ea840d0816176486a400b806e3dfc7c280611efa0034038800300de381c7b98581001e3dc40dc8013000e09947ee8f030426002c7ae86d30db6471492d86e7045616c42e4840d07aa0f14252814f0045000e01b8f7f0116000c003800f1ee209940ff80371efe022c7ee8f0300c6004c0308f7d0426153c86681131ef5000e0098007001e3dc41328fdd1e06084c0ff8063000501be7bc800d0306) (ReplayFast.packedGroup 6 0xc345b6436d936618641b648bd8d123fc23bec1ab02910f2e2cf913e855305240138c7106ca445477589b90b2a0dec15483cb06c32c9c1b0877d0041052645e814915ee36e4245877495ef22f40a489b709162a02523c2ff15ed22f60a48027222a22f431d9010917b05240139115195d06065238b6882a3105c88982171f6e0eec255804901b606040a8414982920c1465941499552186431e87b50e3a052428989b68dcf165446341498c3218f43d692270292009c37389b51376085c45e836716ce0bfc62149bb9e022db24dac59519a11b9e88a90828293344c30c863d0f5a1dbc0a445fb8bf63fb4373866c804f26ec65c8027136a2ed257fcb7f08fa2bfa5dacbd70916120c5da4c5998b2120c637410d821a287265fc10d174d32ee8108b829973009c4da89bb004e32ce17e810d16ad31b626b8d74988b106c7cf4b7f9746120c5bf4a0b9af62e8c2408ba693770c1401349b5835623624d7ccf514a631b48424933935e24cc4da89ba857f0df44804027804e22fa13cc2bf1cc900de18d8ddc804f06ac50580070c3218f43d69227006e009c65f8cc91966408465d84d90c7635d420840278c32282c0038026806f282c01b8619000e18f43d68cbf1992335420a852904f2312a01bc619141600dc0038aa90c7a1eb43c28afd14e73b8c66040379416001c68986190c7a1eb4913876f1cca00dc15f82ff188a18f43d6922714e610e465c4a0b9962135c08186190c7637846ef8a0b1aea37b466c91410b3e3372505c4d7079e0df448087b9141537b626b8cf10811377e6598ddf19a9378630c80269bbf186431e87ad0ede135c08185291c3e41ac1b28fd51202104c2108aa91e661ee45b34dcb98e20d9446889729b730c2479749b79e5a26da628c2b118a12c861858464938313646ba48e991d22c8452c46a584ba1a9412f49b58a5607d482982d90aae166c4e083930ef226d245fc8f3117d0406083810116592dae0fa8b72948b0e7c2bd4973860a25ca521c30d1e4d052630c8529148605248378b66948729148358a4293ef27dc52581db152d00de5b58b67006e2da26dbcdd511d133f66c68b7298a30ad45a544ff89fe033a4dcc9b916e12bf67da852916f22bbe0e7836513ad2b9e325855e8eb314b43ac4539890e14e204dc0d101350f2626583c8957b00c462846af88421aba021c265008515963158564838f03540e342718ada2af2004c27100111fde3fb8ae693af29648348cfc8fef2bbc3fb848b15f927564eb8487090227526dad1330e1a1eca54ec30106162d7a139c273153a0c045a84273861609ca6c3cd871e322dda6c3c2fd1b95344e6898c4d05fe2dc2615c09507bd309601883cc932718bc4c949639b0e258c4a24c23984630ac6124c23890e120461149638602258a6d5c30d126d254618689509b330c3c5534d7b890e11f45da4947861a35ec4a34d4d97a2121c5d647fb9a9a1fea6c7cf1116e5363617f8305189d30ae23e8c2a9a8b16446a2867296b30c2c1808b589253105c494492b861a0c2c4954c17861e2b52236c4251bbe12f460b8f2308d9307e60f8e0295632ac418082ff15252ac6558830b165d065e0cd819708d92aa6702830715522a5a0c3c405030d361e1878d7d86062a526bdc30b1f55087e15a821e9af3351412c4d7599e200926b8cd531aa9358e2cb8b2a94cb299427b4c03968a0bfc60144f795560c045af436189ee0d822e1c5c30675356e10b8bc690e321c46ad830f12f124fe51d8303127d2c061bd8b0086b704741ad4bc188522f026afc32f0b763a7262fc37b18bd356e18588709aab2a9c1808b5a9aa70c2c17f8acc9aa32e7423283bb178d29961858f04847708ec5124807900e299262fc52d0706339a3f9cabb0c361fca4f1cc5f16d5001e0038cc908fa32fa4ebc9e313ad2f0631c8bc09a8b3d0c12d4d0d8c7210746864075892a01d23acc52f0eb1344e17e830516b1344626386588ff71fec6af49f59a220bfc18589f49a23283c18089f29287250c1868a289a1b183c30486510891341e307864d083e1822677c0810171339e3078abb16a5333e0a0812d05c92996532848114d132f6215842d079a36542604a4f94520c145274c6d89aa108455d861b06fe113a3a0c507032a130a0f6c25903da096a2e8d009089112463098c6c8713174424883890e8132760cd80ce878b138c1e24c9585fe327261fc329187d0c9e19380ce8e93109c3a4436d86da387a645c0311b290d8620e836098e312443a043619ce612441b04c6d89c24422439c873014e108a386c59f0e19318e12d81bf03d9087e10f8dec98c318c427d866e9817302c4424c3f8c660bac5c44c398b8219b23ecc41b2181140e0cd85028847135c6dd8449084606721a3c3470fb130864098b1090e7135c6dd8449089e108c21087fd10e5302e0d488bc8ad30bfc2b44be79d6e0e22402c627100a3e1a439c87307112f5e8058b8497730c344c149c7861a271a4e2c9c5061a2dfa353c6a70af520fe41f830d061e2a6241fc96706162532416c83f1059207e41f881e903320fc40c4805907e2012415c83f1055208641f88208ee720fc3b945b3907e16ca3ecc83f0fb1186e41f861a971320fc64a41c3907e070a299c83f0a651d2641f8748840f20fc1034319907e0c62535c83f14d5003e41f800e96a720fc79a4b2d907e)) (q (ReplayFast.packedGroup 6 0x5a41ef8513172d05ce3da871d1ad605ca4b7cb0308ca186431f87b30d121eb4913872b13f62a544b4896706ce25ba54ac30f060618ec4618595152927ee58184650c3218fc3d986890f5a489c3958365163625a44b3896f891245048808ff11e9a166c4b6897d13f625ba58dc3650c7e043418787ad244e183458d8a9b16fa165424488df14052c6e31f830f0f5a0c0c3958afd15292a9e31f87ad0e562e6457e8aa69607043430c863f0f5a1cac5c8895115fb16544854987861a261a549c30f152525fe18682ff12fd2bde4b08303165d2bbe4968303141d280e5c88217172921c6550830f12dd0b8e46f82e28b072d1459a8b4108ca160c59d42dd928e0b3e7d58a9282e70b7450e414986220b3a086c8710b2a23845018191021a11dc64881730291242e485863b15652b962ca863b168a20041468ab2821b043447088711406064433982a50d0630cc3f5c7eb02823332559c25f012a40cc1ef494586ca09c2086c10d128a0bfc4984945861a043216ec30d1275043616e88cb021921c6438883e907720ec4a74871956625142788870928b35f44a24ab38616258a501c2dd0811248e54c848b154521c616e830d12ad0f465e8902b15450b76267860d07a2165456f88df0bfe17f445b8a0300de008452a913d0502324404082dc87a3248c267849d07a244f48658105089d0f461e884cf16de0b9c73043d187a221c23fac7f512c52a1631d857c92a325447d64a8197a2122c5c54a37972e122c5be483b861e0c3454d474b90761d2a0cac195019d0b8e10b82e3143528ce31c860908e20b5c0104a31946628c451b8a7d8912085a4afc95f182e26b24afc3010606257a53ac4c7097d29ce26589068e3731ac1dd8c8e818f024404680c70e3529a67a18e7e94c712546d049419282298c04c8a08920f192c48342478522091a533cc9718ee11e46414a439486299c4f2902b1599299e8158ace948f13fc58a42f78e061e147db82f7217d277e89f8e7492272fe45f9891313be30022c1c52b0b0516f632581cb14bd167619585bc8b0716741dd858293d70eec4f54a43980242345ff42a18b220a841408d7907e2096a4f5c7e91566416a3e3c52b0f8e15524f2ce751f42416a4efc3bb18610f3e20b8c7a857f0afc1e74807900e2a1453a847914dd0cb64f589df08f227920adc32d02b51ee626c87b8936323b44d845039f0e140c88747df984a365204bc0970fbe19b251ecbc51606065433841c3806a070c06f846e9227330c5fd43138626331460747539a32124468b459987da1662330c9130cc21d4a489d0931eaa0ebc84a466187620eac7ab4313993233741898c3682bf057c61742cd8c3e198416687c482bf057c18d8bf7188d23fe684909f214923b647688ff1a810c566148c09062a0c5c5fa48ff86ce0dac69448ed86d20dac68d48df8c9a34423a9cf59075a425a365c7531ac90e6e46f88ed122611e447f415995ca056436584df1ab9095e1cd8256937b2c6c23849b994d2138453349b799261d2401a49b38d7e41da4bdc031071525ce11b825a910313541fc47eb91021fac79c82132045220681b888120290a7602e838a84cb099414e496587c6102a14ec0d5042601de14e929100ed170e14485c2901320247324933807600e400148d994c60eec53e473f8dd21cfa3e3c3111d06414a394c36707261ca21e7c7c719ea0df426a8593079e3ff402b882d14a602a23bec633130114ce6f3853316a513c62458513220a42ba03ac07519fd009e01384f116620bfc5f844f1860a0d8617e8b2e8553128c8204181884a18c44bd41498a9a180c2254027804e1b8203ac1e51059009e5548075004e052415483610c32060431f87ab216213c4372877c89e313c47718db880eb06040a48027055201d40d5830505fa2d447718b56917f18ec4678cbe8efb0c146de90251b090d860a4818106c218ec4e088d88eeb0244046825c89e301d44d9436195520aa60a4818111b21864689863f0f5a1e143b7836c83032aa40a48181055213c4372861906c218fa37ac64d15bd13c615484108303052401381810c3226e470f8365086226cc8148a808863125420e82d286c3361c1e581fc8303009c0a4861906c206021b6c5291c3e2bbc73243618c3218fc3d6878518a2344c2948e1f15fa10c43d04181a22a060466042a995520aa40a4863b138222fa154c149080e0d840138149055218644db8a47137226cc2438fb514862d2a1b0c02702920aa424a841d09aa111c1b284070c3226dc4dc8a8109162de2154c619222a101c31f87ad055229cc66a42a98f0a18ec65a8afc829305243be894a82a314ac2d2905282931864154863f0f5642c43d98689004e05240a88361060a36f48128d85195a1de21b0c1490552054427885950c1a33cc30c863f0f5642c40fe90251b0d054627885950c320aa431f87ad0e06489c0138149093218ec236836d06c226cc184830505fa1bd44b7815109121dd21b0c36118e113c630c82a90c7e1eb40a4802712661df427849338ede44546e544f193661bd430c863f0f5a1dbc4b2897286c33a941b0446d8c1a33cc012436d898e13c423642a98efa0aa40138149093218644d986f506da26e4540848906ce18f43d687b3244e1a2410b8933137a3fc48a08a3d1b0924ce30c863d0f661c2c31d82f31d7a15b47308933098e) (q (ReplayFast.packedGroup 6 0x3be07782e30b2a060430c863d0f5a1cac035814905fe242c6334149804e05241b280ef0ebe186431e87ad244e43fc10b81511a3e348c46a863113ca34842ce8a4682a3186431e87ad01de0b8c2ca872b00d6242a0a4c0ef0ebe026417185950c1a060445b86190c7a1eac88c883f1a5a01ac31e87ad0e5616540a4890b0ea634720a4c3650c7a1eb43c292270b2a10dc10b85e50292348c6928e191e7a16120a4c43b0c7903be04c802705c6165430681810ebe22dc30c863d0f56446441f8d2d0f5a489c03582b102a243c43f5836500de180c30285f70a6214b452f8c1d0a8609640b881770f8e0a7c07781491871054630c863d0f5a0ac440d836500de149429687a10c3218f43d9870b02a2105c4288d4882a335bc6b681511ad1206e30c863d0f5a489c40d8851042e35842788d0490a334ec2488d30907f17f4010806f062244f46ab832123de2f3c2d647eb85fe1faa40dcd6f042e35223f5cc8d042e31d23e3c5950a622cb40518c1c8ebf0b8c384c9b501310b8e0c082d90e120bfc1858c651586121c171470980d629922dbc1ad004d0f4617f8ac685c7186492089e50c7a1ecc3da86890e3a0a4463282dd9aa618bc4a942918c3218f416e87b280d7026431d8c6d013218ec56d806b02e6009c33989b5046f00942db823680d7183404c858d1a5e15b40c0829105620c2c17f8d53158e01ac561429183020c2c92041818c320264306846503020a4426b82e30b2a43c431f87b30d120f445ce8ff117410f4630c81810132009c17181ad12de2f442788b8a85c7060430c82d905c62a04490892285c718640c082d905c6119453289e50c7a1ed438e87b30d120f4481589530c5e2a9a16cc1ab01310a4623281810132009c30c8291035a26d416c863d0f5a489c384863b173a2e445ca89e5042e25145cc47098c7a1eb4913872b0b2a18ec4618365121611b66ad8bac859f16544618f4f06ca30ac60e429188ca060430c82cf05c613dc4f28d550c5e005c31f87b30f6a3724344871d052221444a942e388ca18fc3d98a6505bb22f460f42cf835e009a0c0c0990c7631b42c68099004e183431d818103220094325877e830318ec04c8173119e15b431d809902e6163430681811a5e186431e87ad0f661ed4913870b0e3a0b3c2a685250bee0b746aa90530b36406c33542dd974e2e5c5c2836710350b3e30c863d0f6a1c743d591190f661c2c3d692270e56060423283651406206c6aa850d09ba3d343e38b548303119469e87b3183e3554385815082e716342364017802e2a8a086c8ef16920f2c31e4099821a026449a82cf05ba02640868dab11c205cc384819118360a9416782dd013215b40868adb04121634306863b199a060417191330f660c3438589db02a22762171c2e31a39060623b90f1035e04ac4ac818109b50b8e2b6858d0c1a350c6a38cfb03ea237c69a92590776247216ec09902e615b40868adb0b1a2384306863b17562e444678aff11be2e9423282dd07763e545d842cf82e6043404c8adb11c21c240c88c1b059e15b447082e3126d0b3e18682ce85c70a941714709821a02644a842cf82e6043404c8adb11c2285c384895081330264167875f09122ee23afc2cf021a02640b9856d15b60824470875f054a064460d830d0fd624ba3afc2cf0132251a167c099059e122459942cf813205cc506810d15b6238416787098322306c3af40998c322384086817315b61c2404c82d90c7a1eb439589630322025460d875f142a2c3c509475f854a15b4171c2090fd50b6631d88ce81330434384817315b602644b4892d0ada25d40fa861911c2119441f863d0f5a1ecc913870b0ebe0b644b3859b12fa0d9c880877912d9026608687090c3205cc56d858d11c2183441f863d0f5a489c04c8a1514260d9c171409982e6163430680990c96435224ccc210cd9026647081730e12043456d883f0ada082404c82a50322306c3f540998c3218f43d9870b0f5a489c23280af013205446cc409997422abc5c78be5204202640fa8bbf09323e4241fc4650ada122423e8a13170e2e040fa82dd171e44cc7d082d88e1f431c0c84709821a1c2430c81730ada2b6c10488e10e1e18f43da871d061a20fc289893a907f2524185830d107e255a4a4c2a503221a0c3f5470f8912121c4e34709835e238216ec7790b760b7411b867285bb308453b41738dc604340b982dd126a25241868b3508ca0c34549860d0b2a237c59d841707761c243878b408e1314b40378709166525264c78961130a251c306859511be262420b83bb12921c3c4c649498a5a01bc4c1870986ca122438442dd82e6043416e8935930e2cda16ec93502e60c3459e82dd166a121c32187ad0e562b9249ac1730c7626144c584870c860b7440087ad0b2a0a343958ab282e705cc186810d126a18644b8493582e6186431f87ad061a10243d9870b244e18344a4893513a20c2c82d894f139e165429688df00de270c4e6836514f925260b9861905fe0c2c186896f129125c64e5896f1eb520fe278883e92df18fc21dc7ad0e562bf21efc2ff134905ce30c863f0f661a242328b0312de05cc4f283df12e225d42e58ff1090e44242cd8a5112f90f7e23286190c7e2c0c4b7817313ca18fc086830f0c76233c553852d07be0d940378a9906ce3d421efc7b50e3a1eb4913872b0876) (ReplayFast.packedGroup 6 0x105431086c08e0f2f4c46d8bae8dd7072c52a438f815222020a8c495014a054216fc8d108c9029608e8861065244b416f80a5071e4182198c53713ed09462cb825109210246048808d04b5041e19880ce8147028c08346db86d60da465b46cd803200b41c58c148d4f02443ae463d88ea009a302cd8d1b1d17ee2fd855f890e3c1c786855e8bf7389c70a855e8b67173c2d9433f867e3b9a2e7c0331ce111d60d484748abf2d5c2438b50844f1bac113447591c211d42af84d50c1e173c3fa859721e217de29283d88abf157c464897f0bee243a2afc8c90abe23f42fbc6192052302a2e7c8c90fea44cc3d984750b2e1c3437185cf22661eb43b788c91cca073c3fa84750f0a19cc10d8ce3076e302c47c85f70d9a21fc01045f7861a23f22e7c6131192387c1b287f522661ecc23a85970e1a173c2fb897905fe26a22fbc4d50d9a17fc3cf8447027204ec19045cfa26623243d6876f181623e4487896a8b0b21c4186895510e1160e29b8f488abf25fc57b44f586d629f213ac03104e911d623a855f09e911d623a855f8abe0c342af83030922073c2c190bd0a5211922c1c619165d157e24881cf0b0625fc30c855e8b07258430c8491039e157e31f87ad0ede0b7616e853e8a1307d45ea4491846e238223ec54f0af510ee0d1815086ef2a7c187896c802f319400b41c9839217ea1a1c03117810cee3079000867310841bb414b8c9a43e4010864b19d2066c284827b06720d0c300814b0bea0cec17284970bbe158c2be4275805a1d22112c60f0449061e13a818686b70a946a2433f875a3b6211bc1a9046e11f2131c43b11d508de3fa863b006e08dc4368b110d4d08de19f803706b616142af8491192a34540ee82ff046e32641319115190912462c2835b067e160c2484585835a157a2c1c7e105fe326429c8c788abf0d6c19f8525861a0bfc4d6449186b60cfc01b8c9486b706a40d7833f092244cc3da871d0f661c1c3d6872b0ede0c3417f891713320d6c4cb449189220cfa27ac2ff09df0c344cc4491806e10ee17f830d13450cfe0d4833f07b325f41818b62867f0f6421d833f035a102a19fd1330f661a2419f84f508ca12442778464892344cc3d687850ede19cc0d2821b19c614945cb8b95146e1242292d06b07762e0a287c30312e913d619f847511fa14e448b44ef9fe21b8a19fc33f08fb00dc7a4433f8b220a94339819118360cfc59392450b5a13bc2d0820f15dd0cfe19f847592d20c0c5a7433f91fa0cfc605443b835200dc47543d987b2307a1fbc30b05fe2b521ecc3d907ee0c2c560843b061644cc3da871d0f661c1c3d6872b0ede11d4500835b13f111d618591330f5a1dbc17f81dd0a7e0da455f443b835a0c2c41d892b061644cc3d6876f03ba14fc186836912990fde89987ad0ede0f641fb82d908ea10ec50a4475a2661ed438e87b30e0e1eb4395876f08ea28741ad8a1288eb44cc3d6876f087739ac23243f7a2661ed438e87b30e0e1eb4395876f15360b645518a9906b71ea41ad43d9806e2a9401b8b5887670c2c1b1c30116c50d6e245850d06d241ac27084e307b238d41d942e383ba2aaa16ec36918150b660d687f4853f44f409b844e852318ec2bd420b84160a141a54037806e15b414f81ab081105de17f8c5908fa3d120b8c4f50ef215741ad4117899a0a4201bc037150902661bd8383115e1e2455e8b2d1a0d00de01b82d90c960a7c2c680990abe2b7c56d82dd0a9a180c302852f1206143c051817102ee045c01a42dd8c96157c56d83f70a1d03ae08f80ea8133026455442d9853e18ec012857c859f107424a8820853f0264470429189f6220a080c60302023fd2138c63d0f661a242e786e2820f135c00d8107033908de9238464830326dc01a8607073e11d20a8c41d092a18e408e905081df1ecc344815114c902660d7840a80d713ec4434061865218cc5c440378132183431d803700d6135c63680610b2a43c40d58b43180603bc17f8c07021b3b947f840ef821a1b6c59e406b806e026431d802705b201ac03080ef136a300c0c0858305fe244c5ff41818c961654306862f04e23d3c75b8c1d01460e1a077c03705b201ac5a18c030c762b5c32187b50e3a043417f851317f501ae16c8099004e183431d858d15b634bc03082370ce5018655880378132183431d806105b201ac2ca80ef09ae31b48788037047503be0778099004e01ac16c80610b2a186431d81810b92230c31f87ad244e1cac2e483650c7628c417f82cf142900de30c863f0f661a2401b41818b2a18340c090f1047605d40c841818c7600945368a8d1522298453d8d3f150500de0c082ff08ca28a44658036830328ec7f88a4082a3054417f830b1aa64234567415188ca42346aa414994b62c02077c70900d727d4030c6190132060407782d900c201ac0a48595116e18fc3d5911902a105261858c650902122c88a8af080d7018416c809901de01ac0c086190c7a1eac88c81490b2a22dc0a8c83f11ed052630c863d0f6a1c743d98689061629949208c6513ca0b741484061813203bc20f806101de026432682d900d6060447b86190c7a1ed438e87b30d120c2c53282ff159e2b2452189df0a1a3fc42cd84dd123e2b52077c1810c32026430682e30b2a1d7c45b80ef0c7e1eac88c883f1a5a0d8a077c2e301de165431d806b1185))))) (q (q (q (ReplayFast.packedGroup 6 0x410489e8f3b075e12fc89e8f3b08e6431c7c6843f207a017482086870d221a5c8bc86cf092e10bc08480df01c23f647fd8457047d125e25f904102d6142c78b812382463f6221fc4e7097e11cc0b58ca5092e28e421f852f080e42142bf452f80ba39a42d58e610819139e1aa80e501c6399c73481c0897f148c0b544b5a27a3cea04dd02d013640c2239c1ab02d5116e822826920610ed634380d114550e565058706821f17242ef85d32062411413491bc8023454c8bc83950022043a0b5c13502d50e1e1f38f8c84930f5420541c98762302a0b5c1c9207641040278f3b076205ac12488cf060a0c3465a81a9138a3e6c4e442498492395c1da4249a086395c12442a9809e3cea124d041039240ec09881231e763f641d8845505cd072602e82a9207a0e1c0e4904108b6410c229824888b707240b58387208225641dad0e1210d07261da83ed07d607221dac16b070e128c6fe8384870f04d422882a9207a41041c38f3b08160fbc1f08f8d050e40fa1c3c05d2195092617383af04910aa602e816b1cce39a43c183871472038c866852d19264224314895905510e1e0b5805d0f060d541c385931cce39a4861416b82d6102a174c7e3081109268658f3a82d739a409a816b207a09241744379a01a3cec2ef903106b7333417cc2450e950ba619c82d3083a43b2143c3af044d05ae09a8e6902d609261f68b2a84530ebc22b8227a19e1a1a0b5d04120760b4c66b841d074205ac09190431ff63f6422a87d30c4907863e885b28393399c734865881fb1a5434340c988c23f62061c6271f0e242433640bd88f6116a05dcca70106203a058c0450f1102066778020808b1944326806f07aa08e405892450102078c124854b049a1afc7f68c0d1c8a0edc87c80510d3e46bc2e388450b5a139c33f8403008a28b405e40818c0217f42fa85ff0b2a0a1c89e83ef04be0f8404040b18bfa33940378595017609741f780b08177194432685fd0bea01bc2ca854b182a030c05d825b181a177c11490f900a219fc2eb80cf233221142d3827b0b4215ac1e9855105f2328205dc54b0c9a192c03783d5047248bc3328051219200842e388450b4e17b433d917110520d440f580bb0b421ccc2c082268187030c326818d01920082061c0cd0b2a096c2ef805121b20c82037c1ab018606a403781c901fa15cc47440c389b2165430680930122104406185dc839306ac4e0841081fb029c26c854b041e03f43dc406f814e1364306803106f214bc0f0806f00a22b747f141bd899e41520ccc35b1945025e9228d5f0392221c52f809705d206640de8af303210d6e17f8be2858b18742cf865e850f18342a6864f0c1108162a58384837326440798c26832704ac237416f89e613442f885eb097e260433781930512033a060cfcf013902e630a88a280cf1294280402d9fae00b47e08fdb155900b65438fc11639003600f802d0066192c86582c5040a168403380210bda020419a86bf0b4e41dc0dc85cf2276003c11c85a70ca219fc0b7854b0ae61bb42e38d75018200341ad40678b42019c2e4864d0c960edc34f80c909ce177c2e980850b5a02e433f91e907a615440c390c90cf508162e4864d0c9649141048dff0d5608142d3854f07a600842d680cd050e02241db925923d219fc34f840700d214140c3867a858b007c86583211816007c865864b006200cc16285bf0b86157401085d715f2171c1d581110ced0b1600f90cb058a302c32583b50c9a17f42fa801f006200cc1db90f915f21a7c2b585c707561da433b42c5803e432c3268031006649143558dff040a169c2d682c507a60084066828723d20edc57c8b1324b219fc34f85c708e60f5403484031d5a05fc48684e6876b0ed401044238352009a210c60d0c963f8a0cdc19b194d0d3632486290af10cc61768060865b0c6c2aa42e797020bfc62d42cb893e108c47041c59cf60712107c1e503c600d2101c93300f107ee4ea832c836b0d3492c84b519e105e6034808b07f646da021c1b50086083c0fd41038662292c5b881d915c5028e836904904263d62009c63d0c6e004c16581a50c7a004c08182cb0a6e21cc23b86430f5a1dbc47880a304060d940bc420389ae113441686070406333a165c53703d208dc55441798a7e23440e78465046e0c140ee8a4c80270efc009853702f2163c59141799b02432c2ef81791d023f520bcc02119de029c0f482e68027108420e86070bfe163c26b860f0a6e0d64875801305962aec60a843f0fa205e440942cb8c1e18f42e982ca8ff70c1465846cb8d961fec6ac4851861a264241fc33500411e2630687889077301417f8b4690432ae41858b46903744547798c908d971fec36547f387c641c23f5c18d031e26823f0c0cd05551f1e00d897a88972aec22547898b2642da3afc27b221d16c62d88e01221d1d7681e840120851d4e298807589ae040c03a40eb8c721e2407580348a63165429881e30a99180e3018a5b15751bae0df86ea8e1318e4384449d899e12743f98abb06f6111a3a4c4cf0ee5150620f864d0c1e3f147f341018a8204021c0c37907021e222edc5db0aed1c360798a6e85c7077486d41db83b60b8c50341db83b6077c512470b937229c2384c2b9160d07fe0ff8dda84d709ac5b0830d13550a0e1418aad06022d82141c30b05051b06579825a8c43) (ReplayFast.packedGroup 6 0xb1c64f408f831e020c81680df1f4e03640b2808f1ff624140719039035a1fe2047c16501be3e9c047816d16123e34818804101a60272071c18f010640b406f8fa701b2241481c82890f49011e81e800b207e0d4c1fd8fd9002201e41ce80730d7a496c1e186c302c60cdc02680df1f4e0364034808b208a20342d485a500a2403402386790366038c7fd817d01da213c0b28a8a81db1afc19e903905ea0c7a071c069001640fc04580df1f4e03641a980470cf2063c92d86b7094a038c42780df1f4e011c19b91db02ca05b407a8f8d03aa0282071c1a9229901ce005903f207a3f64008835307f6013406f8fa701b201a40458815052608fc85982c320863fec81c8051201a011c03983c30e6219f40db887f205901ce04788b10016399c039407981be3e9c06c800b207e0d4c1fd8e670e3e1c8c92d855907862054149823f21660b0c8218ffb2072023c4588073901a12e466986670b7901367ec903d001640fc06f8fa71e7600ec03c8073009a352a039c07900e6037c7d38f3b007600447ec80d9001640fc81e835307f601a404583af2082044482280bf2086061414988030d7a1b140d9925b0e4e0f0c1ce880d0b5237ec06a80d120623e341258230817f399c73480c91dbe437a03cc0731e7600447ec800b207e40f41fd845108b2115c8219041031e146c03c839321be0e8428385c9094a196c08880b90d6e411408a873280f340f4005903f0742032425283ef0d6e3e3407e873080e720dc605401181be3e9c7ec80d9001640fc81e83fb07aa01e481d83d71f1a004441b80730192410a026c7230e4e156434d88e517dd004606f8fa701b2002c81f83fb009a306c3b2813f02ca3fec820817d0756115c3d880110d6101e67ec83d5207a01e47c680bf0969032628e840a817f002c81f82c90452410203ccfd907aa002c81f903d07f6037c7d38e671cd2431c0b681751ff605f405f9031227a3cec01d80d500f2410429182e880f30ebc22b807900221a4205fd0c700b2094c3bf40ad815a102c69680aa815b0fcc03d80ac8173177c2e9845a8167118c652409b88a23292049c6831f19014e3a08500803f15c4251400b803e002c7c683e70591002e00f813f0016114404a8085003e037c7d38f3b01a2024c0b38ffb00a60d7422f84630832410c7ec826101b206146fd84050d464112029cf3b08a2014c81d801f01be3e9c81e883704061a448a99179111202fc3ae8bef0191024e79d80d101be3e9c029903b0092007c2918093106e09241da40938016037c7d380532076012400f82c908be0f54821809d187a0cca005c053003e04fc005868f106d002e06f801f00a63e9c0058ffb02ce04fc79d903b00920ed41ea81228017021400f80df1f4e04b47ec80d90016410c0c2841904c21a3c81e875d08b2038c6fd40738526116436287271111014e0e0801f803e014c1c3401f803e3fe481d80df1f4e024c7fd80db00a63e3482080ab02ca1ec4358807324b212940a980b302fa1acc2488fd88127014c7c683e7012602ac00fc01f0799024e029816d1f19014e820809301be3e9c0298f3b01a203b481e83af0d0e02e47fd816703e2026c072903a8173014c79d904101da40f41d786870d2e1b3c34986c90d22454c1db842f2086037c7d384bb218a0e8481d8451086a0d3c7578399091e0dcc20180b881db0edc029842f20863cec82080df01da3fec25d851d21e60512076c0d101be3e9c0b381f102fe40ea029d04101be3e9c029835d227a40ec21a90ed07ca04a42288fd901da3fec43a87bb047d03b63fe835d21de1a3c0768cdf08dd014e06f8053207a41040948fd908ae037c7d380d9084a05a48218eaf21be100c2e9904482d31c7c19b81690f6110966bb85610c490f9606f8fa7208239a4733847307c240ec21a83e506ba43bc6e8868f084a12343f784970e7510be79d80d1085d125e06f8fa7208240ec21a8ef3080e15c42b688ff1f1e18f467c83b1092304a479d448d894a037c7d3846709763f647fd817d0b6911ce1ae90fb081a102c44788de81c70344071442fa07e10bc2058e671cd21fca217cf3b085e0d340a3442f8a16410406f8fa7007640ec1d8843500f21a4434b91530d9e1894246903d08a21a3a1a6cf3b069a40342e485df080e174c8188ccd208a035413480dd0d321be48de82991f1a08e471e434d9cce39a42a5834d0bb210bc32c434d8a96148c1a6857e887f0fac45c442f87d6102c267838486af04a47ec433381be3e9c228846306663f62154cf3b201a40c4666864483830f84164417f9ba21a3c06f83e1028e102c2b68e73070905ae04280df1f4e03640c28dfb04c2106204dc0df1f4e059c06d86910d2601cc8ed809b02a5048e06f8fa71ff6059c79d80d1207607c416490408137037c7d3816702fe40e443f885b0135014e81d835700a61e3a072c4a52189038e09f8f3a81c33d0c24840df824610fc81e8e671cd2037c01880e301ca070206fc0df207612fc82080e107620aa2070c16b01c22e6c7fd84bf208205ac28584550e021b142ac86d90d2e123421782a908e61a1c6cd8f8c887f037c25f904120760fd61d58c0a81bf05ac06f84c7087e40f41fa90c5207d10fe06f844508e6139c51c43f5855211cc06f83f51f1a12fc820816b050e114c28a90428213114c070c51d2085037e21f903d097e)) (q (ReplayFast.packedGroup 6 0x12f473e81a11b2a00c448383cc81a7034c27980d7134215da06bc865001e13cc7c3857501a7034c27984c701ae130425e81890bf207e206bc0d7130217e473e81ab1b2a00c437283cc81af02042e084c70c9a2b7c2798cc701a6009c57540d385b206b443280d3098e05bc2f040d3898e13cc06980d70fbe12f206bc5f9085a056c33740d389e6131c73e84c1085642e41e640bf99b600da05cc7150f5102de57684fd162900ae2b98024803300ac00c81e6816738b4232409b93da279c1dd89d2812f06e45a34081880e02dc04d80510b1a183404b8b6f0101025e05b8097016502de2b9809b02e63d0a04bcfaf079a26d464580968167183404d80510b1a020604090d4815b011456f40a18e3632a204dc573080e06ac0d78037137d025e290851d080e32f453a40938c1a0a6a047c24315122c7c0ec8bdc811b069c2ce80ce80fb2d140fa8a2480d311940468b5f00d22eb403c8bc7082e01f43068a9d0dc62aac2108595173a35446798bd11a9a190c3d6870305ee12ac855859b09ba1e745dd408d89ee2fb489987ad244e01f40348bad00f22e2c244846d06ce2e7403786e280f301f4306807917a22a7446f8595155501e60348bad090e01f403c80370a16299432187ad0f0a217c0f181e510321654232864d0c1a18ec37184cd157a43c41078bed078a2eec04684dd1b820edc7918f5317c209d443d8ba8811b01a45d6848711cd020e26585930c9a36ba03cc6e300f201f603e8bd1035e361a03ec069175a2f6403e836b045d01f60348bad090e159c5ec40698dc601a45ec808300fa2fb2041c4d70c962b7c532407da2661ed438e808300fa2f442408f9680d301a4041d115177501a60348b9d01060da411740838c2e387c232407d835e4202034c6e300fa01a45f6407d8dc6183c3258ceb09ed01e603784f680e743ac1c74069a2661eb43c2876f0c2611940348bd91cca0db40ed406980de2992032c59f1fe501366af81071d390126588910e808f192c56f81a90346081c576866d0ce217e46658d3707c632ac1d0403b854a164419488870c66357c0c780970d81007e504830b144d005630a80ef0c7d00460d487f48017005479d8011001640fc04580df1f4e011c81d801f08a2012482183fd00760ec482084630a463f6420880d9030a02e42ef8dfb01aa40c201dc0492086007c06f8fa7002a3cec008803b0666156434b8ec501aa148c52490308077007c023903b002a0044005903f01be3e9c8208da1086a0514234803b07aa0f5c7c6840b07aa1f2c0d580e119f100ee00f80df008e3e9c81d9041086a00540a281191c42002c81f804920860ff41a88f3b00760dbc38986d50e221a6c1e081eb0d0e12947fd82551f19012600f80150022037c233845f0289007e605801121da0d7c1d380472076005479d80df0762410429182c908221e7c00f40478022026c00a804708160d3420640479cd2399c00880491f1a329406f83d507da01347ec80b3008e1d3439d801506f101367348e67002201247c6800b207e035c82283ff009a02fc821404d802a3cec06880df1f4e00ec0c2816b17de3fec35e8167217501261f780590159005609f913d0029011e7798e73081500561ab904120760144806809301be3e9c06c8065086a002c81f83510092022c1eb804d06ea01a400a86790d021be435e83a51aee03e482181dd008d01a6005903f06a20f5c06f8fa7086a0124026837501b2075c0e980f90d621ae48bc86f91aee043c86f9042809b037c7d380d900ca10d4005903f06a2012404587190e261c5c37c91790cea0e946bb80f920860744023c10f21bd004600881291cce39a479d8047106e10fc7348e67009a3cec0238837207a0ebc820852300d23e340b284090bb2177c5918205055101a6291817507de0ba2023c0df1f4e00ec0268165008e002c81f903d06a601a40458e671cd2089c6a580b71f1a1c9c19b816d0d363fec03e8ec501b6035433c80f5206207443bf900d00ae094a026c0470022002c81f903d06a6037c7d381291e7604b401d9041050e0ebc7c68d4b016e431c39186c920761b3c69c843507aa038424740478022062c81e80df08a2011c026904108a6410c03981b10742141c6dd90e1073607ec61f818b0016037c7d380e90242039c00d8ffb1956059c0558f8c80e740f40268109208101360968010808f004409681a908a240f4008818b0016011c07480e7009a1334261404da082114c82184510741011e008818b08a2011c81e904108a6410c0d58f3b075e013417080731f1a0234283832f15a501ce008818b001640fc81e835307f61a1c1d085070d2221fc25286690e2220341e3404da07a41042299043008e3cec1d780df1f4e00ec0b284510022062c0268f8d076a0e8428383d5099a2fa42078d5f15a5013681e904108a6410c228800b02da145c26183a0808f04a4008d03d1fb201340088457027e4102008c01101be3e9c7ec80d9001640fc81e835307f601a404580730d7a496c8ed86b7078612940239043094e3fec03c816502da3e34020809d01a6028433c9031047206cc10e8231205901e60c4914c808f40f4005903f06a60fec7ec801100f20e7403986bd24b60f0c29586b7094a1b0c0b191db22b6153c0c78047010640b4047884f045640e407187a31ff5038e19e859b001640fc254831d0c46) (q (ReplayFast.packedGroup 6 0x21c0458143115222cc2c681838102035c257889d1a5e3c8207fc0ff026e050e17f819e826f205c185883881ff3c842ca8703010e022c21e89b501fe0bfc44b84b1113903fe043808b036102163d687030e56042405e80870116050c23a8085047203fc39b813702723c840c1843d136a0bfc0d841378f5a02f423a8705026e21f448c88a10297021c0448ce0826f02143d68705026e021c044883510ce338441c4137831e1eb207fc785011602246c88589200e359c2f285e710ae166c09b80bd08ea1c0c382808701160224317891f0cda137418884b305f6227441c88a1136a3c7a042c0bd08ea1eb40d98085104a0c0445040858f0a02240458d91010a052c4178811084203fa0a5c30f06161f3c2108866810b052c395808b010a0c2c1ed884283672c8441341b1908e12c4426414382121eb40a181a78f0a33b40a4414b902e0bfc40841438296050a0cfc3011021050e3d6814308c9052e3d6813905fe1bbc3f6818f102e07640a5418f85fe1cac0c1818b861a1f520c1c06f1a06224a0a1c7850286359c2cd8861026d054617f88b2829702140448246828702f404580891d8102f605e81428293295c45241438f1620f409dc2fd107104e645082ff10a504de09b88b28213222c17f883c817b02f408484a102b503fe18687cc817b03fc0748109017a213417f889c817b056c24f881d017a0bfc09d40bd82721d54397874310962104423841b09be3efc05e8848827704e43aa872f0e86225c44c8891082e137c7df80bd114215bc42b4139810e022c25890ab11b9047e697811e826f0bfc433411f86061f3a07fc0ff0213218c17f88ac81ff182c07f83dd1a5e3c6a07fc5870c1634bc78f40fd96ce0bf45a740db85fe0c14621407981fa0c1c03c8237047214dc0f44079861608e400b807906022d54270861322562d3203cc30b01b60efc03c823d08c9036e11c801704e6121c06d40fd87660c1c23a830b10c2166c232852901fa190c28f87ad0f0a090207ec4770286029617580a481df067c06740eb864a0c9a062c4cb0bc1030e1aa8fc881270a5c1d14029924e18c4325801b083a183c014849302b6358c03086570b7a102432580c30ae6318c12c40619ac62b7c2b2402980c2006c88a8029004d018688a826a80531254318864b003610743078d630b7a031487880eb04ba39fc0df8029020a03fc0f082bb00c2024c2a140298c1e18c4325841d037e298c02f8be70a8a0cec15d8029068d03ae24a864b1ac6060c40d8a62818b18c4325801b083a183c32b85950ba22f9c22340618c1e00d415d8b2d1d9101661f4825c803b495c12f401b80360244030841d0c8212546c5801d073e0164325864d0ca2052c0658ce9088e45641f7838880b319041cf8639083a183c0df87d110460c64167401d8c82183c3cc83a30ca23ae200dc01d0036125488a811d00c218e420e860f1b42111c08286570ca21dd452a80fd0396186a00ec01b0c8212540488061083a0074765876106aa1dcc30d80350746195c11280590f26216c12f401b892a047420e8597086221a41bf877500c218e420e844308e238441aa83a30036052c06582590502327200dc41d0c1e006c299409180c2024442e811d092a1d62048c4950ca217f452d80450c9a192c2ca8061083a183c68684471d4a00840628a3305ae0b54708814b19d202448ac81830342052411681e303990316865832080c30adc0628749056e03140758061018a180459190dd15a6362a030c0c505d6018407788c7087503be06282b701d7195c3b940c58c02031445780eb038a03bc2ca88f70122202c0a840ef81d6071443680ef0afd03ae300860f1ce6133c32c8adf0b2206bc15c86010c72107430781e1018d00c60ad88e0803700c400d8029005e18e430d80eb21fa1f1c08f810908520ae40178e4d031d047e00d8029005e062c0228b1881d700bc01480310c36006c31c81cf01d6042609b813b0386047c31c8da708520ae4018801b005e1f1c1a1909b02121f22075c0eb0271063e0498da48273047c38486392466369a075c2b9005e00a4018842900360ab409c860d0642024c075418b8c1a0e042a2882a831301bc47041819bde37c432c417f9f263c2c1098f9882b70bc40ad41098212052c4d980ca82270e141c58059022505f68398b5a80fb01f45f04175863603da055c41d04423682054c0a9075202aa0b9c2ff18f905be158862322321ba47cf82d10aae104c085826e82d7416483d8213027a3da20b4c3ed0811059e18683de82c70f3436b415b8b8a1922006c00d0195054e0a181af028606ac4704007860a001a039c339057e0df42c9810519ae01ca0a2c37706161f720a1c1430352245c24086d282871fec5da412984fa1d7a061c5d5221e09ec06141239cca1192090c4d5051d04560af866105cd04462698ade821f01a45f5410986ba46e43ad41078c6a060207ec427137903e60a1829e81eb193400682a681df0bb435440ed9c6630d2074c0e101cf0bfc06b40e181c23c3a071c2fd01ad03860d4891681bf18343f840db8c862974748827281af2d5c06b81a9123502b626a80ac81b32d5c06bc3051895034e419820a801f264c0698345001e1df2069c0d301b2035c007c865001d036627984c7130217e425e8e7d080e06ac3ef40d781a6219427984c70cde19c42fc85eb0b76) (ReplayFast.packedGroup 6 0x24f44cf408d814a1eb43818cf51136229c44f88950fae1b1c18484dd09ca223444388b4800b14b405f81e30032073c03a8637014a1eb437d8603011a192c300864d000a029417f81530f661b7c04c821903e6029417f87ab061a26744cf845d1359026618689308033135c31d80991aea14b405f8075014a0bfc3d986890032152c3a9408d8a5a183431b8c5f011a182200cc0191baa22aa04cc0750ada029429680bf05fe18dc3d590b10132164c2a080ec813301d405287ad0df614b405f81cf0c6e047c26b8d070132023208fc0a500ea14b405f854905fe15b43d590b101db0c2c0768ac5159e2b44162843d183d023630382af1d12113203ac56d00d2023403a811f177e2e3c5bd8a290906413208fc4650ada01a41e580a4811b047c0d785c908122ed407080750a5a023405287b50e3a33d40be8a5b14a601bc0228ce7079205c20bec08d176a038403a852d017e18dc05287b50e3a15040b8cbcb0a1901d605287b30d1201d4430853b0b36172c0344075823e192c296808d017e02943d98689060e05c403a88e082e32a5c54789f280eb078c73d8c5f00e905b60c48aa8811b023431d8959014a1ed438e81678a2603820a8ca0f151e2d2a0a2c0e114162574052411f8ada01a2046c0a50f5a489c040808d023e0c4457f814500d211946ee816c828b023408f8aff0622183426885930cb20204034804508ca37740a8411f811a059c60f811f02ce00dc0a2860d0a92237a0a2c08100d202943d590b102fa05c40a281ad200905f67d981ad0b09059e08f808100d2023405287ab21621eb4913816702da05f45c98171172905f605287ad244e023408f816702da020403487ab216205f45d18bb315fe1dc4173417d82e232ec5d24171858a11920b6cbbf17622e848108b8e82cf131c37a411f823e05563268788823f0204034808d023e02c40a8815509ca2a8450d8301179a2d743c44155810201a450c8a9f06022f3463f415186c62aba08fcaff010201a4046860d014a1eb4381811f177e28a451190a9076e40ac0108155155d047e0408069014a1eac8588ff708c90236372808100d202943d98689023e411c2cd85cd051a3ca426e8465001e192c3d68703006e054447080190119054608881ad1a563ecc4948fa8823f192c19488e102222aa2052c11f014a0544493801b226644544af4151814a006c00b86430916029400d8a5c814b190c0a880a50bf50366712848701b105460b3817102a1059e052863f0c2a18120b1c48b20c505860f28ce5006d05460a880a5835e190c23b91330c76029467d4151a26607f20a6c16d109d01ae0358186829701ac0e3400180d600020a4c06b0645050e0358720817b02f475d413b8a621afa09cc55b0e7e23ea09bc939061a286a024c0490b761fac0674109819e2bd42c8864b0c1616ec887828109d2096a049c64b20fe024c0cb40ff8ba603247c340ed86160f4206fcb6d209a3ecc2438481174a00a45d940d397060bfc62e40bd81f637ba057c62713e1025e17f8a66810b189c141402389960ef200fc633003e18bc2a1834903462bb433880cf010a008c26580c88117189c13540878e1a289a011c6330c5e17ac2fc864b0cb2326c261888f0066008a042c633003e068c317854315da19c406781a90692003c2f585f9029a12dc64d8161005e008e10482350515007e31786330a8617ac2fc834b003e008c04382a3010a132c0da8ad308321312043c023003e18bc31980d300160d2c04380df0021022689d8b1902c5021e007828d0c4e18cc3178611099213340438089184609c2044c0ed185a025c6138de908f2151a043c28d099a18bc04381f502ce18bc26686330a1e05f2043c4cd0992003c313823b100e20041354023803e18bc31980d30016189c2f5864b004606a404386590996022403f90d6811302bc0f48237033200b40fa89411f15021e317834b0c4e176a042c64b0546088c5698670804718cc313883b08ea2cfc17f8bfc803f06bc00f834b09ba19c431786330a86068c535401f8c4e0214011801f0c5e18cc31380d30016008c0428087011207d441040238c5e18cc04280870a6a18bc31980d3010a021c044808b001607d4011408b8c6618bc04280870a6a03843178633010a021c29a86628113189c31781990112005c49e8bc2811318bc3138199162e24f47ef408781a6021c582830b176d021e005808713fa0c2c50c408783ea2ad41858b38810b01fc313862f0af901ae0358305027601ae05e80850c7e02f40358109010e022c04485e30c32184c09b8835109a219c43088870b36137407f8464826f02f430c82ff10d60bfc08480bd0c26178c035808701160224459889d114a2184443859b09ba03fe3ab84b280d702f403580ff0c3220d417f886a80d702f4042913300d604dc433406b817a02140358108826f02f4042913302a101ae035811f82a6190a07fc0850c7e02f2042c109010a03fc3d681a7027103fe30687ad0e06021c04580ff023e22a42c6808101ae20e409b803b031622ca08fc7ad05fe03fc3068785017a18ec0458089021e020408f88610a76166c0a488570a56162a08fc7ad05fe03841ee8703010e022c43384af023e213207fc7030e0a03fc0a1818305fe20d40a58866830716543068087011622a40c188b2831712bc44e8d2f0315050e07f860d0e06)))) (q (q (ReplayFast.packedGroup 6 0x2147558c0b01ce183430783b1075e3b74774838507de1d3491983d51bb2396c06c82f880b7302c30685eb0c16183c2f8810b02823be423783b101f62562000c0e700020214749860d0c1e04b475d8c0b07620ebc7598eb5070a1d341ea80af24660d6c72540278c16183c06f400b81aa01da000c02701ce1ffc75f8451010a382474981850ba63b0c134840500c6021474980d502861a440a485590caa194c06e8bef0002392c0c0805b001503ee20383851db9009e07387ff0c16183c01389590ffe039c013860b0c1e128c75d4027835e18343078407070a302c2f585f30c163acc1d689b11d6a1ab4172802681cf36b40738d8301fa36a422a80db81f6036c6bf40fd8282365a077d1b308fa0e72073c12b1b2d037e07d845112b1036e0998d9681b3036406d8d890426390206dc215124903660428d931c8e0844731405f810a183432981bb00bd034e0928d9681a302146c983b11d35000e6f2804300050316605860f016e429a025c08501aa03446e1403d807a367c0258d8880bf07b40f4401d80be0214306860f0ca607a42e78c3b071a0fbc00e40af9d660fbc6e3403d807e00f4728405b80b6093a050c60d0c16056431e86ca810b183430590e480bb01743c14041810a006402380a100823892050c0a1012f007c04540418142022c037803703c607942ca860d012e011c003864b11c6010455e8b2d1b0e02bc0a2811d022e13ec08340418142022c03780a5008e025c02087b30d12361c0568d0f015e037c54784651a9e2d92057c0a505fe1ed438e804101b2144a050c08b012e011c05780a0816f12240b140a19c4a361c2af80a0815f022c02380970f6e03a46898e250a7202b2050c0a50f661a247128d13145e02840e78db7015b036c07e40a1814a1eb43b781231cca48e204bc0850116025c31d864b09a62b7c2bf4097810a00640458d5f010223c40d0408b808e2aa2042c04711c1001e3198019000e18bc313857a8033011c01340078032189c0038081021e2ca43138081021e192c08880ae8033006437280068033006400386270c9602142328b2502223b1a042c627000e003c00c8631189218bc0cc86330c2202145a38bc9173e27ac51340858a56003c062864b157204444284019800e003c3138631189218bc0cc86330c220c2c5a38bc908ca14ac3728b9f0776087c5b040078c66001c00c8026800f189c0038baf0116043c0428097003e2f6a04bc627144e18cc31781990c622ef45a381391719022e313862f0b9215f2003c0e70c4e0a0c0458097016e02b400389b50c4e1b44313862f033218c453f80a10e52034a050c6271e2a0bfc05040c585621ce43d087870ef61fa482d88d8816f189c141809700de022a056c6271e11025e04b86270f21025e05680970c4e18bc0cc87e5016e105478440b78c4e18c453f40ad8c4e18cc41d40978c4e28fa003c6310c4e025c3188627072a00640034097812e0e52023c1af0033011c00880190821028e2e98050808f06a40234099918a1f44128877481131ad40894047808e0a4431d853b0afd0146588866c809b11d40d48262808f11d413140458992107c04440419e0e0382015c5d30099008e04c8a10803f007c03788e1003315cc05b8019008a047a00cc5d3016e0144023824d03ca02b4298856d1c8600640158573010203a401182a510da16543068659018a01fc09590c9034605040998965089645344428c87014633ec5118943161605ac1ff804109be129c7988fd11ffe0004801404182fe3f2c7b3907920ae01040a540a3814624fc09b84e121ce1d8c8588fbb1441028e07784e10276028c32e816a8277122c2428d3281df14443b387af215e09aa062c0470502455405bc0ad0102165430681910a9a17f4274840a815b0064015854b0e1d011e00c82a50b2a19cc12d802b1e861654152825b0c1a011427440238c9a1834011801f8102102a00cc86d0032011c630801f016e19b2023c0c5003321b407780810c1a326c2ca864b1646011c056801902da45540c890c7027503be07780810032183464d82a50b2a136c1f583f10a6225ca077c081003221b407740c58656183464d81a5136a03140b0816d854a29a433941618d7e455456d411f854a192c3269259004a00847a1915881db05cc5db409996d62cc2046caa90ba6218203ac58d087a1fd200cc0cd065616ec825400580ea00140bb807505fe01d400c808d000a02943da806f061605b42b48273158a108460f86bb035a035a046c01900ea0bfc04683050352310a046c075014a1eb417f8019000a14b431b9227060a02642b6808c813302943d6922705fe03b430687b50e3a0264300811f04e631bc7128595228234b42cd80d710c214342718c78823f0c2c30681612042047c52e41618c1a2b1408fc5950a2634b406b40ed8bc6185c637876b05cd026618582ff01da31bc30b809881db02943d6803705fe489c07681a9188103b6306902106ce226c562843702c2078c40f83ce813302943d986891c4a45042cd886118f23fc4639408d98ea3204810822e8033001403a80a50f5a489c04682ff09de24444428367003102360028075014a1eb491387b505fe1fd4022830d11e6244444286d30fae1e2421c80d70d7630fc3a740199222221488086d2800b00643fa807505fe00640468005099e132406b830d0da6) (ReplayFast.packedGroup 6 0x10c2064001800229ca02dc0010125015e00086ea80ab000414b405380023b42028c00104ad01360008d2e809700042f440438002083201fc00106b100f60008c8880730004675402d8002072a00fc0010fc500260048423005a007c4d78072803f00b40048423026a0afa00bc0010cb100262118017005a007c00487f4803f007c204402581e20b0200bc02d006e009400b80bf19ea040200bc02d006e00940378c0b0b6e005a013cc1f14ca3fa46b84017816e190c13987b50e3a35ac00b4025805a00dc01383b90049009e0168037181600e4244801f0c76164c46183650032009c32187ad244e085c00187b50e3a00f4371803f061a059a01fc6430f661a242e5859f0a4a25f201ec155006d00e6605802d006e00e405b80b112a100e600f863b007227740874039805a302c00c802700ca27845d8402788ca006401b830d13de0c2c4ad80b1004e27a2012ca85003f00b400f802d0c7600e40208024807300b401c863b00ea009601287f48073007c016c63d009a344a015c0e1090a10da001c02b000626ea015c2fd060a2d52001c1a90005009e309863f0f6a1c742458512803b00043ed400b86d6302a004c1e503c616545938e5f0939000e00182ff1db5000e4cf830d16a90006001813d0001000e60580030002002475a83ab227a3aca004c0010012304487640098002000c23b8451026202f2001c001027a000409f8eba8003000c28e80008007102c0048c0b001617ac23b860f0c1625642f88001075e00ac23880270762021400e8df51bd60fbc866874d2466153c00180d8803b0024605800b00020ebc01583b10bd611dc307860b12b217c423888cf06161fdc00e909b02663aca015c0270c1e182c4ac84671bee049475a400b80121ffc0058d830056101c01380d31afd00ae0058d830012302c000860d0c16183c1c28d9f075623b46d1846702a5002e0048c0b0ffe1834305860f0216002c6cf802b12b2101c0a988ec8057114406d8008803b021432980551c51002e00484770ffe18342f5860b0c1e17c41c2840712b2009c238805d1afd00260048d97001205046d44009810a1834307800b001200747538ed9070a35cc1aa90cd07aa375c35a80af05f2396200ec0010a3200b2004c00b00020214305860f00123a9c22f85190945002600580010ffe183400e83d5080e00b40048dd107ce153c2b18dd71cee084c0218e5903d208e43a540098002002c3ff801d080e00b401584671c3611442e98efd04d20f5406a860d0c163bbc1a8857b07fe00043ff85c90a9e158c43c8e770b020024745819b1d9900ae3ff85d30002101c016860f0c1a194c32a86cd0bd617c4347802b00a500b6305860f08be128a005c00b003b0324000400b9816007401f800b075a050475a400b981600fc307860d0ca6195436680010ffe02143058e9b1daa146406a85d309463b84228846104d2100c70788cd1c620654005821504263944736827f00bd002e0428e9b0ffe174c770826907aa00042e4802d007a39440058795067a05346e6402d810a3a6c3ff85d31dc209a406a80010b92183c0168dcd00ae29e411c80a7053225dc37b8df50d2a07da016c3d50caa183432980950e960fe411c84ed0976055c51e401d87aa0214306860f005a3a7c1f78dcf003a1d2c11c824503de394a00ec0851d3e085400e8e52805b1ffc20387ff0002182c307860d0ca6195436687c700a2128c2f785eb0ba600b45ef84ff050a36c2016c7ff0ba60fbc02583e10002182c30784a308c2114430687c709ba00e42828ce9016a03340bd805b00c60214306860b0ca6007412f823304ce00b44188f63011d018e1a983fb0c1a182c077817880b702147518ef51c2e38dc1348403119900e61f7804b07c2182c30784a308a218343e3865507aa02142f884a50dae059402d8ea31ba600e404e86a10d2a037400e8e5480b7183430583fb06a61adc077873080a30f5400087ff010a19542f585f11d4e101c1f083ef01aa3bbc6eb803900a2014c2388e99094a1b5c35b8165018101463ff85d30bd600ae028802b11ad00063ff86550c1a17ac305860f0be2039c605805b00ee0004235803f06ca0e141f083ef07aa101c25e89591dce3bbc6eb840106a6174c33580a10d96056403c80a50e7a1eb434e876f0e2223441e1403f867e0ec41d78ed48003034403b8c0b0002039c3ff86550c1a182c30785f1007e101c1c28063076201ac356868f026606ac73684bd1dae054c6fa809b0426021a035c5eb0be2064a031c5eb0be2064c306860f070a3b6435682011ced00fe068807700b6302c00080e70ffe195430685eb0c1e17c403685d3007e19ac1ae84bd00c63b6403586ad0d9639dc1b582130e1501ae06887ff01ce01dc03685d30002016c01f860d0c162912031cc0b0bd6182c30785f107622564013806308dd00fe60585c90bd617c487683a308de153c2b1803f0762009c031c1251be900fe06a80630c163b6473b8efd007e01ac76682d705e60cf4132406d81a201dc3ff85c9010a1954306860f0ca60e141f790cd06aa32941ea86cd053a1ad404480af01b203146eb879504c201b206cce59004e378a068c0771816039c3ff80850c1a183c75383af01a23a7c1c283550e9a1d1c2038089018902be2b180d880ef0504000405b8002039c3ff805b1c3a01dc0978ef880ef)) (q (ReplayFast.packedGroup 6 0x64478804900260064573864b0072302c00e86db0b2201340018e25082e001c0028001003e2dcc5b380b90055007e00f910104da278a00fc7450dfe0bfc6278127188500762b98d128033000455484330661004e000808d000200ec4704001801e004c00280010ba6140a009c00f0c4e001c24d805b002615cc03a8aa8802b11c402a83a28027003c31384330145000600080050815003e0458086800f001c2b8808a800f15c404340058c96007402e8005004e001c185802e800f0174325808b00860102002c00f0006017400983bb003200dc03b8007006619ac26e84ab0eaa1cb404080050ea2399400a801e80670174007800300260eec04080050b3616e48338033011100560ee8014806f01740098081000a1de4023859b10110066007800300ba020400280190b3616e404480130776419c019c7870e5a1ea4605401980ba24542c88045122a164424c8861122a16440408c0b00ba18bc0448611001e000c00980050a52249c3d4876d0de639740428033188a106c1598018806700cc17f8036808f004c0e78c0b0a6e003c3bc89270006166c0258407008e216401381df005d012e60587790b36249c00985370b22012c0238f1d04364242045c1a900f10016002879a811300140cc4087800a3152042c0050f19020e002828280f300141354077800a3122023c00511d901160028aea808300144df4037800a320a019c005177900be0028afa804f00145cf401f800a2eba00cc005180900560028a6e802700140594009883e000a002c019004e011c00980150a5a02fc0048005012218dc2a080e90006307c9188c0a802b011c00980150dce011c00a801f005d00560098047006e18ec63680030012004c023802701d2006449e803305fe0c2c0208091002a2b32020c0ed1902340464240378082011c00986e70082004c0228083006d0116023801301060112020c0410006002405287b50e3a011c01380130fea02440a98dbf01d100260048047804e011c17f80d709e2302a023c02701c23b8c01388be806702943d986890c76043c23285cb1fe24172013c0270066010600c85f68067009c00c81ad03f900be00c8c1e804f06bc4708013010206b46c381ad021a1b8200fc01f0106004a00fc4c90c9a004c56f8013006e44cc3d98689003218ec00f8c6d0a82002431b8026803f004c02280368027007c0098262803f06a400f4019803202943d98689008e00bc01982fd060a05446c3402f812e00ba019c041011600a40238019005e00146c38019014a1ecc3448047068200cc17f908d16e500ce8468c4e805f011c00fcd130027007c0e7802f0dc218f405287ad0ede004c8358c0a803f18f405287ad0ede0b74009c03308ea02943d6876f002608dc0e78e65003d00ce00980ac805f004c11b401f94ae31a2009cc0b003e18f405287ad005e004c01982ff18fe445403b8c7306d6315a019c0330026269c00f4013803e0c3431e80a50f5a1e1429480130ede39940e788d106ca275c60588f9005e01e44cd801b133901e617f801e805f007c31e80a50f5a1e143b780130066021c017852911a239941828365039e275c17f89ad008e2652017c01f0c7a02943d680790c7a02943d69227181623ec017801f01e20212043c63d014a1eb49138c0b11f600bc00f876f010e03c413c808585fe31cc03b80851201021e019863d014a1eb49138c0b11f6185c017801f0f661a243c2876f0026053c17f807706da3fc44d481a5121d00ce186801e805f007c17f801f0c7a02943d6802f01e2053c0ee80130112006c51a8087005e03c431e801f014a1eb4294814f00061eac30b841b0065021e00f863d014a1eb401780f100ee053a017c63d014a1eb400f876f005e0774047801f005e0774044879f147614a400f81dd0c7a004c00d8a350826007c31e80a50f56185c019c2bd0d0900be009863d014a1eb400f8089005e1dbc043402f89aa165c05380330d5e06747fe802f06ca1a940e78c568067029c26a876f0b2e03c40a781cf0d4a00cc7fe836511a201da047c36511a228ea044c63d014a1eb49138c0b000613d400f87850ede004c0208c7318f2184c1b6890e810f3994464408586ca315a03cc14f05fe01de0ee8a3a80d31f44063401f8c7a02943d687850ede004c23281230a5223440e7836513ae01dc03c80690ce6064410d8ce3076e0fc400f80eb004101a603c863d08ca004c2cb80691b6a011c052846500261eb43b788d106ca048c0e787850a52275c1ec40798c7a02943d6876f0246073c3c28465002614a4468836513ae238203bc0130a6e0262009c013164216bc009caa908ea02943d6876f008e14dc732808f155211d405287ad0ede39940e78583046e004c2038078802701dc0018aa908ea02943d6876f1cca160c3d590b10e06011c29b8acb0606110404280e905fe23d474389f31f120bd400984ad05c502162c18aa908ea02943d6876f1cca073c203823680ef160c5548475014a1eb43b78e65039e08dc2c7804d0fe901d6478810901fd01ce23d8c0a80db163c00b406b803e05a400b406587d60fb400b40638ae2102202ec4a100b9017e67b894a80bb01740ad8aa880bb01743bc8f87001e0e8202ec5d300ba147466388050fa215bc2e0405d80ba04a4250815b246d017625086a7140a003c313864b100a13e405d803114b2) (q (ReplayFast.packedGroup 6 0xc292401b80260ac401c4013802600ea00bc76f10a9004e009801f00420292009c01701c201740094017802e029c28584108027006c03b80130046196c00b80a7003a2d12011c02503ea008a00bc0130a9e005c2bc800117ba009403b8b3f0082008e18b8ef7059a1f142f38276803f005c04b401d80661a2a00bc0170a6e00360068578802f000400b801b9c26004a00bc077000a014c009800700a23bdc3e187c50ede1cd41cb8bab00160b7a009c005002e017c009801900ba0384005802b0051005e00280130002003c031805d01c201dc00c8021005601a404e802300da005c81b401380b6004c0538061004201a4031804702ea006a009c00500be004c02d801908ca002c468876f0f2e00744378062803b11940038069010a007a001c01d0005007e002805f00c2006400588d10eda1ba429490530035004e02d801f004e01a403b80070026018a013c05f00c2009403b8057072e1e04346832d008d007e0538063004201a400bc5c9001217242a78077002d006e03b80568027001401d801b052a015c30f80190042004c005803303fe119200bc03b003600cc00b8be1168a01f45af8025056a0b3200bc295002d006e5f6829500b5005e03080690d1603dc02b4013943e0a5402f4005800a0004004c05d0821001603b8035000a01242858009004e006c0728013002d002600d80490a160074035400580fe006c024850b00e20014223844f0bfe181c004804f00ce007c04c802f09be3d9c84e8037007e428a00fc03f003d01260248059013501260388005001e01fc00d8049088e113c2ff8607007e0152024c059004e003c00d807100920f4c00b4059835600b202ac04f003d014e0038025014901461b08056802b0c1400a40258b4a009403b854f0dba020a012c0250b4a1192012c30500a200943f2803a804b003c02885370b46104c02a8019000a006c03a844708360d9400e8855004a0254029808a80ab01442d2841500ea01fc007852700ca05bc3b680550a7a0162032c1f500b10156002800b003100e6005852700e61882012c76d0eee1f6437e8025007101462d18305012e029c021c2ff0085012607c8050807b01e4028400f80aa0142006c007082201440068133035606f486380a0801b001c2068051000e437c007855d0102027c049807b007a01c40068016801f014400390df00aa2b84028813d001e01940288133025600f400390df027a008402a808708220174038801f014601240488033011203cc55b4087800e06ac208400f80a2015433b800f0b8e0fd42eb4077807a0142036c0010152021a001c00300a5014603b840b011e00b426c805100d9023e03b841080a304fc028407780ee014603f805080db0c84036403380661c9402d40498112002c047401585fe0122008c01119f9003e0088015001d017602e800e815304a400740238022008a053c573001d029600886048027004400940a380220452050c00f00220b2a04ec5b1001d026e0088312813300440af40978022344a04ac0111b0d024e0088aa8812300441b8408f80221bc2046c01111a5022e00881028113004418a408780220aaa042c01116e9020e0088c1281033e1c007407f8b8a003a03cd1e7001d01de250800e80eb00444f1407180220cd2034c01116e5018e0088b7680c30044508405f80222dc202dc01116f501660088a4c80af004459840558c8e003a028c649001d01360088ae280970044574404980222fc2023c011169501160088c4c8087004462940418a122cfa01ec2ef001d00ee0088d0e806b127c007403380222b6483a40318022293a016c01111c100667128011801e0bc4007815b0352004409f83211cf20a9403f80191182063415080ce805336cc27540278bb205a2010c56f001d007e00f80211eae072484b402187ea00dc7ac401fa12a3d5401990928037135c018800e802b17f42b88629028e00848b391710ad5001688a807900361f9c00f841d09261ef400a8ef31b423b2c31580270156046c0ae8579000239cc86680e5000a3b4a013c49300363bcc73980628037124c0ad801b005200d401384cf00c20cd40064027806a041420e8cf7002a18ac249801b004e164414781210d5223c4328844500ae0494167805508e1009e20e84930082009c01d82da804f124c20e8cf70c56010c23787c1083a18ac249804308de056c00a8035008201a41cf861b020a00a467b801b066a032c01e802d008a009c002801f1e463fac2cb8058808b03343f080a900a10016013801f0009010e249803a808300542bc4029883a18ac2498d27024a11c4014864b002a000402080c30b322caa020c0010926017420e82d3081100562b7841d0c56124c00a8feb00e20dec586803b824a395a01ac49302b6107402f4015883a33dc3d3862b0926056c32b8651002a0e0c1bd854b088a02ac08c894b0eea015c01a4015892618ac3548651083a006c53181250029006e316801b010500e6004801f089100de1d68c0a80670ebc605402f88fe302a015c4851815009e252850480071334001401f8992000a00ec64d000500663df808a8027192c41f40058a0e21dc28240018002001419e8aa900020cf40098ae71c4900160078c0b0ae6000419e8013000e00642c88dc50006105c0028d130c0a0dac45d8fbe800b0014071800080333064000c00f0ae6) (ReplayFast.packedGroup 3 0xc01080010149000e00983050026000c0028007008500160008010800717240064001800a0004001801305fe0112000c077000200b4037800915be00f407a4009800200b403780a709a61022002c305002500060028001001100160028c1e800300140018013014e000464a400593ea001403b8ab0800b004c185801300060014161865b0119001601282b103ea342c07b830b009a029c0254003800a0064009800300ee0052001c0130036002c2a785370af2000c00b80250c460ac4293877b0f86154c77b839100ea27fc03f800f082636742354003800200c43f2841707ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34917 : (runProg 6 (evenMask 217) (s34917,get4 s34917 0) p34917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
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
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h80 h84 h90 h93 h100 h103 h104 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s34917 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4170 u84 84),Z7346,(R u1 Z5 1)⟩,⟨Z956,(R Z5066 u84 84),Z956,Z956⟩,⟨(R u7 Z1995 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2960 121),Z6184,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4356 u117 117),(R Z7741 u28 28),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u71 Z1169 71),(R Z5172 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2248,(R Z5556 u93 93),Z2248,Z2248⟩,⟨Z3323,(R Z6456 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z473,Z4620,Z473,Z473⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5275,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2448 u103 103),(R Z5678 u100 100),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3575,Z6708,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z720 7),Z4953,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,(R (R Z5354 u90 90) u100 100),Z1757,Z1757⟩,⟨Z2735,Z5960,Z2735,Z2735⟩,⟨Z3792,Z6897,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4218,Z7515,(R u65 Z24 65)⟩,⟨Z1038,(R (R Z5083 u84 84) u90 90),Z1038,Z1038⟩,⟨(R u121 Z2117 121),Z5463,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),Z6232,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z272,(R Z4399 u93 93),Z7819,Z272⟩,⟨Z1212,(R Z5200 u90 90),Z1212,Z1212⟩,⟨(R u76 Z2287 76),(R Z5578 u93 93),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3375,Z6508,Z3375,Z3375⟩⟩,⟨⟨Z545,Z4706,Z545,Z545⟩,⟨Z1578,Z5305,Z1578,Z1578⟩,⟨(R u104 (R u80 Z2495 80) 104),Z5727,(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,⟨Z3645,Z6753,Z3645,Z3645⟩⟩,⟨⟨(R u80 Z788 80),(R Z4972 u93 93),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5372 u90 90),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2828,Z6000,Z2828,Z2828⟩,⟨Z3835,Z7019,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4267 u90 90) u100 100),(R Z7593 u28 28),(R u1 Z40 1)⟩,⟨(R u30 Z1081 30),(R (R Z5114 u84 84) u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2173,(R (R Z5509 u93 93) u100 100),Z2173,Z2173⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6350,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4444,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5224 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2345,Z5611,Z2345,Z2345⟩,⟨Z3427,(R Z6560 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4919 u84 84),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5322 u90 90),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u116 Z2589 116),Z5777,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3708,Z6814,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z847 65),Z4990,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R Z5390 u90 90),Z1893,Z1893⟩,⟨(R (R Z2874 u103 103) u117 117),Z6056,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,⟨Z3881,Z7148,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z88,(R Z4306 u90 90),(R Z7649 u28 28),Z88⟩,⟨Z1129,(R Z5145 u84 84),Z1129,Z1129⟩,⟨Z2222,(R (R (R Z5528 u93 93) u100 100) u117 117),Z2222,Z2222⟩,⟨(R (R Z3233 u61 61) u64 64),Z6404,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4562,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,Z5240,Z1389,Z1389⟩,⟨Z2404,(R Z5643 u117 117),Z2404,Z2404⟩,⟨Z3515,Z6626,Z3515,Z3515⟩⟩,⟨⟨(R Z650 u93 93),(R Z4937 u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1701 65),(R (R Z5338 u90 90) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2647 116),Z5820,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3757,Z6865,Z3757,Z3757⟩⟩,⟨⟨Z885,Z5020,Z885,Z885⟩,⟨(R u104 Z1951 104),(R Z5409 u90 90),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2939 57),Z6108,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4123 u84 84),Z7224,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4180 u84 84),(R Z7359 u28 28),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R Z5071 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z5433,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u121 Z2964 121),(R Z6194 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4367,(R Z7750 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5182 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2256,(R Z5561 u93 93),Z2256,Z2256⟩,⟨Z3333,Z6472,Z3333,Z3333⟩⟩,⟨⟨(R Z491 u90 90),Z4646,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5284,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2453 u103 103),(R Z5687 u100 100),(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3610,Z6727,Z3610,Z3610⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4958,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1761 u100 100),(R (R (R Z5359 u90 90) u100 100) u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5974,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3806,Z6913,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4240 u117 117),Z7532,(R u65 Z28 65)⟩,⟨Z1047,(R (R Z5087 u84 84) u90 90),Z1047,Z1047⟩,⟨(R u121 Z2125 121),Z5472,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3046 121),Z6252,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4411 u93 93),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1231 u72 72) u84 84),(R (R Z5204 u90 90) u117 117),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2313,(R (R Z5582 u93 93) u117 117),Z2313,Z2313⟩,⟨Z3385,Z6520,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4720 u117 117),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1586,Z5310,Z1586,Z1586⟩,⟨(R u57 Z2512 57),Z5741,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3653,Z6760,Z3653,Z3653⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z4976 u93 93),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1817 u103 103),(R Z5376 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2838,Z6014,Z2838,Z2838⟩,⟨Z3854,Z7099,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4278 u90 90),Z7601,(R u1 Z44 1)⟩,⟨Z1103,(R Z5119 u84 84),Z1103,Z1103⟩,⟨Z2185,(R Z5513 u93 93),Z2185,Z2185⟩,⟨(R Z3120 u128 128),Z6360,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4478 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,(R Z5228 u93 93),Z1358,Z1358⟩,⟨(R u126 Z2380 126),Z5618,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,Z6576,Z3443,Z3443⟩⟩,⟨⟨Z602,(R Z4923 u93 93),Z602,Z602⟩,⟨(R u80 Z1649 80),(R Z5326 u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2599 116),Z5787,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3716,(R Z6840 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z854 65),(R Z5000 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,(R Z5395 u90 90),Z1902,Z1902⟩,⟨Z2878,(R Z6064 u28 28),Z2878,Z2878⟩,⟨Z3885,Z7155,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4313 u93 93),(R Z7693 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5150 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2235,(R (R Z5538 u93 93) u117 117),Z2235,Z2235⟩,⟨Z3257,(R Z6412 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z428 65),Z4578,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,Z5244,Z1393,Z1393⟩,⟨Z2417,(R Z5648 u117 117),Z2417,Z2417⟩,⟨Z3522,Z6642,Z3522,Z3522⟩⟩,⟨⟨(R u30 Z669 30),(R Z4941 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1724,(R Z5342 u90 90),Z1724,Z1724⟩,⟨Z2659,Z5829,Z2659,Z2659⟩,⟨Z3762,Z6880,Z3762,Z3762⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5038 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1957,(R (R Z5414 u90 90) u117 117),Z1957,Z1957⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6124,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z7250 u28 28),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4191 u90 90),Z7494,(R u1 Z16 1)⟩,⟨Z973,(R (R Z5075 u84 84) u90 90),Z973,Z973⟩,⟨(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),Z5437,(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104)⟩,⟨Z3018,Z6204,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4375 u93 93) u100 100),(R Z7767 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1195,(R Z5191 u84 84),Z1195,Z1195⟩,⟨Z2269,(R Z5565 u93 93),Z2269,Z2269⟩,⟨Z3351,Z6492,Z3351,Z3351⟩⟩,⟨⟨(R Z517 u12 12),Z4666,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1553,Z5290,Z1553,Z1553⟩,⟨(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),(R Z5696 u100 100),(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3620,(R Z6738 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z742 71),Z4964,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R Z5363 u90 90),Z1765,Z1765⟩,⟨(R u126 Z2813 126),Z5984,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3824,Z6967,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4252,(R Z7578 u28 28),(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5103 u84 84) u93 93) u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2138,Z5481,Z2138,Z2138⟩,⟨(R u121 Z3056 121),Z6262,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z298,(R Z4418 u93 93),Z298,Z298⟩,⟨(R u57 Z1239 57),(R Z5208 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5589 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3412,(R Z6536 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z4907 u84 84) u93 93),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1598,(R Z5314 u90 90),Z1598,Z1598⟩,⟨(R u121 Z2542 121),Z5765,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,Z6775,Z3665,Z3665⟩⟩,⟨⟨(R u80 (R Z808 u72 72) 80),Z4980,(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨Z1833,(R Z5381 u90 90),Z1833,Z1833⟩,⟨Z2848,Z6026,Z2848,Z2848⟩,⟨Z3861,Z7120,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4290 u90 90),Z7614,(R u65 Z64 65)⟩,⟨Z1115,(R (R Z5127 u84 84) u100 100),Z1115,Z1115⟩,⟨Z2189,(R (R Z5517 u93 93) u117 117),Z2189,Z2189⟩,⟨(R u126 Z3198 126),Z6370,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4500 u100 100) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R Z5232 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2388 126),Z5630,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,Z6592,Z3498,Z3498⟩⟩,⟨⟨Z620,Z4927,Z620,Z620⟩,⟨(R u1 Z1666 1),(R (R Z5330 u90 90) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z5794,Z2632,Z2632⟩,⟨Z3733,(R Z6845 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z866,(R Z5008 u117 117),Z866,Z866⟩,⟨(R Z1922 u117 117),(R Z5400 u90 90),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2908,Z6076,Z2908,Z2908⟩,⟨(R Z4060 u90 90),Z7184,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4319,Z7708,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5156 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2239,(R Z5544 u93 93),Z2239,Z2239⟩,⟨(R Z3261 u128 128),Z6422,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z440,Z4596,Z440,Z440⟩,⟨(R u76 Z1439 76),(R Z5249 u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2428,(R Z5663 u100 100),Z2428,Z2428⟩,⟨Z3534,Z6660,Z3534,Z3534⟩⟩,⟨⟨Z687,(R Z4945 u90 90),Z687,Z687⟩,⟨Z1735,(R Z5346 u90 90),Z1735,Z1735⟩,⟨(R u116 Z2697 116),Z5837,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3778,Z6888,Z3778,Z3778⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5054,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1965 104),(R Z5418 u93 93),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2952 121),(R Z6132 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4142 u84 84) u100 100),Z7265,(R (R Z4142 u84 84) u100 100),(R (R Z4142 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4200 u93 93),Z7503,(R u65 Z20 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5079 u84 84) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z2093 57),(R Z5444 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3022 57),Z6212,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z267,(R Z4387 u93 93),Z7799,Z267⟩,⟨Z1205,(R (R Z5196 u90 90) u100 100),Z1205,Z1205⟩,⟨(R u76 Z2275 76),(R Z5571 u93 93),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3357,Z6500,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z523 76),Z4691,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1563,Z5296,Z1563,Z1563⟩,⟨(R u104 Z2485 104),Z5710,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3639,Z6745,Z3639,Z3639⟩⟩,⟨⟨(R u71 Z749 71),(R Z4968 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1789,(R Z5368 u90 90),Z1789,Z1789⟩,⟨(R Z2821 u117 117),(R Z5992 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3828,Z6989,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4259 u90 90) u93 93),(R Z7588 u28 28),(R u1 Z36 1)⟩,⟨Z1076,(R (R Z5110 u84 84) u93 93),Z1076,Z1076⟩,⟨(R (R Z2159 u46 46) u58 58),Z5498,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z6272,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4430,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1277 121),Z5220,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,Z5599,Z2334,Z2334⟩,⟨Z3418,(R Z6548 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R u76 Z587 76),(R Z4913 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1603 u93 93),(R Z5318 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5770 u117 117),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3672,Z6802,Z3672,Z3672⟩⟩,⟨⟨(R u1 Z823 1),Z4985,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1876,(R (R Z5386 u90 90) u117 117),Z1876,Z1876⟩,⟨Z2856,Z6036,Z2856,Z2856⟩,⟨Z3866,(R Z7130 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4296 u90 90),Z7629,(R u65 Z68 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z5134 u84 84) u100 100) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2207,(R (R Z5522 u93 93) u100 100),Z2207,Z2207⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6386,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4539 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,Z5236,Z1375,Z1375⟩,⟨(R u126 Z2394 126),Z5635,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3505,Z6614,Z3505,Z3505⟩⟩,⟨⟨Z632,Z4931,Z632,Z632⟩,⟨(R u65 Z1694 65),(R (R Z5334 u90 90) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2642 116),Z5806,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3739,Z6852,Z3739,Z3739⟩⟩,⟨⟨Z875,Z5016,Z875,Z875⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5405 u90 90),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z6090,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,⟨Z4086,(R Z7217 u28 28),Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4334,Z7727,(R Z163 u12 12)⟩,⟨(R u71 Z1161 71),(R (R Z5168 u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2243,(R Z5550 u93 93),Z2243,Z2243⟩,⟨Z3319,Z6436,Z3319,Z3319⟩⟩,⟨⟨(R Z464 u12 12),(R Z4608 u117 117),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1461,Z5261,Z1461,Z1461⟩,⟨Z2437,(R Z5670 u100 100),Z2437,Z2437⟩,⟨Z3550,Z6690,Z3550,Z3550⟩⟩,⟨⟨(R Z703 u94 94),(R Z4949 u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1744,(R Z5350 u90 90),Z1744,Z1744⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z5848 u117 117),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z3784,Z6892,Z3784,Z3784⟩⟩,⟨⟨Z938,(R (R Z5061 u84 84) u100 100),Z938,Z938⟩,⟨Z1975,(R Z5423 u93 93),Z1975,Z1975⟩,⟨(R u121 Z2956 121),Z6148,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4154 u84 84),Z7289,(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4171 u84 84),Z7349,(R u1 Z6 1)⟩,⟨Z958,(R Z5068 u84 84),Z958,Z958⟩,⟨(R u7 Z1996 7),(R Z5428 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z6188,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z194,Z4360,(R Z7744 u28 28),Z194⟩,⟨(R u71 Z1171 71),(R Z5175 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2250,(R Z5557 u93 93),Z2250,Z2250⟩,⟨Z3324,Z6460,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z479 76),Z4630,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5276,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2449 u103 103),(R (R Z5683 u100 100) u117 117),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3579,Z6713,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z722 7),(R Z4954 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R (R Z5355 u90 90) u100 100),Z1758,Z1758⟩,⟨(R (R Z2740 u54 54) u61 61),Z5962,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3801,Z6898,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4230,Z7518,(R u65 Z25 65)⟩,⟨Z1041,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1041,Z1041⟩,⟨(R u121 Z2119 121),Z5464,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z6240,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z290,(R Z4403 u93 93),Z7827,Z290⟩,⟨Z1217,(R Z5201 u90 90),Z1217,Z1217⟩,⟨(R Z2289 u100 100),(R Z5579 u93 93),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3378,Z6510,Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4707,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1579,Z5306,Z1579,Z1579⟩,⟨(R u104 (R u80 Z2498 80) 104),(R Z5728 u117 117),(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,⟨Z3647,(R Z6754 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z4973 u93 93),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5373 u90 90),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2830,Z6002,Z2830,Z2830⟩,⟨Z3837,Z7045,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4271 u90 90),(R Z7594 u28 28),(R u1 Z41 1)⟩,⟨(R u30 Z1087 30),(R (R Z5115 u84 84) u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2177,(R Z5510 u93 93),Z2177,Z2177⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6352,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4450,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,(R Z5225 u93 93),Z1341,Z1341⟩,⟨Z2346,Z5615,Z2346,Z2346⟩,⟨Z3428,(R Z6566 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z592 76),(R Z4920 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1637,(R (R Z5323 u90 90) u117 117),Z1637,Z1637⟩,⟨(R u116 Z2590 116),Z5782,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3710,(R Z6819 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z849 65),(R Z4991 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R Z5392 u90 90),Z1894,Z1894⟩,⟨(R (R Z2875 u103 103) u117 117),Z6058,(R (R Z2875 u103 103) u117 117),(R (R Z2875 u103 103) u117 117)⟩,⟨Z3882,Z7149,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4307 u90 90),Z7669,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5146 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2224,(R (R Z5529 u93 93) u100 100),Z2224,Z2224⟩,⟨(R (R Z3234 u61 61) u64 64),Z6406,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4564,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,Z5241,Z1390,Z1390⟩,⟨Z2407,Z5644,Z2407,Z2407⟩,⟨Z3517,Z6628,Z3517,Z3517⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4938 u90 90) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1704 65),(R (R Z5339 u90 90) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2649 116),Z5821,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3758,Z6866,Z3758,Z3758⟩⟩,⟨⟨Z897,Z5022,Z897,Z897⟩,⟨(R u104 Z1952 104),(R Z5410 u90 90),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2940 57),Z6114,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4124 u84 84),Z7241,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4182 u84 84),Z7367,(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R Z5072 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),Z5434,(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6196 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4371 u93 93),(R Z7751 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1177,(R Z5186 u84 84),Z1177,Z1177⟩,⟨Z2259,(R (R Z5562 u93 93) u117 117),Z2259,Z2259⟩,⟨Z3335,Z6478,Z3335,Z3335⟩⟩,⟨⟨Z493,Z4648,Z493,Z493⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5285,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2454,(R (R Z5689 u100 100) u117 117),Z2454,Z2454⟩,⟨Z3611,Z6728,Z3611,Z3611⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4959,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1762 u100 100),(R (R Z5360 u90 90) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2745 u61 61),Z5976,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3808,(R Z6949 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4246,Z7548,(R u65 Z29 65)⟩,⟨Z1049,(R (R Z5088 u84 84) u93 93),Z1049,Z1049⟩,⟨(R u121 Z2126 121),Z5474,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3047 121),(R Z6254 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4412 u93 93),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1233 u72 72) u84 84),(R Z5205 u90 90),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5583 u93 93) u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3386,Z6522,Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4904 u84 84),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1588,Z5311,Z1588,Z1588⟩,⟨(R u57 Z2518 57),Z5754,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3656,Z6761,Z3656,Z3656⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z4977 u93 93),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1820,(R Z5377 u90 90),Z1820,Z1820⟩,⟨Z2839,Z6016,Z2839,Z2839⟩,⟨Z3858,Z7100,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4279 u90 90),Z7604,(R u1 Z45 1)⟩,⟨Z1105,(R Z5121 u84 84),Z1105,Z1105⟩,⟨Z2186,(R Z5514 u93 93),Z2186,Z2186⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6362 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4486 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1359,(R Z5229 u93 93),Z1359,Z1359⟩,⟨(R u126 Z2382 126),Z5624,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,Z6580,Z3445,Z3445⟩⟩,⟨⟨Z606,Z4924,Z606,Z606⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5327 u90 90) u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2602 116),Z5788,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3719,(R Z6841 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z856 65),Z5002,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u103 103),(R Z5396 u90 90),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6068,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨Z3886,Z7167,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4315 u93 93),Z7698,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5151 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2236,(R Z5540 u93 93),Z2236,Z2236⟩,⟨(R Z3258 u128 128),Z6416,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4582,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1426 76),Z5245,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2423,(R Z5649 u117 117),Z2423,Z2423⟩,⟨Z3524,Z6644,Z3524,Z3524⟩⟩,⟨⟨(R u80 Z679 80),(R Z4942 u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1726,(R Z5343 u90 90),Z1726,Z1726⟩,⟨Z2665,Z5831,Z2665,Z2665⟩,⟨Z3763,Z6884,Z3763,Z3763⟩⟩,⟨⟨(R Z913 u84 84),Z5040,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1961 104),(R Z5415 u90 90),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2949 121),Z6126,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4130 u84 84),(R Z7253 u28 28),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4192 u90 90),Z7495,(R u1 Z17 1)⟩,⟨Z976,(R (R (R Z5076 u84 84) u90 90) u100 100),Z976,Z976⟩,⟨Z2083,Z5438,Z2083,Z2083⟩,⟨(R u57 Z3019 57),Z6206,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4379 u93 93),Z7769,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1197,(R Z5193 u90 90),Z1197,Z1197⟩,⟨Z2271,(R Z5567 u93 93),Z2271,Z2271⟩,⟨Z3352,(R Z6494 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z518 u12 12),Z4668,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1554,Z5291,Z1554,Z1554⟩,⟨(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R Z5703 u100 100) u117 117),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3632,Z6740,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z745 71),Z4965,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,(R Z5364 u90 90),Z1773,Z1773⟩,⟨(R u126 Z2815 126),Z5986,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3825,Z6968,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4254 u90 90),Z7581,(R u65 Z33 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5105 u84 84) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2140,Z5487,Z2140,Z2140⟩,⟨(R u121 Z3057 121),Z6264,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4419 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),Z5209,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2321 u61 61),(R Z5591 u100 100),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3413,(R Z6538 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4908 u84 84),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R Z1600 u93 93),(R (R Z5315 u90 90) u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2547 121),Z5766,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3668,Z6793,Z3668,Z3668⟩⟩,⟨⟨Z811,Z4981,Z811,Z811⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5382 u90 90),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2849,Z6028,Z2849,Z2849⟩,⟨Z3862,Z7121,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4291 u90 90),Z7615,(R u65 Z65 65)⟩,⟨Z1118,(R (R Z5128 u84 84) u100 100),Z1118,Z1118⟩,⟨Z2194,(R Z5518 u93 93),Z2194,Z2194⟩,⟨(R u126 Z3204 126),Z6374,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4510 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,(R Z5233 u93 93),Z1369,Z1369⟩,⟨(R u126 Z2390 126),Z5631,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3500,Z6600,Z3500,Z3500⟩⟩,⟨⟨Z621,Z4928,Z621,Z621⟩,⟨(R u1 Z1672 1),(R (R Z5331 u90 90) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u52 52),Z5795,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3735,(R Z6847 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z868,Z5010,Z868,Z868⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5401 u90 90),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u116 (R u104 Z2910 104) 116),Z6078,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,⟨Z4062,Z7185,Z4062,Z4062⟩⟩⟩,⟨⟨⟨Z141,(R Z4322 u100 100),Z7714,Z141⟩,⟨(R u7 Z1148 7),(R Z5158 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2240,(R (R Z5547 u93 93) u117 117),Z2240,Z2240⟩,⟨Z3263,Z6424,Z3263,Z3263⟩⟩,⟨⟨Z459,Z4598,Z459,Z459⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5251 u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2430,(R Z5665 u100 100),Z2430,Z2430⟩,⟨Z3545,Z6664,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z689 80),(R Z4946 u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1736,(R Z5347 u90 90),Z1736,Z1736⟩,⟨(R u116 Z2703 116),Z5841,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3780,Z6889,Z3780,Z3780⟩⟩,⟨⟨Z917,(R (R Z5057 u84 84) u90 90),Z917,Z917⟩,⟨(R u104 Z1966 104),(R Z5420 u93 93),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2953 121),Z6136,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4146 u84 84),Z7268,(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4206 u100 100),Z7505,(R u65 Z21 65)⟩,⟨Z1023,(R (R Z5080 u84 84) u90 90),Z1023,Z1023⟩,⟨(R u57 Z2095 57),(R Z5445 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3029 57),Z6218,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z268,(R Z4388 u93 93),Z7800,Z268⟩,⟨Z1206,(R Z5197 u90 90),Z1206,Z1206⟩,⟨(R u76 Z2278 76),(R Z5575 u93 93),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3359,Z6502,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z526 76),Z4700,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1566,Z5297,Z1566,Z1566⟩,⟨(R u80 Z2487 80),Z5715,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3641,Z6747,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z751 71),(R Z4969 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1790,(R (R Z5369 u90 90) u117 117),Z1790,Z1790⟩,⟨Z2825,Z5994,Z2825,Z2825⟩,⟨Z3829,(R Z6997 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4260 u90 90) u93 93),(R Z7589 u28 28),(R u1 Z37 1)⟩,⟨Z1077,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1077,Z1077⟩,⟨(R (R Z2162 u46 46) u58 58),Z5502,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3071,Z6280,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z311 7),Z4432,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5221,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2336,Z5601,Z2336,Z2336⟩,⟨Z3422,(R Z6554 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z588 76),(R Z4914 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1605 u93 93),(R Z5319 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5771,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3675,(R Z6808 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z840 65),Z4986,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R Z5387 u90 90),Z1879,Z1879⟩,⟨Z2860,Z6040,Z2860,Z2860⟩,⟨Z3868,(R Z7133 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4299 u90 90) u117 117),(R Z7643 u28 28),(R u65 Z69 65)⟩,⟨(R Z1126 u94 94),(R (R Z5136 u84 84) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2210,(R (R Z5523 u93 93) u100 100),Z2210,Z2210⟩,⟨Z3211,Z6390,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z392 1),Z4554,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,Z5237,Z1376,Z1376⟩,⟨Z2396,Z5636,Z2396,Z2396⟩,⟨Z3506,Z6616,Z3506,Z3506⟩⟩,⟨⟨(R Z646 u93 93),(R Z4933 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1695 65),(R (R Z5335 u90 90) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2643 116),Z5810,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3753,Z6856,Z3753,Z3753⟩⟩,⟨⟨Z877,(R Z5017 u117 117),Z877,Z877⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5406 u90 90),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u116 Z2917 116),Z6092,(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨Z4094,Z7218,Z4094,Z4094⟩⟩⟩,⟨⟨⟨Z164,Z4344,Z7729,Z164⟩,⟨(R u71 Z1163 71),(R Z5169 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2244,(R Z5551 u93 93),Z2244,Z2244⟩,⟨Z3320,Z6440,Z3320,Z3320⟩⟩,⟨⟨(R Z466 u12 12),Z4610,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R Z1473 u61 61),Z5266,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2439,(R Z5671 u100 100),Z2439,Z2439⟩,⟨Z3564,Z6692,Z3564,Z3564⟩⟩,⟨⟨Z705,(R Z4950 u90 90),Z705,Z705⟩,⟨Z1746,(R Z5351 u90 90),Z1746,Z1746⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z5852,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3786,Z6893,Z3786,Z3786⟩⟩,⟨⟨Z940,(R Z5063 u84 84),Z940,Z940⟩,⟨(R u7 Z1990 7),(R Z5424 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z6168,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4158 u84 84),(R Z7322 u28 28),(R Z4158 u84 84),(R Z4158 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4174 u84 84) u117 117),(R Z7353 u28 28),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),(R (R Z5069 u84 84) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),(R Z5429 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z6190,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4362,(R Z7745 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5176 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2253,(R Z5558 u93 93),Z2253,Z2253⟩,⟨Z3325,Z6464,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z481 76),Z4632,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5280,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2451 u103 103),(R Z5684 u100 100),(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3591,(R Z6721 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),Z4955,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1759 u100 100),(R (R Z5356 u90 90) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5964,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3803,Z6900,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4231,(R Z7523 u28 28),(R u65 Z26 65)⟩,⟨Z1044,(R (R Z5085 u84 84) u90 90),Z1044,Z1044⟩,⟨(R u121 Z2121 121),Z5466,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3034 57),Z6244,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z291,(R (R Z4407 u93 93) u117 117),Z291,Z291⟩,⟨Z1223,(R Z5202 u90 90),Z1223,Z1223⟩,⟨Z2295,(R Z5580 u93 93),Z2295,Z2295⟩,⟨Z3382,Z6512,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z575 76),(R Z4712 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1584,(R Z5308 u117 117),Z1584,Z1584⟩,⟨Z2507,Z5731,Z2507,Z2507⟩,⟨Z3649,Z6756,Z3649,Z3649⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z4974 u93 93),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R Z1815 u100 100),(R Z5374 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2836,Z6004,Z2836,Z2836⟩,⟨Z3840,Z7060,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4274 u90 90),(R Z7596 u28 28),(R u1 Z42 1)⟩,⟨Z1088,(R Z5116 u84 84),Z1088,Z1088⟩,⟨Z2180,(R Z5511 u93 93),Z2180,Z2180⟩,⟨(R u116 Z3105 116),Z6356,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4464,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1352,(R Z5226 u93 93),Z1352,Z1352⟩,⟨Z2347,Z5616,Z2347,Z2347⟩,⟨Z3430,(R Z6568 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z596 76),(R Z4921 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u80 Z1638 80),(R Z5324 u90 90),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2596,(R Z5784 u117 117),Z2596,Z2596⟩,⟨Z3712,(R Z6829 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z851 65),(R Z4992 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,(R (R Z5393 u90 90) u117 117),Z1895,Z1895⟩,⟨(R Z2876 u103 103),Z6060,(R Z2876 u103 103),(R Z2876 u103 103)⟩,⟨Z3883,Z7151,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4308 u90 90),(R Z7689 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5148 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2230,(R (R Z5530 u93 93) u100 100),Z2230,Z2230⟩,⟨(R (R Z3235 u61 61) u64 64),Z6408,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4566,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,Z5242,Z1391,Z1391⟩,⟨Z2413,Z5645,Z2413,Z2413⟩,⟨Z3519,Z6632,Z3519,Z3519⟩⟩,⟨⟨Z652,(R Z4939 u90 90),Z652,Z652⟩,⟨Z1712,(R (R Z5340 u90 90) u100 100),Z1712,Z1712⟩,⟨Z2655,Z5827,Z2655,Z2655⟩,⟨Z3759,Z6870,Z3759,Z3759⟩⟩,⟨⟨Z909,Z5027,Z909,Z909⟩,⟨(R u104 Z1953 104),(R Z5411 u90 90),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z2945 57),Z6118,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4126 u84 84) u90 90),Z7244,(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4184 u84 84),(R Z7491 u28 28),(R u1 Z14 1)⟩,⟨Z969,(R (R Z5073 u84 84) u90 90),Z969,Z969⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),Z5435,(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6200,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4372 u93 93),(R Z7753 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R (R Z5187 u84 84) u117 117),Z1182,Z1182⟩,⟨(R Z2264 u12 12),(R Z5563 u93 93),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3339,Z6480,Z3339,Z3339⟩⟩,⟨⟨(R Z514 u12 12),Z4650,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5287,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5691 u100 100),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3613,Z6731,Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4961,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1763,(R (R Z5361 u90 90) u100 100),Z1763,Z1763⟩,⟨(R u126 Z2809 126),Z5978,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3809,(R Z6961 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4250,(R Z7568 u28 28),(R u65 Z30 65)⟩,⟨Z1050,(R Z5101 u84 84),Z1050,Z1050⟩,⟨(R u121 Z2128 121),Z5479,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),(R Z6256 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4415 u93 93),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5206 u90 90),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5585 u93 93),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3388,Z6524,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z4905 u84 84) u90 90),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1589,Z5312,Z1589,Z1589⟩,⟨(R u121 Z2535 121),(R Z5757 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3661,(R Z6769 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u80 Z800 80),(R Z4978 u93 93),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1822,(R Z5379 u90 90),Z1822,Z1822⟩,⟨Z2840,Z6018,Z2840,Z2840⟩,⟨Z3859,Z7103,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4283 u90 90),Z7605,(R u65 Z62 65)⟩,⟨Z1108,(R (R Z5123 u84 84) u117 117),Z1108,Z1108⟩,⟨Z2187,(R Z5515 u93 93),Z2187,Z2187⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6364 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4490 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1363 u28 28),(R Z5230 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2384 126),Z5625,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3447,Z6586,Z3447,Z3447⟩⟩,⟨⟨Z609,(R Z4925 u100 100),Z609,Z609⟩,⟨Z1659,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1659,Z1659⟩,⟨Z2611,Z5790,Z2611,Z2611⟩,⟨Z3729,(R Z6842 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z859,Z5004,Z859,Z859⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5397 u90 90),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6070,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z4055,Z7175,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4316 u93 93),Z7701,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5154 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2237,(R Z5541 u93 93),Z2237,Z2237⟩,⟨(R Z3259 u128 128),Z6418,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4584,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,Z5246,Z1427,Z1427⟩,⟨Z2425,Z5651,Z2425,Z2425⟩,⟨Z3525,Z6652,Z3525,Z3525⟩⟩,⟨⟨(R u80 Z680 80),(R Z4943 u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1729,(R Z5344 u90 90),Z1729,Z1729⟩,⟨(R u116 Z2693 116),(R Z5832 u117 117),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3775,Z6885,Z3775,Z3775⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5052 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1962 104),(R Z5416 u90 90),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2950 121),Z6128,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4135 u84 84) u93 93),(R Z7254 u28 28),(R (R Z4135 u84 84) u93 93),(R (R Z4135 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4197 u93 93),Z7497,(R u1 Z18 1)⟩,⟨Z982,(R (R Z5077 u84 84) u90 90),Z982,Z982⟩,⟨(R u57 Z2086 57),(R Z5439 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),Z6208,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z247,(R Z4380 u93 93),Z7772,Z247⟩,⟨Z1200,(R (R Z5194 u90 90) u93 93),Z1200,Z1200⟩,⟨(R u76 Z2272 76),(R (R Z5568 u93 93) u117 117),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3353,(R Z6496 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z519,Z4674,Z519,Z519⟩,⟨Z1557,Z5292,Z1557,Z1557⟩,⟨(R u104 Z2482 104),(R Z5707 u100 100),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3633,Z6741,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z746 71),(R Z4966 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,(R Z5365 u90 90),Z1787,Z1787⟩,⟨(R u126 Z2816 126),Z5988,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3826,(R Z6982 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4255 u90 90),Z7582,(R u65 Z34 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5106 u84 84) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2151,Z5492,Z2151,Z2151⟩,⟨(R u121 Z3058 121),Z6268,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4420 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1248 57),Z5213,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2323,(R Z5596 u100 100),Z2323,Z2323⟩,⟨Z3415,(R Z6542 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4910 u84 84),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1601 u93 93),(R Z5316 u90 90),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u121 Z2548 121),Z5767,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,(R Z6796 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z814 1),Z4982,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5383 u90 90),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2850,Z6030,Z2850,Z2850⟩,⟨Z3863,Z7124,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4294 u90 90),Z7619,(R u65 Z66 65)⟩,⟨Z1121,(R (R Z5131 u84 84) u100 100),Z1121,Z1121⟩,⟨Z2196,(R Z5519 u93 93),Z2196,Z2196⟩,⟨(R u126 Z3205 126),Z6378,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4524,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,(R Z5234 u93 93),Z1372,Z1372⟩,⟨(R u126 Z2391 126),Z5632,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,Z6602,Z3501,Z3501⟩⟩,⟨⟨Z623,Z4929,Z623,Z623⟩,⟨(R u65 Z1689 65),(R (R Z5332 u90 90) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u52 52),Z5796,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3737,Z6848,Z3737,Z3737⟩⟩,⟨⟨Z869,Z5012,Z869,Z869⟩,⟨Z1924,(R Z5403 u90 90),Z1924,Z1924⟩,⟨(R u116 Z2911 116),Z6080,(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨(R Z4067 u93 93),Z7208,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨Z160,Z4330,Z7715,Z160⟩,⟨(R u7 Z1149 7),(R Z5163 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2241,(R Z5548 u93 93),Z2241,Z2241⟩,⟨Z3317,Z6428,Z3317,Z3317⟩⟩,⟨⟨(R Z461 u12 12),Z4602,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u30 Z1450 30),(R Z5256 u100 100),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2433,(R Z5666 u100 100),Z2433,Z2433⟩,⟨Z3546,Z6670,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z693 80),(R Z4947 u90 90),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1737,(R (R Z5348 u90 90) u117 117),Z1737,Z1737⟩,⟨(R u116 (R Z2713 u100 100) 116),Z5842,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3782,Z6890,Z3782,Z3782⟩⟩,⟨⟨Z926,(R (R Z5059 u84 84) u93 93),Z926,Z926⟩,⟨Z1968,(R Z5421 u93 93),Z1968,Z1968⟩,⟨(R u121 Z2954 121),Z6138,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4147 u84 84),Z7274,(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4211,(R Z7512 u28 28),(R u65 Z22 65)⟩,⟨Z1030,(R (R Z5081 u84 84) u90 90),Z1030,Z1030⟩,⟨(R u121 Z2112 121),(R Z5447 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3030 57),Z6222,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z269,(R Z4391 u93 93),Z7812,Z269⟩,⟨Z1207,(R Z5198 u90 90),Z1207,Z1207⟩,⟨(R u76 Z2281 76),(R Z5576 u93 93),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3372,Z6504,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z529 76),Z4702,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1574,Z5301,Z1574,Z1574⟩,⟨(R u104 (R u80 Z2489 80) 104),Z5716,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3642,Z6750,Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4970 u93 93),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1791,(R Z5370 u90 90),Z1791,Z1791⟩,⟨Z2826,Z5996,Z2826,Z2826⟩,⟨Z3830,Z7016,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4263 u90 90),(R Z7590 u28 28),(R u1 Z38 1)⟩,⟨(R u30 Z1078 30),(R (R Z5112 u84 84) u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2164,(R Z5505 u117 117),Z2164,Z2164⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6284,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4434,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1293 30),(R Z5222 u93 93),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2342,Z5608,Z2342,Z2342⟩,⟨Z3424,(R Z6556 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4915 u84 84),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1606,(R Z5320 u90 90),Z1606,Z1606⟩,⟨(R (R Z2584 u52 52) u58 58),Z5772,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3677,Z6811,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z843 65),Z4988,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,(R Z5388 u90 90),Z1885,Z1885⟩,⟨Z2869,Z6048,Z2869,Z2869⟩,⟨Z3875,Z7145,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4303 u90 90),(R Z7644 u28 28),(R u65 Z70 65)⟩,⟨(R Z1127 u94 94),(R Z5138 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2212,(R (R Z5524 u93 93) u100 100),Z2212,Z2212⟩,⟨Z3231,Z6392,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z398 1),Z4555,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,Z5238,Z1384,Z1384⟩,⟨Z2401,Z5637,Z2401,Z2401⟩,⟨Z3510,Z6618,Z3510,Z3510⟩⟩,⟨⟨Z647,Z4934,Z647,Z647⟩,⟨(R u65 Z1698 65),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2645 116),Z5816,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3754,Z6859,Z3754,Z3754⟩⟩,⟨⟨Z879,Z5018,Z879,Z879⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5407 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u104 Z2920 104),Z6100,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨Z4114,Z7220,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4347,(R Z7737 u28 28),(R Z165 u12 12)⟩,⟨(R u71 Z1165 71),(R Z5170 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2245,(R Z5554 u93 93),Z2245,Z2245⟩,⟨Z3321,Z6448,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z467 76),Z4614,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5270,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2443,(R Z5673 u100 100),Z2443,Z2443⟩,⟨Z3570,Z6698,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z716 7),(R Z4951 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,(R (R Z5352 u90 90) u100 100),Z1755,Z1755⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z5956,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z3787,Z6894,Z3787,Z3787⟩⟩,⟨⟨Z942,(R Z5064 u84 84),Z942,Z942⟩,⟨(R u7 Z1992 7),(R Z5425 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),Z6172,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4162 u84 84),Z7325,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4176 u84 84) u117 117),(R Z7358 u28 28),(R u1 Z10 1)⟩,⟨(R Z966 u84 84),(R Z5070 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2070 104),(R Z5430 u93 93),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2963 121),Z6192,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4364,(R Z7747 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5181 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2254,(R Z5559 u93 93),Z2254,Z2254⟩,⟨Z3326,Z6468,Z3326,Z3326⟩⟩,⟨⟨Z484,(R Z4636 u117 117),Z484,Z484⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5283,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2452 u103 103),(R Z5686 u100 100),(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3609,Z6724,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z725 7),Z4956,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1760 u100 100),(R (R Z5358 u90 90) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5968,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3805,Z6910,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4239 u117 117),(R Z7524 u28 28),(R u65 Z27 65)⟩,⟨Z1046,(R (R Z5086 u84 84) u90 90),Z1046,Z1046⟩,⟨(R u121 Z2123 121),Z5471,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3045 121),Z6248,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z293,(R (R Z4408 u93 93) u117 117),Z293,Z293⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5203 u90 90),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2310,(R (R Z5581 u93 93) u117 117),Z2310,Z2310⟩,⟨Z3384,Z6518,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z576 76),(R Z4716 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1585,(R Z5309 u117 117),Z1585,Z1585⟩,⟨(R u57 Z2509 57),Z5736,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,Z6757,Z3651,Z3651⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4975 u93 93) u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5375 u90 90),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2837,Z6008,Z2837,Z2837⟩,⟨Z3841,(R Z7097 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4275 u90 90),Z7598,(R u1 Z43 1)⟩,⟨(R Z1099 u54 54),(R Z5117 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2183,(R Z5512 u93 93),Z2183,Z2183⟩,⟨(R u116 Z3117 116),Z6358,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4474 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1353,(R Z5227 u93 93),Z1353,Z1353⟩,⟨(R u126 Z2377 126),Z5617,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,Z6572,Z3441,Z3441⟩⟩,⟨⟨Z599,Z4922,Z599,Z599⟩,⟨(R u80 Z1640 80),(R Z5325 u90 90),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2598 116),(R Z5785 u117 117),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3713,Z6835,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z853 65),(R Z4995 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,(R Z5394 u90 90),Z1897,Z1897⟩,⟨(R (R Z2877 u103 103) u117 117),(R Z6062 u28 28),(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,⟨Z3884,Z7154,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4311 u90 90),(R Z7690 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5149 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2233,(R Z5532 u93 93),Z2233,Z2233⟩,⟨Z3256,(R Z6410 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z424 65),Z4570,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R Z5243 u117 117),Z1392,Z1392⟩,⟨Z2415,(R Z5647 u117 117),Z2415,Z2415⟩,⟨Z3521,Z6638,Z3521,Z3521⟩⟩,⟨⟨Z657,(R (R Z4940 u90 90) u100 100),Z657,Z657⟩,⟨Z1723,(R Z5341 u90 90),Z1723,Z1723⟩,⟨Z2658,(R Z5828 u117 117),Z2658,Z2658⟩,⟨Z3760,Z6878,Z3760,Z3760⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5034,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1954 104),(R (R Z5413 u90 90) u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2946 57),Z6120,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4127 u84 84) u90 90),(R Z7249 u28 28),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4187 u84 84),Z7493,(R u1 Z15 1)⟩,⟨Z971,(R (R (R Z5074 u84 84) u90 90) u93 93),Z971,Z971⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),Z5436,(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6202,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4374 u93 93) u100 100),(R Z7763 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1193,(R (R Z5189 u84 84) u117 117),Z1193,Z1193⟩,⟨(R Z2266 u12 12),(R Z5564 u93 93),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3341,Z6484,Z3341,Z3341⟩⟩,⟨⟨(R Z515 u12 12),Z4654,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5288 u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5692 u100 100),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3616,Z6735,Z3616,Z3616⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4962 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1764 u100 100),(R (R Z5362 u90 90) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2812 126),Z5980,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3823,Z6964,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4251,Z7577,(R u65 Z31 65)⟩,⟨(R Z1070 u93 93),(R (R Z5102 u84 84) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2136,Z5480,Z2136,Z2136⟩,⟨(R u121 Z3055 121),Z6260,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4416 u93 93),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1235,(R Z5207 u90 90),Z1235,Z1235⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5588 u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3390,Z6532,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z582 76),(R Z4906 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1597,(R (R Z5313 u90 90) u93 93),Z1597,Z1597⟩,⟨(R u121 Z2541 121),Z5759,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,Z6772,Z3663,Z3663⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z4979 u100 100),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1827,(R Z5380 u90 90),Z1827,Z1827⟩,⟨Z2842,Z6020,Z2842,Z2842⟩,⟨Z3860,Z7110,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4286 u90 90),Z7608,(R u65 Z63 65)⟩,⟨Z1114,(R Z5126 u84 84),Z1114,Z1114⟩,⟨Z2188,(R Z5516 u93 93),Z2188,Z2188⟩,⟨(R u126 Z3197 126),Z6368,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4494 u100 100),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R Z1364 u28 28),(R (R Z5231 u93 93) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2386 126),(R Z5628 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3489,Z6588,Z3489,Z3489⟩⟩,⟨⟨Z615,Z4926,Z615,Z615⟩,⟨(R u1 Z1663 1),(R (R Z5329 u90 90) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z5792 u117 117),Z2613,Z2613⟩,⟨Z3732,(R Z6844 u28 28),Z3732,Z3732⟩⟩,⟨⟨Z864,Z5007,Z864,Z864⟩,⟨(R (R Z1921 u103 103) u117 117),(R (R Z5399 u90 90) u117 117),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6074,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨(R Z4059 u90 90),Z7179,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4318,Z7705,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5155 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2238,(R Z5542 u93 93),Z2238,Z2238⟩,⟨(R Z3260 u128 128),Z6420,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z436,Z4594,Z436,Z436⟩,⟨(R u76 Z1430 76),(R Z5248 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2427,(R Z5661 u100 100),Z2427,Z2427⟩,⟨Z3528,Z6658,Z3528,Z3528⟩⟩,⟨⟨Z683,(R Z4944 u90 90),Z683,Z683⟩,⟨Z1734,(R Z5345 u90 90),Z1734,Z1734⟩,⟨(R u116 Z2694 116),Z5836,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3776,Z6887,Z3776,Z3776⟩⟩,⟨⟨(R Z915 u90 90),(R Z5053 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1963 104),(R Z5417 u90 90),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2951 121),(R Z6130 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4138 u84 84),Z7262,(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4199 u93 93),Z7501,(R u65 Z19 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5078 u84 84) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2089 57),Z5442,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),Z6210,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z259,(R Z4383 u93 93),Z7778,Z259⟩,⟨Z1203,(R Z5195 u90 90),Z1203,Z1203⟩,⟨Z2274,(R Z5570 u93 93),Z2274,Z2274⟩,⟨Z3355,Z6498,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z522 76),(R Z4679 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1560,Z5293,Z1560,Z1560⟩,⟨(R u80 Z2484 80),Z5709,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3637,Z6744,Z3637,Z3637⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4967 u93 93) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,(R Z5366 u90 90),Z1788,Z1788⟩,⟨(R u126 Z2818 126),(R Z5990 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3827,Z6985,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z35,(R Z4256 u90 90),Z7584,Z35⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5107 u84 84) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5493,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z6270,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4422 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),Z5215,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2325,Z5598,Z2325,Z2325⟩,⟨Z3417,(R Z6544 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z586 76),(R Z4911 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1602 u93 93),(R Z5317 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2560,Z5768,Z2560,Z2560⟩,⟨Z3671,Z6799,Z3671,Z3671⟩⟩,⟨⟨(R u1 Z817 1),Z4984,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R Z5385 u90 90),Z1871,Z1871⟩,⟨Z2851,Z6032,Z2851,Z2851⟩,⟨Z3864,(R Z7129 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4295 u90 90),Z7627,(R u65 Z67 65)⟩,⟨(R Z1123 u94 94),(R (R Z5132 u84 84) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2198,(R Z5520 u93 93),Z2198,Z2198⟩,⟨(R u126 Z3207 126),Z6380,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z387,Z4531,Z387,Z387⟩,⟨Z1373,(R Z5235 u100 100),Z1373,Z1373⟩,⟨(R u126 Z2393 126),Z5633,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,Z6606,Z3503,Z3503⟩⟩,⟨⟨Z625,Z4930,Z625,Z625⟩,⟨(R u65 Z1692 65),(R (R Z5333 u90 90) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2637 u52 52),Z5800,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3738,Z6849,Z3738,Z3738⟩⟩,⟨⟨Z873,Z5014,Z873,Z873⟩,⟨Z1931,(R (R Z5404 u90 90) u117 117),Z1931,Z1931⟩,⟨(R u104 Z2914 104),Z6086,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R Z4068 u93 93),Z7211,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4332,Z7719,(R Z162 u12 12)⟩,⟨(R u71 Z1158 71),(R Z5167 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,(R Z5549 u93 93),Z2242,Z2242⟩,⟨Z3318,Z6434,Z3318,Z3318⟩⟩,⟨⟨(R Z462 u12 12),Z4603,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u30 Z1455 30),(R Z5257 u100 100),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2434,(R (R Z5668 u100 100) u117 117),Z2434,Z2434⟩,⟨Z3547,Z6672,Z3547,Z3547⟩⟩,⟨⟨Z696,(R (R Z4948 u90 90) u117 117),Z696,Z696⟩,⟨Z1743,(R Z5349 u90 90),Z1743,Z1743⟩,⟨(R u116 (R Z2714 u84 84) 116),Z5845,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3783,(R Z6891 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z935,(R Z5060 u84 84),Z935,Z935⟩,⟨Z1969,(R Z5422 u93 93),Z1969,Z1969⟩,⟨(R u121 Z2955 121),Z6142,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4150 u84 84),Z7275,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4214,Z7513,(R u65 Z23 65)⟩,⟨Z1032,(R (R Z5082 u84 84) u90 90),Z1032,Z1032⟩,⟨(R u121 Z2115 121),(R Z5452 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3031 57),Z6224,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z270,(R Z4392 u93 93),Z7814,Z270⟩,⟨Z1210,(R Z5199 u90 90),Z1210,Z1210⟩,⟨(R u76 Z2284 76),(R (R Z5577 u93 93) u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3373,Z6506,Z3373,Z3373⟩⟩,⟨⟨Z535,Z4704,Z535,Z535⟩,⟨Z1577,Z5302,Z1577,Z1577⟩,⟨(R u104 Z2491 104),Z5717,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3644,Z6751,Z3644,Z3644⟩⟩,⟨⟨(R u80 Z787 80),(R Z4971 u93 93),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1805,(R Z5371 u90 90),Z1805,Z1805⟩,⟨Z2827,Z5998,Z2827,Z2827⟩,⟨Z3833,Z7018,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4266 u90 90) u100 100),(R Z7591 u28 28),(R u1 Z39 1)⟩,⟨Z1079,(R (R Z5113 u84 84) u93 93),Z1079,Z1079⟩,⟨Z2171,Z5507,Z2171,Z2171⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6292,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4442,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u30 Z1305 30),(R (R Z5223 u93 93) u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2344,Z5610,Z2344,Z2344⟩,⟨Z3425,(R Z6558 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z4917 u84 84) u117 117),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u30 Z1608 30),(R Z5321 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5773,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3707,Z6812,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z845 65),Z4989,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,(R Z5389 u90 90),Z1888,Z1888⟩,⟨(R (R Z2872 u103 103) u117 117),Z6052,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,⟨Z3880,Z7146,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4304 u90 90),(R Z7648 u28 28),(R u65 Z71 65)⟩,⟨(R Z1128 u94 94),(R Z5142 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2220,(R (R Z5525 u93 93) u100 100),Z2220,Z2220⟩,⟨(R (R Z3232 u61 61) u64 64),Z6400,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4556,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,Z5239,Z1388,Z1388⟩,⟨Z2402,Z5642,Z2402,Z2402⟩,⟨Z3512,Z6620,Z3512,Z3512⟩⟩,⟨⟨(R Z649 u93 93),Z4936,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1700 65),(R (R Z5337 u90 90) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2646 116),Z5817,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3756,Z6860,Z3756,Z3756⟩⟩,⟨⟨Z882,Z5019,Z882,Z882⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5408 u90 90) u117 117),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u116 (R u104 Z2923 104) 116),Z6104,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,⟨(R Z4121 u84 84),Z7223,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4352,(R Z7738 u28 28),(R Z166 u12 12)⟩,⟨(R u71 Z1167 71),(R Z5171 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2247,(R (R Z5555 u93 93) u117 117),Z2247,Z2247⟩,⟨Z3322,Z6452,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z470 76),Z4616,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5271,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2446,(R (R Z5676 u100 100) u117 117),Z2446,Z2446⟩,⟨Z3572,Z6700,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z719 7),(R Z4952 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,(R (R Z5353 u90 90) u100 100),Z1756,Z1756⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z5958,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨Z3789,Z6895,Z3789,Z3789⟩⟩,⟨⟨Z943,(R Z5065 u84 84),Z943,Z943⟩,⟨(R u7 Z1993 7),(R Z5426 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),Z6180,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4166 u84 84),Z7328,(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34917 ok34917)
