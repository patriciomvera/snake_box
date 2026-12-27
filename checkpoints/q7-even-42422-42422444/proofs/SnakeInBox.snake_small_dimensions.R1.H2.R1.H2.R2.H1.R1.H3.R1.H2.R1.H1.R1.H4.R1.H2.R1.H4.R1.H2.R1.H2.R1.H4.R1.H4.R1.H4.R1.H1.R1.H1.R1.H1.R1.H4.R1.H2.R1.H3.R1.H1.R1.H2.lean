import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s38629 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 117658213859356) (lf 2617548835) (lf 2617548835)) (node (lf 1908945) (lf 139653278580836) (lf 1908945) (lf 1908945)) (node (lf 128108608643239) (lf 891813893100847152) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 221195) (lf 3457387) (lf 221195) (lf 221195)) (node (lf 1053937981860438178) (lf 1117004865827602472) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 16040714439) (lf 9372063005305799114848) (lf 16040714439) (lf 16040714439)) (lf 62129856897071)) (node (node (lf 1812127763) (lf 12483354682) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 1008908577555300404) (lf 3557187619) (lf 3557187619)) (node (lf 14430036119) (lf 828743704692031500) (lf 14430036119) (lf 14430036119)) (lf 1859763)) (node (node (lf 101715631349897) (lf 119856968712216) (lf 101715631349897) (lf 101715631349897)) (node (lf 14161584323) (lf 125356808634426) (lf 14161584323) (lf 14161584323)) (node (lf 140202699579551) (lf 8560289131788860375062) (lf 140202699579551) (lf 140202699579551)) (lf 3211529))) (node (node (node (lf 1335431) (lf 3375437) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 8043744272225569259548) (lf 55528357437477) (lf 55528357437477)) (node (lf 129206375243971) (lf 9150666036628746534988) (lf 129206375243971) (lf 129206375243971)) (node (lf 8781695141208057757862) (lf 1044943977549987910) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 774704907479523460) (lf 3424627) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 95119232770189) (lf 1117015860944044072) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948557) (lf 828739306377019400) (lf 16174948557) (lf 16174948557)) (lf 132507192090831)) (node (node (lf 83418980732527781374738436) (lf 15301640203) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416508055) (lf 981896874993221684) (lf 12416508055) (lf 12416508055)) (node (lf 2040023) (lf 8560036924712169029644) (lf 2040023) (lf 2040023)) (lf 2089207)) (node (node (lf 2214830101) (lf 9371900836136794882072) (lf 2214830101) (lf 2214830101)) (node (lf 14295802051) (lf 9371972912422530613306) (lf 14295802051) (lf 14295802051)) (node (lf 123710025113761) (lf 8560036935707285307424) (lf 123710025113761) (lf 123710025113761)) (lf 3326223))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 10847144904496058220550) (lf 1144008871808172072) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1495239061920104460) (lf 9150666041026793046100) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 13282160193960349040680)) (node (node (lf 1302663) (lf 3506559) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 954857684640104492) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 8560009900915381501960) (lf 14698586323) (lf 14698586323)) (lf 9372026984762365821102)) (node (node (lf 10256524826167014998022) (lf 6346382606463792283672) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1531963) (lf 1080981565829988404) (lf 1531963) (lf 1531963)) (node (lf 1558297154224209946) (lf 828752501322055700) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 1720444884563640382)) (node (node (lf 6375596059) (lf 8855473066865280729112) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 123159530176596) (lf 1630279) (lf 1630279)) (node (lf 15369789603) (lf 8781397866791225835556) (lf 15369789603) (lf 15369789603)) (lf 3178785))) (node (node (node (lf 1122439) (lf 3490145) (lf 1122439) (lf 1122439)) (node (lf 57727649128457) (lf 1116994970222805032) (lf 57727649128457) (lf 57727649128457)) (node (lf 6376005711) (lf 8412724223781565628506) (lf 6376005711) (lf 6376005711)) (lf 1630363545428901930)) (node (node (lf 5436088337) (lf 126452897726504) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672337) (lf 136350985551916) (lf 62125695672337) (lf 62125695672337)) (node (lf 117112149942421) (lf 891813890416492552) (lf 117112149942421) (lf 117112149942421)) (lf 16175145169)) (node (node (lf 88520954929301) (lf 1026904284635398168) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564735) (lf 1144039658134208564) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 747680004065935382) (lf 52232909938767) (lf 52232909938767)) (lf 2089185)) (node (node (lf 87046200935750735069642768) (lf 954848888547082268) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8486466157489704943750) (lf 125358956118106) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 125909316706469) (lf 8560081975002093977638) (lf 125909316706469) (lf 125909316706469)) (lf 3260715)))) (node (node (node (node (lf 155659) (lf 3342661) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 126454307012636) (lf 11476967587) (lf 11476967587)) (node (lf 1044949476048404616) (lf 139653412798566) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 135805324288199) (lf 1071957878195994672) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 80999653353768227677749252) (lf 3260783) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1008922871206674472) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 9150666049822886068324) (lf 62128917192781) (lf 62128917192781)) (lf 61030076833839)) (node (node (lf 14161191059) (lf 13690830859) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 14227767348) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 7453151215494289850380) (lf 118211661586583) (lf 118211661586583)) (lf 8523817079)) (node (node (lf 6789122479188201341064) (lf 128653061865496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15235342531) (lf 136351925076026) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161129118) (lf 101166881308698) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326217))) (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 8855419025868775440412) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314768067) (lf 8486466160781729382484) (lf 129207314768067) (lf 129207314768067)) (node (lf 1908841) (lf 1044946176573243466) (lf 1908841) (lf 1908841))) (node (node (lf 385041) (lf 3424633) (lf 385041) (lf 385041)) (node (lf 96768634470540) (lf 1117018059967332392) (lf 96768634470540) (lf 96768634470540)) (node (lf 16175079633) (lf 828743704423596040) (lf 16175079633) (lf 16175079633)) (lf 132507192058031)) (node (node (lf 86321931657349) (lf 15704342539) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819259543) (lf 963886874261880884) (lf 12819259543) (lf 12819259543)) (node (lf 15101239449) (lf 891813890684928012) (lf 15101239449) (lf 15101239449)) (lf 2039929)) (node (node (lf 87971467526284) (lf 8486466127796380549144) (lf 87971467526284) (lf 87971467526284)) (node (lf 125908377182403) (lf 116561923440716) (lf 125908377182403) (lf 125908377182403)) (node (lf 1843361) (lf 882806692772347936) (lf 1843361) (lf 1843361)) (lf 3162391))) (node (node (node (lf 10000375941) (lf 3440987) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 119852807651368) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082829) (lf 8486484176279750525014) (lf 114912724082829) (lf 114912724082829)) (lf 136904835916005)) (node (node (lf 1695903) (lf 83565568262155) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 102266124582956) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 8560027915313891016712) (lf 14430134467) (lf 14430134467)) (lf 62129856913489)) (node (node (lf 10268893331) (lf 8043483061248158040088) (lf 10268893331) (lf 10268893331)) (node (lf 105015911276715) (lf 1026940568519524404) (lf 105015911276715) (lf 105015911276715)) (node (lf 14899962066) (lf 8560036929110215540756) (lf 14899962066) (lf 14899962066)) (lf 17114783967)) (node (node (lf 10805829783) (lf 774704900767809564) (lf 10805829783) (lf 10805829783)) (node (lf 12027736546106338197510) (lf 131955623329876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772442819) (lf 8560081973902582349860) (lf 15772442819) (lf 15772442819)) (lf 3326241))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 14630469672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 9150666044325327929434) (lf 7449731147) (lf 7449731147)) (lf 131407411962027)) (node (node (lf 11879456909) (lf 11543085063) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 8486484153190006341676) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641470535) (lf 1044936277747367944) (lf 52232641470535) (lf 52232641470535)) (lf 1085498367650955440)) (node (node (lf 88520954929289) (lf 94568200896536) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819325103) (lf 1144040757645852724) (lf 12819325103) (lf 12819325103)) (node (lf 69825364418639) (lf 8191075027137100775446) (lf 69825364418639) (lf 69825364418639)) (lf 139654621692128)) (node (node (lf 123705863954589) (lf 1035913683047710748) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277897) (lf 136354072559706) (lf 13356277897) (lf 13356277897)) (node (lf 1044961022799544484) (lf 909828290939273254) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3244337)))) (node (node (node (node (lf 548883) (lf 3260743) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 139648446742556) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 136355548954736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526567) (lf 1044939579503476798) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112709673787525) (lf 3375473) (lf 112709673787525) (lf 112709673787525)) (node (lf 3020251173) (lf 981902372551442472) (lf 3020251173) (lf 3020251173)) (node (lf 12396716465226540220432) (lf 9150666050922397696102) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 110621361578709332567834702)) (node (node (lf 1220629) (lf 14362402902) (lf 1220629) (lf 1220629)) (node (lf 3557187605) (lf 15301640244) (lf 3557187605) (lf 3557187605)) (node (lf 135804116066455) (lf 8781316788803793485836) (lf 135804116066455) (lf 135804116066455)) (lf 8523800663)) (node (node (lf 85232590957989897410068490) (lf 8412634115505134338072) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 8265096210403906191418) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 127555697704986) (lf 53332689952801) (lf 53332689952801)) (lf 3260685))) (node (node (node (lf 1409359877) (lf 3293521) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 8855464061865049227292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053962173263995074) (lf 8634103163766457532500) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 66528037642343) (lf 1044957171689521246) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 1117019159478976552) (lf 3288719403) (lf 3288719403)) (node (lf 8855446076609906966672) (lf 7305586267904576503816) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 131407411994831)) (node (node (lf 702645114753925252) (lf 16643981323) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16577257623) (lf 1035944469373550644) (lf 16577257623) (lf 16577257623)) (node (lf 2040033) (lf 1044936278015803404) (lf 2040033) (lf 2040033)) (lf 25233924200)) (node (node (lf 87971467526284) (lf 8265123213309972791320) (lf 87971467526284) (lf 87971467526284)) (node (lf 15369674949) (lf 125358016593996) (lf 15369674949) (lf 15369674949)) (node (lf 7181475939) (lf 999900283084193824) (lf 7181475939) (lf 7181475939)) (lf 3293463))) (node (node (node (lf 13221666949) (lf 3244383) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 136347495333928) (lf 22542605918217) (lf 22542605918217)) (node (lf 936861435992506508) (lf 9150593984532266614870) (lf 936861435992506508) (lf 936861435992506508)) (lf 16175145189)) (node (node (lf 1140957193) (lf 10469212171) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 116559775957036) (lf 16040452267) (lf 16040452267)) (node (lf 8043744303020015894674) (lf 8191102041038283653128) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1657386792662138960)) (node (node (lf 14429642899) (lf 8855139800492854706200) (lf 14429642899) (lf 14429642899)) (node (lf 12550815914) (lf 1117012562409111604) (lf 12550815914) (lf 12550815914)) (node (lf 1826911) (lf 936849887495585812) (lf 1826911) (lf 1826911)) (lf 17114587327)) (node (node (lf 14966579351) (lf 954848888546983964) (lf 14966579351) (lf 14966579351)) (node (lf 13893165251) (lf 123159664394326) (lf 13893165251) (lf 13893165251)) (node (lf 55531981545509) (lf 936849888569327652) (lf 55531981545509) (lf 55531981545509)) (lf 3211559))) (node (node (node (lf 9740061023700435124228) (lf 3408231) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129204361732267) (lf 15704342568) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448523) (lf 9371972933313251541088) (lf 14027448523) (lf 14027448523)) (lf 130857656139946)) (node (node (lf 14026940553) (lf 425995) (lf 14026940553) (lf 14026940553)) (node (lf 97318457409680) (lf 8412724198492798189612) (lf 97318457409680) (lf 97318457409680)) (node (lf 12618104422856248672278) (lf 8781695088973470040072) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 811091)) (node (node (lf 10268893321) (lf 981868287690702872) (lf 10268893321) (lf 10268893321)) (node (lf 17114325151) (lf 1117024657037197364) (lf 17114325151) (lf 17114325151)) (node (lf 123710025195735) (lf 8191102048734865047574) (lf 123710025195735) (lf 123710025195735)) (lf 3227907)) (node (node (lf 123705863905425) (lf 102265050841116) (lf 123705863905425) (lf 123705863905425)) (node (lf 1908935) (lf 128657893703776) (lf 1908935) (lf 1908935)) (node (lf 61029942616135) (lf 1071957877524906022) (lf 61029942616135) (lf 61029942616135)) (lf 3309875)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 8412670146501176623132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813212455107) (lf 9150539935839179931724) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407143297191) (lf 1044942878038360132) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 1144031961552699432) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595533) (lf 9372063014101892137072) (lf 132505178595533) (lf 132505178595533)) (lf 110621361578709332299202606)) (node (node (lf 29138736029701) (lf 15033491552) (lf 29138736029701) (lf 29138736029701)) (node (lf 12416606359) (lf 16643981364) (lf 12416606359) (lf 12416606359)) (node (lf 16711868629) (lf 909804095509053452) (lf 16711868629) (lf 16711868629)) (lf 16712130775)) (node (node (lf 2214830107) (lf 8043735262827291246616) (lf 2214830107) (lf 2214830107)) (node (lf 11953940561512599404548) (lf 8265105217603160948794) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101321425) (lf 6494001599448057430048) (lf 15101321425) (lf 15101321425)) (lf 3211535))) (node (node (node (lf 2483134469) (lf 3424597) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 11543085096) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 8855473099850629562452) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454227497) (lf 8781650089261079969866) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1187975) (lf 3383707) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 1117024657037197352) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 6125039683181291503624) (lf 6107619411) (lf 6107619411)) (lf 140203773452463)) (node (node (lf 954848892909928580) (lf 1035944471588290644) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107986675349635222) (lf 1144030862041055284) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1794139) (lf 8191029990041315360788) (lf 1794139) (lf 1794139)) (lf 16712016057)) (node (node (lf 4228128799) (lf 8412724187497681911832) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 136353133035596) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913024035) (lf 8560289137286418513952) (lf 6913024035) (lf 6913024035)) (lf 3244315))) (node (node (node (lf 73735) (lf 3375457) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 1008908577555300392) (lf 57727112241161) (lf 57727112241161)) (node (lf 114362968211596) (lf 9150639020528540401750) (lf 114362968211596) (lf 114362968211596)) (lf 61030076604459)) (node (node (lf 2214731785) (lf 327691) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 125355869110316) (lf 1450033) (lf 1450033)) (node (lf 186922681647124) (lf 828759097586614280) (lf 186922681647124) (lf 186922681647124)) (lf 132507192074417)) (node (node (lf 18143619768341) (lf 10200875032) (lf 18143619768341) (lf 18143619768341)) (node (lf 483357) (lf 1117015860944044084) (lf 483357) (lf 483357)) (node (lf 69825498701911) (lf 8191246162823429537812) (lf 69825498701911) (lf 69825498701911)) (lf 140203773386943)) (node (node (lf 53328528777241) (lf 94568469331996) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503843527) (lf 131955757547606) (lf 15503843527) (lf 15503843527)) (node (lf 1603336999258325028) (lf 7674737337554715590692) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3326247))) (node (node (node (lf 10268778629) (lf 3342697) (lf 10268778629) (lf 10268778629)) (node (lf 102816082649251) (lf 954875276826345512) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198023) (lf 8855491120846208843872) (lf 13893198023) (lf 13893198023)) (lf 62129856929895)) (node (node (lf 7674638256168252833928) (lf 126452897726516) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 131953275027600) (lf 8855473077860397006892) (lf 131953275027600) (lf 131953275027600)) (node (lf 14967038151) (lf 6051198665889813790732) (lf 14967038151) (lf 14967038151)) (lf 2023651)) (node (node (lf 10805780629) (lf 1143997876691959832) (lf 10805780629) (lf 10805780629)) (node (lf 5033730115) (lf 116560715481146) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612375) (lf 999900282413105174) (lf 140202699612375) (lf 140202699612375)) (lf 3482023)) (node (node (lf 1008894837821505680) (lf 9150422815860589019164) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15638077637) (lf 126459138850916) (lf 15638077637) (lf 15638077637)) (node (lf 108203214782563847118798918) (lf 1044936280029069354) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211583))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 119857237147676) (lf 2885984291) (lf 2885984291)) (node (lf 1712265) (lf 128658296356966) (lf 1712265) (lf 1712265)) (node (lf 135805726957799) (lf 936849889374634032) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 352267) (lf 3506539) (lf 352267) (lf 352267)) (node (lf 1053944579064430763) (lf 1144026463994478632) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16040845519) (lf 8855473108646722584676) (lf 16040845519) (lf 16040845519)) (lf 69826572574799)) (node (node (lf 3422773267) (lf 12482723851) (lf 3422773267) (lf 3422773267)) (node (lf 11289668610479358230546) (lf 1080966172666970164) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 16577650839) (lf 7010429357724455305228) (lf 16577650839) (lf 16577650839)) (lf 1728691)) (node (node (lf 10805780617) (lf 123155503644696) (lf 10805780617) (lf 10805780617)) (node (lf 15235326147) (lf 126456320278586) (lf 15235326147) (lf 15235326147)) (node (lf 9371954918371161194702) (lf 747685501624123418) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3227913))) (node (node (node (lf 1597575) (lf 3391821) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 8265105201110486532124) (lf 55528894308389) (lf 55528894308389)) (node (lf 129207314784459) (lf 9372062994310682837068) (lf 129207314784459) (lf 129207314784459)) (node (lf 9076843046387410583718) (lf 1071965575314260038) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 918820095555379332) (lf 3252619) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318390243469) (lf 1144037459110920232) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 8559919828922833928200) (lf 14027432081) (lf 14027432081)) (lf 132507192090799)) (node (node (lf 86321931657363) (lf 15436144742) (lf 86321931657363) (lf 86321931657363)) (node (lf 16577405095) (lf 1008918473160097844) (lf 16577405095) (lf 16577405095)) (node (lf 1761433) (lf 828755799320117260) (lf 1761433) (lf 1761433)) (lf 16577781975)) (node (node (lf 2214830093) (lf 8043744270026546003992) (lf 2214830093) (lf 2214830093)) (node (lf 15369543875) (lf 9371981919621785370682) (lf 15369543875) (lf 15369543875)) (node (lf 15101321377) (lf 828755800662294560) (lf 15101321377) (lf 15101321377)) (lf 3178773))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794660253702) (lf 426024) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1495237412451287052) (lf 9372026969911710318676) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 13282196226605860044840)) (node (node (lf 1433735) (lf 9060024331) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 1008900880973856812) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 6125057697579801018376) (lf 14295916739) (lf 14295916739)) (lf 9372026984762097385646)) (node (node (lf 84023517438318590189256710) (lf 85772107743256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228341803) (lf 1117010363385823284) (lf 4228341803) (lf 4228341803)) (node (lf 1558295504352788506) (lf 6494001592850987663380) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 1720444884563509310)) (node (node (lf 4228112407) (lf 9150638986443679940632) (lf 4228112407) (lf 4228112407)) (node (lf 56630687883331) (lf 125358553464916) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772475619) (lf 828755800930730020) (lf 15772475619) (lf 15772475619)) (lf 3211553))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 13690830888) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 8486511200076538052698) (lf 7449747535) (lf 7449747535)) (lf 1630361895557480490)) (node (node (lf 5436219409) (lf 128649974317063) (lf 5436219409) (lf 5436219409)) (node (lf 62125695639569) (lf 139649520484396) (lf 62125695639569) (lf 62125695639569)) (node (lf 14295802005) (lf 909828288926007304) (lf 14295802005) (lf 14295802005)) (lf 16175145137)) (node (node (lf 84122774184073) (lf 1116976278524985368) (lf 84122774184073) (lf 84122774184073)) (node (lf 1432179320012783646) (lf 1053968763756265524) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 69825364451415) (lf 101165136298006) (lf 69825364451415) (lf 69825364451415)) (lf 2040049)) (node (node (lf 10625756950164884652048) (lf 981870486713958428) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14027382981) (lf 126458467762266) (lf 14027382981) (lf 14027382981)) (node (lf 128108474179749) (lf 855785095410728998) (lf 128108474179749) (lf 128108474179749)) (lf 3309867)))) (node (node (node (node (lf 286731) (lf 3162439) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 128653330300956) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 131957099724906) (lf 1663051) (lf 1663051)) (node (lf 135805324288167) (lf 8781695110963702595632) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 1053958868151468072) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395921) (lf 9372026978707803340900) (lf 53331750395921) (lf 53331750395921)) (lf 69826438324271)) (node (node (lf 12013723795) (lf 14227767303) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 14362001460) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 7674512144379207122956) (lf 135804653068487) (lf 135804653068487)) (lf 8121147495)) (node (node (lf 85231410240267290920763402) (lf 131951596797976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 139650460008506) (lf 14161633475) (lf 14161633475)) (node (lf 9371954918370892693662) (lf 107764488110106) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3178765))) (node (node (node (lf 873787397950718084) (lf 3211601) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565637) (lf 9371927859933582409756) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982156300482) (lf 8265123246295321624660) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129454243941) (lf 999913478834339920) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (node (lf 95119165653132) (lf 1144039658134208552) (lf 95119165653132) (lf 95119165653132)) (node (lf 15101206673) (lf 8191020976244990836744) (lf 15101206673) (lf 15101206673)) (lf 140203907735759)) (node (node (lf 117108525703317) (lf 16107233392) (lf 117108525703317) (lf 117108525703317)) (node (lf 12013854871) (lf 981901273039798324) (lf 12013854871) (lf 12013854871)) (node (lf 2040021) (lf 909828289194442764) (lf 2040021) (lf 2040021)) (lf 206716307161192)) (node (node (lf 10738704532) (lf 8855401009271242670104) (lf 10738704532) (lf 10738704532)) (node (lf 14295867589) (lf 117661435084876) (lf 14295867589) (lf 14295867589)) (node (lf 15101206689) (lf 891813892027105312) (lf 15101206689) (lf 15101206689)) (lf 3211543))) (node (node (node (lf 11074117765) (lf 3473755) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 123151745187880) (lf 15503581351) (lf 15503581351)) (node (lf 112713566560397) (lf 9150566962934502342742) (lf 112713566560397) (lf 112713566560397)) (lf 15638257893)) (node (node (lf 1695919) (lf 10201653272) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 8633913990591875072044) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 8781388844198808289288) (lf 14430134419) (lf 14430134419)) (lf 62129856913457)) (node (node (lf 10671562903) (lf 8264843990133075312664) (lf 10671562903) (lf 10671562903)) (node (lf 104466155454634) (lf 1035947767908483124) (lf 104466155454634) (lf 104466155454634)) (node (lf 14899962058) (lf 828755799856988180) (lf 14899962058) (lf 14899962058)) (lf 17114783935)) (node (node (lf 12819112095) (lf 85765396955164) (lf 12819112095) (lf 12819112095)) (node (lf 12027736550504384708614) (lf 136353669906516) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772442787) (lf 8781442902787499622436) (lf 15772442787) (lf 15772442787)) (lf 3195173))) (node (node (node (lf 22541666230281) (lf 3457381) (lf 22541666230281) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 15033172008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 9372063002007264231514) (lf 6375989319) (lf 6375989319)) (lf 131407411765419)) (node (node (lf 14026940557) (lf 11543085067) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 8634058105779951190060) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 65427317907527) (lf 1071957875511640072) (lf 65427317907527) (lf 65427317907527)) (lf 974947)) (node (node (lf 101715631349911) (lf 7822194189957278826520) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819325087) (lf 1080992560946430004) (lf 12819325087) (lf 12819325087)) (node (lf 105784551419033653416149022) (lf 828752501456273430) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162371)) (node (node (lf 88521223381137) (lf 1080949679992504348) (lf 88521223381137) (lf 88521223381137)) (node (lf 1712327) (lf 139652607492186) (lf 1712327) (lf 1712327)) (node (lf 125909249589412) (lf 936849888703545382) (lf 125909249589412) (lf 125909249589412)) (lf 3260721)))) (node (node (node (node (lf 548899) (lf 3293511) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 8633995046589074866204) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 139654083887216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 127008828350631) (lf 909834889216999492) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293082253) (lf 3408241) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741897609229) (lf 1053959967663112232) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078771728) (lf 9372063008604333998182) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 110621361578709332567834670)) (node (node (lf 29138736029715) (lf 14630469639) (lf 29138736029715) (lf 29138736029715)) (node (lf 3557072917) (lf 15435874356) (lf 3557072917) (lf 3557072917)) (node (lf 9076798001593970114710) (lf 828744804203675660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7986798679)) (node (node (lf 1286173) (lf 8486421091800106762264) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 8855392020763685584954) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556818512) (lf 6125057710773940551712) (lf 193520556818512) (lf 193520556818512)) (lf 3293453))) (node (node (node (lf 2483101701) (lf 3342673) (lf 2483101701) (lf 2483101701)) (node (lf 125355399856260) (lf 8855491083462813499420) (lf 125355399856260) (lf 125355399856260)) (node (lf 1053962173398212802) (lf 9150611997831264501844) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129454243881) (lf 1071978769453793374) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 647199) (lf 3219847) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 1080992560946429992) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 8191029983444245594120) (lf 1728595) (lf 1728595)) (lf 131407411994799)) (node (node (lf 7822122132367603810436) (lf 17046757502) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855785096216887446) (lf 1053958868151468084) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1843353) (lf 7674737324360576057356) (lf 1843353) (lf 1843353)) (lf 2040055)) (node (node (lf 1302559) (lf 8855419023669752184856) (lf 1302559) (lf 1302559)) (node (lf 14295801989) (lf 126457528238156) (lf 14295801989) (lf 14295801989)) (node (lf 6778806339) (lf 1044936279357980704) (lf 6778806339) (lf 6778806339)) (lf 3326231))) (node (node (node (lf 13221798021) (lf 3277151) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 139646432870440) (lf 57727112241189) (lf 57727112241189)) (node (lf 936861435992506508) (lf 9371972927815693402198) (lf 936861435992506508) (lf 936861435992506508)) (lf 16712016101)) (node (node (lf 2214731789) (lf 3489988615) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 117659287601196) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 8560036922513145774088) (lf 1744981) (lf 1744981)) (lf 1657386792662138928)) (node (node (lf 14429708439) (lf 9371648634557661675544) (lf 14429708439) (lf 14429708439)) (node (lf 104466155454634) (lf 1144034160575987764) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332690034775) (lf 999900282278887444) (lf 53332690034775) (lf 53332690034775)) (lf 140204310388959)) (node (node (lf 14966841503) (lf 1053928081825529884) (lf 14966841503) (lf 14966841503)) (node (lf 14430036163) (lf 125358687682646) (lf 14430036163) (lf 14430036163)) (node (lf 57731139018789) (lf 999900283352629284) (lf 57731139018789) (lf 57731139018789)) (lf 3227943))) (node (node (node (lf 9740061028098481635332) (lf 3424615) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 102815948431523) (lf 16107044904) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 8634112177562782056544) (lf 14027448519) (lf 14027448519)) (lf 130857655943338)) (node (node (lf 11879587985) (lf 112159246352436) (lf 11879587985) (lf 11879587985)) (node (lf 131953275027628) (lf 8486511174787770613804) (lf 131953275027628) (lf 131953275027628)) (node (lf 12618104419007622332438) (lf 5534689831825006821388) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 811059)) (node (node (lf 12416393367) (lf 1026904284635496472) (lf 12416393367) (lf 12416393367)) (node (lf 1144019321196232862) (lf 1144046255204073524) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123710025195727) (lf 828759098526138390) (lf 123710025195727) (lf 123710025195727)) (lf 3252619)) (node (node (lf 725166411895472272) (lf 7822257242551085383708) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1630345) (lf 131956428636256) (lf 1630345) (lf 1630345)) (node (lf 61029942616103) (lf 8781695105466144456742) (lf 61029942616103) (lf 61029942616103)) (lf 3391797)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 8486457122796149047324) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 9150548943038434689100) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805189808295) (lf 1071964475802632260) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112710479093893) (lf 3506545) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288702989) (lf 1117012562409111592) (lf 3288702989) (lf 3288702989)) (node (lf 15101206735) (lf 5460866824533992112136) (lf 15101206735) (lf 15101206735)) (lf 110621361574202983892762670)) (node (node (lf 46732801155093) (lf 15033171979) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819308711) (lf 17046683700) (lf 12819308711) (lf 12819308711)) (node (lf 14430150809) (lf 828750301761896460) (lf 14430150809) (lf 14430150809)) (lf 2040055)) (node (node (lf 15944730714125) (lf 8412670144302153367576) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940565910645915652) (lf 8265123232001670463546) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1843423) (lf 828753601639006240) (lf 1843423) (lf 1843423)) (lf 3244303))) (node (node (node (lf 4630618117) (lf 3473749) (lf 4630618117) (lf 4630618117)) (node (lf 56628003282983) (lf 1008900880973791272) (lf 56628003282983) (lf 56628003282983)) (node (lf 42336231399437) (lf 9371981933915436531796) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500738601) (lf 8781650092559614853200) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1302673) (lf 3408255) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 1144046255204073512) (lf 4228243499) (lf 4228243499)) (node (lf 5839151123) (lf 6493974564656153624584) (lf 5839151123) (lf 5839151123)) (lf 9372026984762366017742)) (node (node (lf 954848893111279748) (lf 1053959967663112203) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1107989974287171734) (lf 981902372551442484) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 52232909840411) (lf 101165002080276) (lf 52232909840411) (lf 52232909840411)) (lf 2089087)) (node (node (lf 6375612447) (lf 9371954879332323426328) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 139651667968076) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 6494001601647080685604) (lf 15504023779) (lf 15504023779)) (lf 3277083))) (node (node (node (lf 188423) (lf 3408225) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 1026922976333217832) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 9150666042126304673878) (lf 1695823) (lf 1695823)) (lf 58830516477995)) (node (node (lf 3288473609) (lf 112155286634503) (lf 3288473609) (lf 3288473609)) (node (lf 26941189365801) (lf 126455380754476) (lf 26941189365801) (lf 26941189365801)) (node (lf 1531270608053633044) (lf 8560081958509419560968) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16175194321)) (node (node (lf 13745439023113) (lf 954846689523728408) (lf 13745439023113) (lf 13745439023113)) (node (lf 434221) (lf 1144037459110920244) (lf 434221) (lf 434221)) (node (lf 53332690001951) (lf 7674755343157132083220) (lf 53332690001951) (lf 53332690001951)) (lf 1148553160883421374)) (node (node (lf 53328528777233) (lf 7822194192156302082076) (lf 53328528777233) (lf 53328528777233)) (node (lf 15503909063) (lf 136353804124246) (lf 15503909063) (lf 15503909063)) (node (lf 1603338648727093284) (lf 8781695104366632828964) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3162411))) (node (node (node (lf 10268844169) (lf 3359083) (lf 10268844169) (lf 10268844169)) (node (lf 129205167055019) (lf 981896874993221672) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972619) (lf 9150639026026098540640) (lf 14966972619) (lf 14966972619)) (lf 69826572574827)) (node (node (lf 1204243) (lf 128651921014836) (lf 1204243) (lf 1204243)) (node (lf 131953275011216) (lf 9371999926323713490988) (lf 131953275011216) (lf 131953275011216)) (node (lf 16577716439) (lf 6124985642184786214924) (lf 16577716439) (lf 16577716439)) (lf 2023635)) (node (node (lf 101715094446217) (lf 102264782405656) (lf 101715094446217) (lf 101715094446217)) (node (lf 5033746499) (lf 117660227125306) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099679) (lf 1044936278686892054) (lf 122610245099679) (lf 122610245099679)) (lf 3514795)) (node (node (lf 1008894837821472912) (lf 9371783744745506291740) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1908933) (lf 128658162139236) (lf 1908933) (lf 1908933)) (node (lf 108203214782563847118798886) (lf 1071957877793341482) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244351))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 123155772080156) (lf 2886000675) (lf 2886000675)) (node (lf 15638077577) (lf 131956831289446) (lf 15638077577) (lf 15638077577)) (node (lf 131407277777095) (lf 999900284157935664) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 614411) (lf 3162479) (lf 614411) (lf 614411)) (node (lf 1053944578930204834) (lf 963886874261880872) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8781650092566125297862) (lf 9150621013826612281444) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69826572574767)) (node (node (lf 10134659219) (lf 13690830855) (lf 10134659219) (lf 10134659219)) (node (lf 1532083) (lf 1144016568389681204) (lf 1532083) (lf 1532083)) (node (lf 122609976631495) (lf 7231790286609372577804) (lf 122609976631495) (lf 122609976631495)) (lf 135255098540210)) (node (node (lf 12416458905) (lf 125354526933016) (lf 12416458905) (lf 12416458905)) (node (lf 13624729795) (lf 128655343566906) (lf 13624729795) (lf 13624729795)) (node (lf 8265145767599913156766) (lf 101165807435802) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260681))) (node (node (node (lf 1335443) (lf 3457357) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 9371909845535072895004) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416439491) (lf 8043744303011894837332) (lf 120410416439491) (lf 120410416439491)) (node (lf 9076870068535266164902) (lf 936859785516154954) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891648401540) (lf 3375481) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 792728653582860428) (lf 1035953265466703912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353741) (lf 6124985639985762959368) (lf 132506252353741) (lf 132506252353741)) (lf 140203907735783)) (node (node (lf 117108257235091) (lf 15435874315) (lf 117108257235091) (lf 117108257235091)) (node (lf 16577405079) (lf 1117004865827602484) (lf 16577405079) (lf 16577405079)) (node (lf 16711868569) (lf 8560081960708442816524) (lf 16711868569) (lf 16711868569)) (lf 2023655)) (node (node (lf 1946329101) (lf 8265105198911463276568) (lf 1946329101) (lf 1946329101)) (node (lf 117111747289283) (lf 9371999934020294885434) (lf 117111747289283) (lf 117111747289283)) (node (lf 1843409) (lf 828759099197227040) (lf 1843409) (lf 1843409)) (lf 3195157))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 112155286732840) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495239061920055308) (lf 9372062998708729348180) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 13282196226605860028456)) (node (node (lf 1695879) (lf 1105931) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 1053936877918650412) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 6493992579054663139336) (lf 14295916691) (lf 14295916691)) (lf 9372022478413690945710)) (node (node (lf 10256777031044749778950) (lf 7822122132363240767512) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 34638576115755) (lf 1144031961552699444) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245066955) (lf 828753600833699860) (lf 122610245066955) (lf 122610245066955)) (lf 1720444884026638398)) (node (node (lf 6375596055) (lf 9150666008041444212760) (lf 6375596055) (lf 6375596055)) (node (lf 56630687948871) (lf 126458065109076) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007363) (lf 828759099465662500) (lf 15504007363) (lf 15504007363)) (lf 3244321))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 14227767336) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 9150593986731289870426) (lf 5302214727) (lf 5302214727)) (lf 13355938164155175485482)) (node (node (lf 9731940489) (lf 131948911853579) (lf 9731940489) (lf 9731940489)) (node (lf 11215841098488869093392) (lf 8043699245025388494892) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 117112082825364) (lf 936849886690279432) (lf 117112082825364) (lf 117112082825364)) (lf 132506789224625)) (node (node (lf 101715094462613) (lf 1143997876691861528) (lf 101715094462613) (lf 101715094462613)) (node (lf 1432213954964602910) (lf 1080990361923141684) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 69825364451407) (lf 6125039690877872898070) (lf 69825364451407) (lf 69825364451407)) (lf 2040033)) (node (node (lf 10625756950164884619280) (lf 1008892084880834588) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630405) (lf 128657491050586) (lf 1630405) (lf 1630405)) (node (lf 127558718603460) (lf 882806693175001126) (lf 127558718603460) (lf 127558718603460)) (lf 3178801)))) (node (node (node (node (lf 548875) (lf 3211591) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 131951865233436) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 136355146301546) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608413863) (lf 936853188446388286) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000834017446539126980612) (lf 3309935) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288703019) (lf 1117009263874179112) (lf 3288703019) (lf 3288703019)) (node (lf 62128917192721) (lf 9150639029324633423974) (lf 62128917192721) (lf 62128917192721)) (lf 69826438291535)) (node (node (lf 14161207443) (lf 14228185172) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 14630469684) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 8191020978444014092300) (lf 122609976533143) (lf 122609976533143)) (lf 8121147479)) (node (node (lf 85232590831888008332066826) (lf 136349643374616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 7822338323837052616762) (lf 15235375299) (lf 15235375299)) (node (lf 9371950412022486253726) (lf 114361557975066) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3195149))) (node (node (node (lf 1089541) (lf 3244369) (lf 1089541) (lf 1089541)) (node (lf 94569074278532) (lf 8634085118581622439964) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053955576194228418) (lf 9371927890719907987540) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 66527500755045) (lf 1044949475108126800) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385035) (lf 3473785) (lf 385035) (lf 385035)) (node (lf 96768634421388) (lf 1053968763756265512) (lf 96768634421388) (lf 96768634421388)) (node (lf 16174948497) (lf 8559955857719852957704) (lf 16174948497) (lf 16174948497)) (lf 140203907735727)) (node (node (lf 117108257235077) (lf 16107044875) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819161239) (lf 1008922871206674484) (lf 12819161239) (lf 12819161239)) (node (lf 1745049) (lf 936849886958714892) (lf 1745049) (lf 1745049)) (lf 206716307161192)) (node (node (lf 10738704524) (lf 9150548914451132366872) (lf 10738704524) (lf 10738704524)) (node (lf 15369609413) (lf 119860458373196) (lf 15369609413) (lf 15369609413)) (node (lf 1859683) (lf 909828290536620064) (lf 1859683) (lf 1859683)) (lf 3227927))) (node (node (node (lf 13221601413) (lf 3490139) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583015338118) (lf 125351036878888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 8412724221582542372950) (lf 114912724033677) (lf 114912724033677)) (lf 16175145191)) (node (node (lf 927837191354318982) (lf 85764591550471) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745452199) (lf 9371783753541599313964) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 6494001586253917896712) (lf 14698569923) (lf 14698569923)) (lf 62129856716849)) (node (node (lf 14429659287) (lf 8412417942723020161048) (lf 14429659287) (lf 14429659287)) (node (lf 12752216242) (lf 1053962166686400564) (lf 12752216242) (lf 12752216242)) (node (lf 14698561738) (lf 828759098391920660) (lf 14698561738) (lf 14698561738)) (lf 17114718431)) (node (node (lf 14966595743) (lf 837755296490520604) (lf 14966595743) (lf 14966595743)) (node (lf 12027736550504854511622) (lf 139652204838996) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8634112179769926238370) (lf 882806693040783396) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227941))) (node (node (node (lf 79790579942186610048679940) (lf 3506533) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884532267569981440010) (lf 15301640232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 8855464099248444571744) (lf 7449731143) (lf 7449731143)) (lf 129207851638955)) (node (node (lf 10805715081) (lf 425991) (lf 10805715081) (lf 10805715081)) (node (lf 132503030849709) (lf 8855419034664868462636) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641372183) (lf 8191246156226359771144) (lf 52232641372183) (lf 52232641372183)) (lf 974931)) (node (node (lf 10805780631) (lf 8412490000317058220056) (lf 10805780631) (lf 10805780631)) (node (lf 17114325179) (lf 1117021358502264884) (lf 17114325179) (lf 17114325179)) (node (lf 105785658228184424664121374) (lf 7674584207470803320854) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3187075)) (node (node (lf 123705863938201) (lf 1116978477548339228) (lf 123705863938201) (lf 123705863938201)) (node (lf 15638077639) (lf 125359358771296) (lf 15638077639) (lf 15638077639)) (node (lf 127558718357668) (lf 999900283486847014) (lf 127558718357668) (lf 127558718357668)) (lf 3309873)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 7896161312436369653788) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 139654620758136) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805726941383) (lf 936856486981271620) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112710479126669) (lf 3441009) (lf 112710479126669) (lf 112710479126669)) (node (lf 3020251149) (lf 1080981565829988392) (lf 3020251149) (lf 3020251149)) (node (lf 12396716473473078755344) (lf 9150666053121420951658) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 110620845065368920025317422)) (node (node (lf 29139004497941) (lf 14630838362) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387137825643986964) (lf 15704342580) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101255893) (lf 765688905285713932) (lf 15101255893) (lf 15101255893)) (lf 17114800375)) (node (node (lf 18143888236565) (lf 8855355973274968883224) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505150469) (lf 9371900854828492554298) (lf 55530505150469) (lf 55530505150469)) (node (lf 193520556818464) (lf 6493992592248802672672) (lf 193520556818464) (lf 193520556818464)) (lf 3326221))) (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 9372062967922403770396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 9371972926716181774420) (lf 1679437) (lf 1679437)) (node (lf 66527500754985) (lf 1071984267011932264) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647215) (lf 3416479) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 1117021358502264872) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 101164196773896) (lf 5839167571) (lf 5839167571)) (lf 140203773485263)) (node (node (lf 954848893111279762) (lf 17046683659) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1107989974287270054) (lf 1080980466318344244) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 2039961) (lf 8560289126291302236172) (lf 2039961) (lf 2039961)) (lf 2040041)) (node (node (lf 2214846491) (lf 9150566928849641881624) (lf 2214846491) (lf 2214846491)) (node (lf 15369543813) (lf 128656551526476) (lf 15369543813) (lf 15369543813)) (node (lf 6778806307) (lf 1071957877122252832) (lf 6778806307) (lf 6778806307)) (lf 3162395))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 12482723880) (lf 26940786663433) (lf 26940786663433)) (node (lf 114362968260748) (lf 9150621006130030886998) (lf 114362968260748) (lf 114362968260748)) (lf 1117024664621465828)) (node (node (lf 3288473613) (lf 327687) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 119858310889516) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 8781397851398063046664) (lf 46734814781461) (lf 46734814781461)) (lf 1657386792259289136)) (node (node (lf 7895918115861830975622) (lf 774702701744554008) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 483381) (lf 1026943867054456884) (lf 483381) (lf 483381)) (node (lf 69825498701915) (lf 1044936278552674324) (lf 69825498701915) (lf 69825498701915)) (lf 140204310388927)) (node (node (lf 999903581619609750) (lf 1144000075715117084) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 15503777987) (lf 126458199326806) (lf 15503777987) (lf 15503777987)) (node (lf 1603338648727339076) (lf 1044936279626416164) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3260711))) (node (node (node (lf 9740061028098951421958) (lf 3457383) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 129204227498147) (lf 16643981352) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966989007) (lf 8855473106447699329120) (lf 14966989007) (lf 14966989007)) (lf 129207784521898)) (node (node (lf 14027071633) (lf 119855827861556) (lf 14027071633) (lf 14027071633)) (node (lf 1080961229026328720) (lf 8855464070661142249516) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134471) (lf 666609712409772044) (lf 14430134471) (lf 14430134471)) (lf 679987)) (node (node (lf 88520954912905) (lf 1035911484024455192) (lf 88520954912905) (lf 88520954912905)) (node (lf 1597507) (lf 1144050653250650164) (lf 1597507) (lf 1597507)) (node (lf 123710025195679) (lf 882806692101259286) (lf 123710025195679) (lf 123710025195679)) (lf 3318163)) (node (node (lf 8264866511433774596240) (lf 8264979100320919928860) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15637995657) (lf 136354475212896) (lf 15637995657) (lf 15637995657)) (node (lf 57731273252903) (lf 828759099868315690) (lf 57731273252903) (lf 57731273252903)) (lf 3473717)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 8855392004271011168284) (lf 55528894275619) (lf 55528894275619)) (node (lf 129206509478091) (lf 9150593979034708475980) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870068535266394310) (lf 936857586492899398) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112711552835717) (lf 3359091) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 1026943867054456872) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948559) (lf 6124949611188743929864) (lf 16174948559) (lf 16174948559)) (lf 132507192090855)) (node (node (lf 46732801187861) (lf 15301640199) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819308695) (lf 954875276826345524) (lf 12819308695) (lf 12819308695)) (node (lf 1843415) (lf 6494001588452941152268) (lf 1843415) (lf 1843415)) (lf 17114783975)) (node (node (lf 1946378261) (lf 8486457120597125791768) (lf 1946378261) (lf 1946378261)) (node (lf 11953940565911115702276) (lf 8855419042361449857082) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15101321377) (lf 7674593220167616217120) (lf 15101321377) (lf 15101321377)) (lf 3260687))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (node (lf 10846892702916925472774) (lf 1026915279751708712) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 44535388872717) (lf 8855491114249139077204) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642281) (lf 8781695136252470034526) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1433745) (lf 3441023) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 1144050653250650152) (lf 7449468971) (lf 7449468971)) (node (lf 6107586579) (lf 828750301493461000) (lf 6107586579) (lf 6107586579)) (lf 9372026984762366017710)) (node (node (lf 1237015) (lf 1035947770123173978) (lf 1237015) (lf 1237015)) (node (lf 1107989973884518550) (lf 1008923970718318644) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1558297154224275530) (lf 828750302298767380) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 69826438225983)) (node (node (lf 2080595991) (lf 8486529178191163850776) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 117661971955796) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772459235) (lf 828753601907441700) (lf 15772459235) (lf 15772459235)) (lf 3293467))) (node (node (node (lf 319495) (lf 3440993) (lf 319495) (lf 319495)) (node (lf 57727649128485) (lf 1053944574500093992) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465227) (lf 9372026971011221946454) (lf 5436465227) (lf 5436465227)) (lf 1630363545429098570)) (node (node (lf 5435957257) (lf 116553870016519) (lf 5435957257) (lf 5435957257)) (node (lf 62125695688745) (lf 128654404042796) (lf 62125695688745) (lf 62125695688745)) (node (lf 186922681532436) (lf 8781442887394336833544) (lf 186922681532436) (lf 186922681532436)) (lf 16175194289)) (node (node (lf 18143619768329) (lf 963853888912687128) (lf 18143619768329) (lf 18143619768329)) (node (lf 434205) (lf 1080989262411497524) (lf 434205) (lf 434205)) (node (lf 69825498701903) (lf 8191264177221939052564) (lf 69825498701903) (lf 69825498701903)) (lf 2089209)) (node (node (lf 53328528744465) (lf 9371720694350722990108) (lf 53328528744465) (lf 53328528744465)) (node (lf 127008023044291) (lf 139652339056726) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108474425541) (lf 828755801064947750) (lf 128108474425541) (lf 128108474425541)) (lf 3195179))) (node (node (node (lf 684626317392527492) (lf 3391851) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129205167022243) (lf 1035940071326973992) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714443) (lf 9371999954911015813216) (lf 16040714443) (lf 16040714443)) (lf 62129856929871)) (node (node (lf 1543675923) (lf 139647037456436) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 9150666019036560490540) (lf 1466419) (lf 1466419)) (node (lf 14967038103) (lf 6272559594774731063308) (lf 14967038103) (lf 14967038103)) (lf 2023603)) (node (node (lf 10268876937) (lf 8486340027006813945880) (lf 10268876937) (lf 10268876937)) (node (lf 13356277955) (lf 119859250413626) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612367) (lf 1071957876451164182) (lf 140202699612367) (lf 140202699612367)) (lf 3383707)) (node (node (lf 1008894837687255184) (lf 112160655638556) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1613961) (lf 131956697071716) (lf 1613961) (lf 1613961)) (node (lf 131407277777123) (lf 8560289142783976652842) (lf 131407277777123) (lf 131407277777123)) (lf 3277119))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 125354795368476) (lf 11208532131) (lf 11208532131)) (node (lf 1908873) (lf 136354877866086) (lf 1908873) (lf 1908873)) (node (lf 131407277777063) (lf 1044936280431722544) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155085) (lf 3244399) (lf 1155085) (lf 1155085)) (node (lf 1053944579064422562) (lf 981901273039798312) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1712209) (lf 9371999957110039068772) (lf 1712209) (lf 1712209)) (lf 69826438324327)) (node (node (lf 12013707411) (lf 13691314252) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 13690830900) (lf 1466531) (lf 1466531)) (node (lf 122609976631447) (lf 7305577262904345001996) (lf 122609976631447) (lf 122609976631447)) (lf 2023543)) (node (node (lf 12416393353) (lf 126454038577176) (lf 12416393353) (lf 12416393353)) (node (lf 14161600707) (lf 131953878499386) (lf 14161600707) (lf 14161600707)) (node (lf 9371954918371161194654) (lf 101166210138138) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3490125) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 8265123215508996046876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314800843) (lf 8265105231896812109908) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870067985174806694) (lf 999910180299456586) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 3408249) (lf 253969) (lf 253969)) (node (lf 96768634470564) (lf 1080989262411497512) (lf 96768634470564) (lf 96768634470564)) (node (lf 132505178579089) (lf 6493920521460625080328) (lf 132505178579089) (lf 132505178579089)) (lf 132507192058063)) (node (node (lf 117108525670547) (lf 15704580202) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819259559) (lf 1144026463994478644) (lf 12819259559) (lf 12819259559)) (node (lf 1843413) (lf 882806691430170636) (lf 1843413) (lf 1843413)) (lf 2023639)) (node (node (lf 88521223348365) (lf 8412679151501408124952) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311491) (lf 9372026955618059157562) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101206689) (lf 8560081971703559094304) (lf 15101206689) (lf 15101206689)) (lf 3227925))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 11745419427) (lf 116553870114856) (lf 11745419427) (lf 11745419427)) (node (lf 114912724082885) (lf 8412697199984778100822) (lf 114912724082885) (lf 114912724082885)) (lf 132506789404901)) (node (node (lf 1433759) (lf 83571943735320) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 1144008871808237612) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 828752500516749320) (lf 14698602707) (lf 14698602707)) (lf 1974385)) (node (node (lf 10256777031044682629126) (lf 7895909108658213191704) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 1008926169741606964) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244874) (lf 8191102047635353419796) (lf 122060489244874) (lf 122060489244874)) (lf 17114783983)) (node (node (lf 6375858207) (lf 9372026936926361485336) (lf 6375858207) (lf 6375858207)) (node (lf 12027664488512300269574) (lf 128657088397396) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15504007331) (lf 7305703376888051138596) (lf 15504007331) (lf 15504007331)) (lf 3277089))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (node (lf 32438747488291) (lf 14362001448) (lf 32438747488291) (lf 32438747488291)) (node (lf 6375989323) (lf 9371972930014716657754) (lf 6375989323) (lf 6375989323)) (lf 131407411962059)) (node (node (lf 10805715085) (lf 139646432772103) (lf 10805715085) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 8043744281021662281772) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 999900281473581064) (lf 1761367) (lf 1761367)) (lf 16174948529)) (node (node (lf 10268893333) (lf 774702702281457688) (lf 10268893333) (lf 10268893333)) (node (lf 11732696719070832476190) (lf 1117019159478976564) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825364451359) (lf 828750302432985110) (lf 69825364451359) (lf 69825364451359)) (lf 1974497)) (node (node (lf 88521357631641) (lf 1026906483658752028) (lf 88521357631641) (lf 88521357631641)) (node (lf 15637995717) (lf 131956025983066) (lf 15637995717) (lf 15637995717)) (node (lf 127558718603428) (lf 891813892429758502) (lf 127558718603428) (lf 127558718603428)) (lf 3211569)))) (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 136349911810076) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 139653681234026) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143526599) (lf 999903583229689918) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000834017453136398098442) (lf 3342703) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131661) (lf 1144030862041055272) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502292496) (lf 9371999958209550696550) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 69826438291503)) (node (node (lf 945853788350218387) (lf 14227767307) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3557187621) (lf 15033172020) (lf 3557187621) (lf 3557187621)) (node (lf 135804653068439) (lf 8559955859918876213260) (lf 135804653068439) (lf 135804653068439)) (lf 8523800679)) (node (node (lf 85232590957989897477251082) (lf 139648178307096) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8338874188302428700867) (lf 8043699252721969889338) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 122058139484186) (lf 1843297) (lf 1843297)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3260753) (lf 872488965) (lf 872488965)) (node (lf 125355869642914) (lf 9371954881531346681884) (lf 125355869642914) (lf 125355869642914)) (node (lf 1053962173398221003) (lf 8486511196778003169364) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 57731273498665) (lf 1071971072872398928) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 385031) (lf 3506553) (lf 385031) (lf 385031)) (node (lf 1433647) (lf 1080990361923141672) (lf 1433647) (lf 1433647)) (node (lf 132506252353681) (lf 828744803935240200) (lf 132506252353681) (lf 132506252353681)) (lf 140203773485287)) (node (node (lf 117108525670533) (lf 16644104312) (lf 117108525670533) (lf 117108525670533)) (node (lf 16577454231) (lf 1026937269984591924) (lf 16577454231) (lf 16577454231)) (node (lf 16711852185) (lf 999900281742016524) (lf 16711852185) (lf 16711852185)) (lf 25233924214)) (node (node (lf 10537304204) (lf 9371909843336049639448) (lf 10537304204) (lf 10537304204)) (node (lf 13758931077) (lf 123158993305676) (lf 13758931077) (lf 13758931077)) (node (lf 6913040483) (lf 936849888300892192) (lf 6913040483) (lf 6913040483)) (lf 3277079))) (node (node (node (lf 11074183301) (lf 3162463) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 131948911951912) (lf 26940786663461) (lf 26940786663461)) (node (lf 114362968260804) (lf 8486511197877514797142) (lf 114362968260804) (lf 114362968260804)) (lf 16712016103)) (node (node (lf 1187857) (lf 10470088732) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 112161729380396) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 828753600028393480) (lf 14698569875) (lf 14698569875)) (lf 62129454063665)) (node (node (lf 10671546515) (lf 8486204919017992585240) (lf 10671546515) (lf 10671546515)) (node (lf 12752216234) (lf 1080983764853276724) (lf 12752216234) (lf 12752216234)) (node (lf 122060489244874) (lf 8560081965106489327636) (lf 122060489244874) (lf 122060489244874)) (lf 17114718399)) (node (node (lf 12819095703) (lf 10469310492) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 119861129461846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 891813892295540772) (lf 1876069) (lf 1876069)) (lf 3162407))) (node (node (node (lf 9739988966106397196292) (lf 3359079) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816082665643) (lf 15435874344) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 9150612004428334268512) (lf 7449862223) (lf 7449862223)) (lf 130857656139978)) (node (node (lf 11879456905) (lf 1105972) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833297) (lf 9150566939844758159404) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104422856248672326) (lf 8781650052977196253192) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 974899)) (node (node (lf 101715094462601) (lf 10200973336) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325167) (lf 1144042956669141044) (lf 17114325167) (lf 17114325167)) (node (lf 105785658228184424395685918) (lf 828753600967917590) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195139)) (node (node (lf 123705863938193) (lf 1144000075715215388) (lf 123705863938193) (lf 123705863938193)) (node (lf 14027382921) (lf 126458870415456) (lf 14027382921) (lf 14027382921)) (node (lf 1892455) (lf 1044936279760633894) (lf 1892455) (lf 1892455)) (lf 3326257)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 8043735265026314502172) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 8412670172889455689804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805726941351) (lf 999906881764573252) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552868493) (lf 3457393) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288703013) (lf 1117010363385823272) (lf 3288703013) (lf 3288703013)) (node (lf 14027448525) (lf 9372063010803357253738) (lf 14027448525) (lf 14027448525)) (lf 110621361578709332567638062)) (node (node (lf 46731190542357) (lf 14630469643) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416606375) (lf 16107044916) (lf 12416606375) (lf 12416606375)) (node (lf 1761493) (lf 101164465209356) (lf 1761493) (lf 1761493)) (lf 16712130791)) (node (node (lf 18143888236557) (lf 9150503878454858579992) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953868503918561476612) (lf 8043744288718243676218) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 193520556703776) (lf 828752502127362080) (lf 193520556703776) (lf 193520556703776)) (lf 3162383))) (node (node (node (lf 1409392645) (lf 3391829) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642884) (lf 837764092583575592) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921925) (lf 8634112170965712289876) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642341) (lf 8560289160376162697290) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81605370723245044590002182) (lf 3359103) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1144042956669141032) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 6051252706886319079432) (lf 6107603027) (lf 6107603027)) (lf 140203773485231)) (node (node (lf 954846693886673028) (lf 1026937272333533268) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974287270038) (lf 1117009263874179124) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1117015867253227672) (lf 828744804740546580) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 2039993)) (node (node (lf 2214846487) (lf 9371927857734559154200) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 131955086458956) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 8191246169420499304480) (lf 7181492323) (lf 7181492323)) (lf 3195163))) (node (node (node (lf 1105927) (lf 3342687) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 954865381221548072) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713499443340) (lf 9371981935014948159574) (lf 112713499443340) (lf 112713499443340)) (lf 1925227)) (node (node (lf 5435957261) (lf 1105960) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 123156845821996) (lf 16040583343) (lf 16040583343)) (node (lf 186922681647172) (lf 828755799051681800) (lf 186922681647172) (lf 186922681647172)) (lf 16175194345)) (node (node (lf 1253401) (lf 83566373699608) (lf 1253401) (lf 1253401)) (node (lf 483373) (lf 1053965465221333044) (lf 483373) (lf 483373)) (node (lf 53332690034719) (lf 1071957876316946452) (lf 53332690034719) (lf 53332690034719)) (lf 140204310257855)) (node (node (lf 1318945) (lf 774704901304713244) (lf 1318945) (lf 1318945)) (node (lf 14430101703) (lf 128657222615126) (lf 14430101703) (lf 14430101703)) (node (lf 1603338648727339044) (lf 1071957877390688292) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3309863))) (node (node (node (lf 9731907717) (lf 3309929) (lf 9731907717) (lf 9731907717)) (node (lf 129205167038635) (lf 17046683688) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040730831) (lf 9371981940512506298464) (lf 16040730831) (lf 16040730831)) (lf 1957999)) (node (node (lf 14027202705) (lf 123154362794036) (lf 14027202705) (lf 14027202705)) (node (lf 1080961229026328720) (lf 9371972904725949218860) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134423) (lf 5903624713299868942348) (lf 14430134423) (lf 14430134423)) (lf 1666396739890462770)) (node (node (lf 101715631349909) (lf 1080947480969248792) (lf 101715631349909) (lf 101715631349909)) (node (lf 4765294659) (lf 112162668904506) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099727) (lf 936849887629803542) (lf 122610245099727) (lf 122610245099727)) (lf 3350935)) (node (node (lf 1008894837821505688) (lf 8855274910680699322396) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1712325) (lf 139653010145376) (lf 1712325) (lf 1712325)) (node (lf 61029808136231) (lf 891813892698193962) (lf 61029808136231) (lf 61029808136231)) (lf 3162431)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 9371900838335818137628) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410282221763) (lf 9371972922318135263308) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870068535266394278) (lf 999907981276201030) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552966797) (lf 3391859) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 1053965465221333032) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206733) (lf 6493884492663606050824) (lf 15101206733) (lf 15101206733)) (lf 140203907735787)) (node (node (lf 83417800140907063963435012) (lf 15301927012) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16577454265) (lf 963882476215304244) (lf 16577454265) (lf 16577454265)) (node (lf 15101255833) (lf 828753600296828940) (lf 15101255833) (lf 15101255833)) (lf 17114783959)) (node (node (lf 18143888187405) (lf 8855392002071987912728) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758931139) (lf 8486511182484352008250) (lf 13758931139) (lf 13758931139)) (node (lf 15101321425) (lf 8191102054232423186464) (lf 15101321425) (lf 15101321425)) (lf 3293455))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 1116987273641295912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920104516) (lf 9371999948313946046548) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 13282196226605860044900)) (node (node (lf 1695889) (lf 3473791) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 11543150636) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 8191075019440519381000) (lf 14430150867) (lf 14430150867)) (lf 8855513644349823500462)) (node (node (lf 47830836387863) (lf 1053962166686400523) (lf 47830836387863) (lf 47830836387863)) (node (lf 16644513944) (lf 1035945568885194804) (lf 16644513944) (lf 16644513944)) (node (lf 1558297154224275482) (lf 8191075026037589147668) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 1720444884563640414)) (node (node (lf 4228112411) (lf 8855464059666025971736) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172895966150788) (lf 119860995244116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 8560036937906308562980) (lf 15369789635) (lf 15369789635)) (lf 3326235))) (node (node (node (lf 581639) (lf 3473761) (lf 581639) (lf 581639)) (node (lf 57727112224777) (lf 1080966172666970152) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465223) (lf 9372062999808240975958) (lf 5436465223) (lf 5436465223)) (lf 1630363545429098538)) (node (node (lf 3288604689) (lf 116557292929064) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672361) (lf 131952938975276) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916693) (lf 882806691161735176) (lf 14295916693) (lf 14295916693)) (lf 132507191877809)) (node (node (lf 18143619751945) (lf 981868287690604568) (lf 18143619751945) (lf 18143619751945)) (node (lf 368669) (lf 1117018059967332404) (lf 368669) (lf 368669)) (node (lf 69825498701855) (lf 8560289130689348747284) (lf 69825498701855) (lf 69825498701855)) (lf 2089201)) (node (node (lf 10625473221738958618640) (lf 10469408796) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127008023109831) (lf 123159932829786) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108474425509) (lf 828759099599880230) (lf 128108474425509) (lf 128108474425509)) (lf 3244331))) (node (node (node (lf 106507) (lf 3441003) (lf 106507) (lf 106507)) (node (lf 837765199746654370) (lf 1053954470104891432) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14966972615) (lf 9372026976508780085344) (lf 14966972615) (lf 14966972615)) (lf 69826572574823)) (node (node (lf 1812111379) (lf 12482723847) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 12482723892) (lf 3959857203) (lf 3959857203)) (node (lf 16577650887) (lf 6493920523659648335884) (lf 16577650887) (lf 16577650887)) (lf 1859795)) (node (node (lf 12416393365) (lf 117657945423896) (lf 12416393365) (lf 12416393365)) (node (lf 13624713411) (lf 123157785346106) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612319) (lf 8191246163922941165590) (lf 140202699612319) (lf 140202699612319)) (lf 3178761)) (node (node (lf 1335331) (lf 116558702215196) (lf 1335331) (lf 1335331)) (node (lf 15637979273) (lf 136354743648356) (lf 15637979273) (lf 15637979273)) (node (lf 128108608643271) (lf 855785096081817648) (lf 128108608643271) (lf 128108608643271)) (lf 3309887))))))
set_option maxRecDepth 524288 in
private def p38629 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x399a7e0c0f71f7f11cc0664fbd81ee3eee23a80cc9f733c1c0464fb782d2018c0aa80191e7501f60b1807c9e17016405b80591e153ed636684909f67202c3bf4fb180b202143ba8f969f5f1edc4064fad913e21c27c5c37b1f153c3678680b69f570ae476b4fa981ee3e9a40cc8b310313e9e16280cc8f2f016405b879711621dfc0388005046d3e9617780cc9e1f02dc7878142957703a47d14ab3955e2acc3438aba9f47019416380cc9f3f06fc0408f9e9f43163c2494f9f82023cba7cec0bf05f13e467c884329f37173c1184f99805e02323efc7830fbd3e1606d84651f093e5e22e805906f60f227cac05907911e6e3cd80b69f2720a42484f91804603323cdc79b0f0601c23d0c7a1016d3e3e39e83669f1b01640ae81429f17196420b4f898b22397a7c3c78310593e16130877380b21dca7c1c77507993e063cb80b69eff1cf429d8bea846f08dc11f4f6f9ede02da44fc8b5113e1bda7bec6e505f13dee02c8251006601b27bcc7830fd13dde0ae80d904aa0acc7734f7580b200d40374f738b22124a7b8c0bb018e1cf434c86c705f13b9e02c8f1d10aa1f5c11e800f000a3b9a78ec0590f0e1ec478e4f0d9e1a090a7b7c79d0ffb222c3fe4eeb816e3bac0f24f6d8f5a1ee23f1c8550fc53dae16586c09ed3018c0e884fd02a9201e45188069ecf08cc7b2c20905513d8e36c8e64902b200440a4f6190aa1ef2783cf07016d3d7e02582a11ebb082411647998f3202da779c347016e3bcc0c54e5f816e124c72f87968f4b00c402c80d9032a01bc3d2811e9eb70164068808900de3d663c1878e84d30d1c1344f578aa631c27aac2c906e53d4e25b84d69e8f020c1344b859e8e2e127a8c35517093d3e39c833e9e9b20cc40087948f271f8c42a87929e9703a415182f09e5703a41518f2a9e2f02ec0608f169d8b12dc762477b8ef620f2748ce910b293d26384872c9e8f0d5458a4f459176211e45a88469e871654748872e915322ac454479f8f3e02da7a0c84310c6230241bc8b5106d3cfe38885590e853cf63168e529e0b039c78248b7917222dc76047a58f4a22cc3c04f3b81da05a403e4f3988ee0332778c4830b113b3e05d8ece8fbb02dc77887dc8fb722c43ed4f3786aa2b1a79ac2050bee0912799c8a30fa53cc63e2878391461e0a797c05b016e3c3c0a34f2d81ea169c0fd47e78fba1f9c173478d91661e32769ced305cd3b7e2eb86f71dbe2192795c04b01413ca645987dc9e1b3c343e94f2180ba3c82793c1b5032e02dc0458f078f2e22c43c54af981aa0a6417347cf8082010c0d747778cf62be23bac815016e1ddc3d0476d8f9e1f5c3b687750efe204c783480f8f3602da3b9c0b70f2e1e6c3b687730efe203c783cf0700e13c96451880e9e471f5c42a88129e43081411f4f1f86f613b41e74f1d80da000c0a04f099e1202da78dc08905ca3c663c687e791661f9a78bc04300f93c5623880cc9e273c3c05b4f119e1602da3d6c8a30f593c3e3d68f0d91461e6a785c79d0c120502784c79f05d21fb63ba87ec9e0f001c1e44f05834e3b3a3d4c8b10f513c0e0ab807c9da301b405b8ed10efd1eee44587ba9e03202c3e04eff9cfa0b92771cee30f9d3bf60de81409df70b4c19c4ef991621f3a77bc06100f91ede45987b6901722c44054ef5816e3bce3db8ef191661e62777c7c103c13bb606f81df016e3bae76887c09dd302ec17847af8f5e222c3ea4ee7828201b4772c7a91dc722c43bf4ee191661e9276fc8b911393b763ba87d69db722ec43ec8b510f93b6607081de846f1f5c05b87750f3d08be117801b046d3b5e102823c9dab0b94769c0b70fca3b4645887969d9f0124050489780ca0b4c103824c8ef31de444b4e499c921caa766c01d005208b2765c487089d39363848e4c9d9303241b94ec78422084c3824ec589b220f4397877b8ef622ba3bec77d116d3b0e04a84589d831c243a14ebf914e1fce45a87f28efb1df4452872e9d7b074c1b98ebb8196162a75cc7090e5d3ade73a802a90bb165425a885d1d6b20e426c4eb38b2620dc45a885a9d6312dc26c48a191421bda41cc8ab10713abe41a884591722112756c84511722292755c0f305e13aa637b88491156228241fc8b9107d3a9e1a6834f06160a02752c025004e1732751c0951d4307bc0d64e9f859e09fa74ec2cd05013a6e1db844e9d330e5c00a880311621daa74bc423089d3a563958e938b263a4645488ab10b93a3e25a84d69d1b082c10483509d170d341a88e8984123a1e16782809cff11fc73f4e858a1a14140874e8380c203bc03e4e81820e04c272dc3851cb539fe27c8e6a982f11e41c2843294f329e460c863b182d39f63e788b10fc91fde45887f69cf702fc06481f49cf32044304c88b0f5d17fe2ff86090e0939de062802a9ceb082c10687049ce711ec2194e7182d207ca737c483019939b623a8e6b839a1612734c0ed039205a40fa4e6781da01840c0807c909f22c442741fd82c2041409941f783fa02ec0fb4e6581e60be2731c48f1cc3202c72fc8b11051397616586c29cb711e42154e59839a07ca2c3c37f1cb1160e2c380c90b0539662238e5788e210aa72ac20f04fd394e39685d71ca3229c433c8b510cd393e08481aa9c9b1cb4725c7411c932294723c8b9116d3916386872e9c87130c262802a9c83154c71fc4b90a79) (ReplayFast.packedGroup 6 0x151a865c8771041432642d8592a18f170401550c5915e1cba75aceb51091430e1678372a1831f2c41550bf914e1cba85ec12f09c942ee2e085bf005542e62438592a16f136426b8111072242d60d8845903ae121c2cb50b38982151a7d2c2ed1f491ab635680cc83d307bc0f480cca16309dc33850af82fe06aa856c5bd0bcd42ae13b834aa153082414050a7810a01fc22050a5810a020c84c50a38cc64286395909f915221fa220c48908814276424909b91521cba84cc5b10cc5150e25b8542a12f1c7c3ad509580ba204c7928edd101e002c11f509381ce0332848c01904593eb67d685faa11f0134051508d868e0d9a845c04f046540ae07a902aa1130984843c37b210b0f247d98070a107016c27688a31cf2051a840c03700b6034c840889d0f521e2a840c19f011141fe15a8362a0fb00d406d826100e141ee2e1866ea0f30ad43cf87ff06c541de01a83c920eb3ecc037507385923df2020c041014541c616586df08ee1afa837c57720db131c2a3506b8d9217c434a4571898e15c42a3506981ae00ec21e808c8fcf0a2c10187e6a0cf07240fd505b834e416a7b7c5cb1edd419616585cca0c7009c083810907c2418630786150e09173636f82f887131734382438787120e1c382505f902a0f1a779c08305763bca3eec08305760d1c3ee505d9dc608fa82dc5ab03ed416644088490a79415e1658f4aa0ab0b2475550539d1a08ca828c55303c13ba60638ee8a09f08047bd904d9dc608f2791cf230481412e1ad811e9efb03dc7be50498dc60be2823c47f07c141160cb81dea087118443d504180c6073c066503f805e10f4037903d9eb2022a81dc6a10ce540e600c8ef6a06f16f42f2503582de3f4a819c2cb05e140c616586d905e93f160318fc49fdf3fbc249502f8ece0be2816c2bd101d40ae2d081f8a0530d1c15d87b50fb6409c007826ca04f0d1c0df818aa04b0dcc811c30506a140860e98e6ea03f0ddc1e3501d8d4203327efc1cf00c63f7a80dc23f2033004c1e4501189064042197c32f06521c1280bc2b30be61b2c34a4e6f85ae39ba80ac5bd0ce93c8e79183cca0273cc40f050118eb24002807c43d011540363638644a01700a411950098a9a1632803c87b0f421dfc40a8071200b001c1e3500389da051a777c87b1ddd3e4e43d8f92a0030b5c3614fff9d1a08b234bc8530d2d0df61be83e09ffb139c2f783e09ff71d642c64ff98682062a7fbce7504693fd67718faa9fe71e0c0384ff1808a3bda7f7c58f03f53fb62fa8feb86ee0f227f4c2d71fcf120406647e785621f9c135474f85ae1d3c1b94fe59052123a7e6c7a91df91f7e3ef807087070e0c1c087049f83070443d4fb980da3b9477e417581da05d47dac0431ded3ec643085929e37035401c82991e353e7e7c581549f33064c0fb4f9582ba3bf27c6c355023d3e2e3938334867716740fd433386661bf419d4f8584863e0679183c89ee311bc7b84f1b80fe3c6a7bbc07f1f7108de02e82369e1b01747864f2781a63c9a7b9c0e31f693d6e0428f849e6b11947d8476d80be1db23e9c05d0fa509a604182689e3f037424748b988c23dca45ac2b505d522ce0428f8a91630afc7cf48ab80be3cd2451c4671e3d1e9607f87a4914301fc7ad489d836e3f3244cc0671f81223e0db8f8c911b06dc7bb488b88be3e52442c07f1f3101c602c807080db0164036407380b201ca037c05900dd01d602c8074831702040c5423d80ba08f2046c07f011909ae041826a831b02040c64191810206421e5c05f07950f2602f83c8811301fc0444413810a104a1e3c05f078d0f3e02f83ce879b017c1e6418f8102063a120c05d0481091602e8244847f017411f424380ba090a0a3c05b028d050e02d8142828b016c0a2414180b60502208c085082110560428414811701fc045408f80fe023a21fc489087d09b6041826c882f021420b407d80c601f2440c8ab114121ce4558872908322ac4204869915621a2411c8b51045005645180148f9b228c3e647a791461e9a43dc8b11f011dae458876a90c722c444248179162205a430c86310c12136431884c9087218c421483d90c620f2413c863104d21e644c888090eb226443a482591322092435c89910d51bde45c86f690ef22e443d486f917221ba400c801111d215e400887890ab200442b4833900220ca404c80110110c0e42a830290a72154446480590aa21da3f8c88b10a51f1e44587c68edf22cc3b747cb916620123b8c8b30f951bde44e86f686071fc418140158ee200523b7c76f00291dae3b580149fc70d1c0df82bb06c53eae02e8faa9dfb040402d8efc9fb306d47ec4fe181ca010477b4e7f8b3a39fa740c04f1d010936032824c82ab018c0aa4fdf85ae3ce27eec7c503bd3cee03180411e753f6e2df838e9fb3020407f819503153dbe2e4802a85cb0ad406f82e49e07010407280611e0539b62d08e6c8ac3158c2b08f6f06cd3f5e2ce81f687c3019c1f04fd58b12162c7b0c4c70a993b5e78e87ff90aa1ffa3ebcf610fad1f4e15f81bf068e3b5c1b387d311461fea40fc801103d3f4e0228e8280fb010c03e4fd18942113a3dac8b10f693f3e03f80d5053200e40444fcd81fa05640a04fcb804e0efa7e4c1a103c13f1e1118e529f8b07240664fc38292043a3eec7dd04d91e7616886c4816f1e7405b4e67808a)) (q (ReplayFast.packedGroup 6 0x49961db9260a4c70a6404652618b76179292fc8ad0e614976371924ea4b7080411e525980ce018c37f86f90a25495e38186fd0a251dee3bd84d6a4ab081411b4f2185723c82827c251209d494e8b18f48a4a3093c905524f818602e417c52198e424862926c72b0dee2292925c8111e4a182440780090285336e2dd85e699a7336c66952498dae1b0a923c5bb0bd53c9e0408f268c4b0afc77346218c4a1be43105245836e33ca6c1c1b71b05490e6ba815d1b5149063bd8e8ea47f191c3919214a47b1c2439f523b884619ba91cc09f08b1488638e9220a46f06140fd523586f610427c6cf8d1fb148ce0ac8594a46321842ca522f8ebe162a842c013000a4212916c1d7031148ae01a806f24530e64913c7cb0f0141de2d785d49ef30ddc83b491f91de088c48f4d699ef20b9a6a9c7cb072d34fe0ac8cae9a6f34fc0ae815f1a6d34fe69e8d3982b6359a65fc2450f5e051a659c15d1b6132ae6738d7902b6354a465c75d01820314290858b119614ac03081570172018c00f8017195632cc0fd8d6902be04dc69c4cab8eba030406285210b16232c2958d3f018203142c581570172018400f801703f632fc0ac8137195534fe0ab80c10172007c00b815b02ba07ec09b8d3ea44b387c2fb8e32919714d44654b05960a2162911c73f1f633ec44604cdb849e336a910c06700ca1a94312521f9972095c65d45cd818602e42e6521d84b209846cc4d4f853a0bc2653cd4f194e09646a1521b86aa240290cc06500c60db4182833ca42f09541288dc4a42b019c03292138b76188a908c11b222d483e3c28811078e001c037520d8cd619b430e507f837241fa905c2b3046d1db63b6823ea413041c0d55207850e4816182834ca4070804900c2c1047d47fe2478ff39fe620b28fec45d086e10441cb91fb900e206a6d3c60d230936866d382551b4147e606480bf02da07ea8fbc6b10b8618728fac0bf017a1d6436251f3889647c61bf842aa28f0adc06a880e8f230d1c14787910316000c00791468f231ef43dd87e30f2209a40028088a3df14ec0c84f8f838e0b0c7c751478562451a8f6c1bd0202051a8f5c05b038a1e7a8f4c4c923cf0e34382416182c205528f2c2b90489478e02884e3077d47860e18146a3bf013c2f551dd88fa199c1c6842c943321e4425494da3ba477c4a6811b1431477e08a811d133547764b989e7022e2cba8edc0630199476603280cca3af229c43385d4a3ab1c2c39551d3897e3afe39387048de71bcc18a47f58b621752377c6370dde21ac2eb86eb0de61cb475f83148ddf1fd445683150dde1cb28e8c1cb227d473e2aa91cf0de21bb432e8edb0e7d473e2aa9121238947362118456a36f16ec8db51cb8b7a09c433851c98b4a11628e3c67b21fb16c487e865ca38b155429e51c38cf216dc32e51c1813e0aa28dfc3a3076a00aa7e5c0191f9546f60888314a0bb417403851bb9bf234c41478e06a37320d441f84f0a36f192c2f251b58e3e16128d9c6770e8134ee69e8d3b032e34028d8c69910a61e7a8d7c5b10bad46b6206865ca35718e42eb51a9881a14f28d3c40d0cc54696260854ca34717f438251a190d61752843c465210d14fe2aa853ea33f00bc0378f59110946763bd84d8a3371dd41e35199859a083c12651979eea46567728140a3270b1c8c25191809a02928c7c215042e1c128c6c30b23171c1410b8350a31339042a9884710b616528c3c08305621e7a8c2c2070499460e2ce858aa30317dc1e6517f827610ca8bec08508ce21ea8bdc2611bdd45e6024917781d20a7c05251758e1e1d028b9c0f322e3072c066516f81e645b60e680cca2d70b148b54f9b85123e6a8b5c29d22d3082413f516781da3fc28b2cd31006e35528b1c8b7114945862d88e52a2bf18dc2ed915d9ca21cb28adc5b10bb1456621c84371a09455e36991558ef222b28a9c83910fd41d683a83c6a2a33d1429f514f81ea039c68547e78cb21f9a8a6c02f0872022a8a5c53b0821451e1479146a293013c09b514781121e4c7a35145837a04040c551439f0e12428a0c177035d44fe16780cc8b0f161c684513d81fa040467a513b8ede1e02787c05b1e1d44e602991378bc608ca89ac053005544ce2e291318e4a1c12897c0bf017a1d64360512d8562080c145826aa25711b42f883c8a2531b341754f13836e3c4c0a251278cbe44961b0912384c60d2a890c84d1182212c43c867b0cba1bac39f42fb81d20292179c2fb017a0bca88fc09f0361293688f8a4d14a218e45af4a4d8c7a18dc526511f96e2293c31d8b5ca23b445c2ac911b906a2c16723873e959b2c141ad8acca23316bc2eb5117896a136288ac86f10c9442e25a910aa227219c2eb4edf8b5e3b7a888c5591e7e443e2ca910d90c22302885cf3f09b2442641c88bca20f18ec39551058e123b1209dc4c70a9104d609d80190269440e33d8740a20317941c884d6a1ff120c36150fd8baa43ee434887ea197432c22150f981d6029287bc5550b2943d641b88670baa1bc426b50f3896a43c641b84d6a1df130427250ed8ca2179285ac09f216943ae04f81aea1d30edc27250e78e4e144a872c727066d438e86590d2a1c315642ca50df9072135a86ec8790cc5436e2a88ec0a1b30edc2f550d78e4e053419b50d584ee0d42869c67b0cc143462de866ea19f0d841a650cd8846) (q (ReplayFast.packedGroup 6 0x4bc650889cf0b621c247e352e1853e11643b18263075a4b82757cb4d16ae2dbc25b91c51d5e135a627c76304e6102c374875f0ece4bc422c809d0056194499f4b4b8ac6313a59fc7090e5639344538687108e2cfc7208b4aa687283c508934314114d16265815121cd4d0e3438e4ca68343d4453533f861a098c1a692e106c218a497f835d1406283c9998a10a67b047408d8942a667155492952f188964bc4156805304654cc6505933126654cee97f93390b62198c1ae8883140628044268e40a6730d745035337881214d477b5331a66210ca999ca0b08660dfc1c693330bca17ac150932ca66709cc5058433003a08cc2058a0b182e10cc011838b0ec60ab41378097019a1d9c156809704c64ccc0eb91d103920d343af86fd0a264b8497f835d140646245005333a6660dac0ea533581c63e4a999c27304de073c90352e1a5c22c42998c29f26613f1e31d8fc6a6630dfc997c4a108b14cb63708458a64b007411950dda1ba2c2298fcead0e5943765868b110a8616c486e884a9417282c20f841b013e4c940d781ad0a92133c99682ad0412013c98f532da65a0b1407982871f4e006c0f38136a65b00840618286a64b027c20d841f04e643ac09d81ad0a9204240b086fb0e060d34996801700ca4c9409b532d805645cc02782aca6572c24994c35516f14c9e06381faa64b05dc19c4c3b8cf230ea8b1d1630e5d19962db86870cc94c8e33d86371c914c8638886770f3a1b5c39f8623117a0f0442084eea43b08242f54a0b941627c4505921ca63f0a1c98ec0c300554c361d685ea9417152426787030dfe04ec139834d06c24c3450587670ec21d9420f92e5119e00ac985835d140e28445078a0d0c6e4c4633d8e4c9417098c988836d06ba282c2058a0506c228445068a011e7e3b6c869531b80a6116298cc4a3262f0ebc22c531186c21d7c3b1835d141e28145088a01261f1c243bec77d1e7d4c362a48703069a0d8413984cf0dfe04ec20f826308164c3c988930d0eca2c5458d8b1721a619ec43c88bf0e821c243888b42a61b107c988836126194c56869867b10f24c4e45f8740a623102c3ae8b15119e00ac98590a396222c6458b8b0b0b6218dc38690a2a61f1524381834d06c204ec3b3875f261b27fc58d8b0f13be2c2c88581a122214c2e1dd9309845617aa983c4a10ca20eb4204530591523d22981c67f22e94c061dd8458a5ff0d745024f1380b63c4a97ec11b023a252a97dc7090d0e16dc8428664a5f3427c8ea52f7a1f6175a729c7091ca54bd63998704a5e70b1417c52f1855a178c37452ef914e1caa976c9f124394bae0ec8984a5d30ff40c449ff96120d744ff48cf919e23ba86fc40121bd4b9e10782cd050d437e1f586209603437c43f49e593ca27d61ae835513e92796580835913c927ce1aa835d13e5233e1ae88ce93e30d741aa89f0a5cb0d7450552e385a21b02970cb1925ba4b7e31d8a42a5bb2c6458a8b1116363d242d8909f0cc548764ef835915fd47fe06e91fe8f230ad43c8508988ca4222779c1bf1de51f760df87dca3af18b48eb520f81ba483a8fec37923f9368690e8da0a28f01fc8a3512981c644a288ec7112239420e0e29082a11b0aec846506b88da41aa831c48120c54b6e2318f729e6b037479a52638072498a69cc15f1a7149be02e926ea39f19ec8e751ef838247ba8c0c46d2301403e06b900ea2e70b248b95183839a460a81fc0d7207d09a615d82689173038445c48b581be22d2459c465116522ae15e88aa9147017c45147a582be1e9296cc02f11414a7e029929ea52f117494b526d806e49b27b1c2cb1ec505860e48160a5af18ac88c502b839a40aa44ec05b113922160688884a51b18049464e55859a3952965d2cb25a6029296ac37f09c939ee0b68e7aa5a7006c00e92d18502032c21652cf8bee1db2966c5490e060d42965c0bd017e0a04014842ca593120c16880cca58f12242c9493f86b623aa49dc0851276390449f52c5860a0cd28d5c22323554b0e012801904654b0643d800d078d421684f872e8483421412052bf8e4a0ce495ec7010c454aee0ae8624a2ab1b548aa8730a5731c0c19c52b79dca01ba95ac28b05c94ace23e82d10cd61afa3b6d0850ed94ac624181d30eb216228f2c20523c94abe2bc813aa55b0d544b752ab809e04e2954c39322b54a9e389870d0e22324a4cac9bf132a0e4c4cf42f785460bda952c7250b761872951c351053a3a2a737c06101ca39ba950c201057e08f2020c0e500814a7e14e85e3253b0824118529b8982152294cc5c7005539263848e490e7d4a5e1bc843708213a761078e9ca52b0bcc16282aaa52700fc2e98398a5231724210866ea05f03cc81781fa8d7b018c198832b1d8e1c141c6802a8d771aec06586bca51f09dc153528d8df21bfc763928b858e09327b6cf6d0321397e15a80e30d9e397a944c37708be10f401d90691eee1e3c09f92879e4a0f1a8ebc70b0b5e475c39652018bee4802942c1b924a51f363c787cd044d4a0e3be873ea4a3080492852818fa208f293fc7590b36162a93ed1570e5549ee2cc85390b0949e634e8620a4ef08b42f54f479e8e1f8c8c352758df61c0c19e5273838a49c62768142a18b12d4421c70d09de210c862526d833e49b2937c083040a1dba936c0d3011549ae393833ca4d31794933c6ff09c9) (ReplayFast.packedGroup 6 0x198c3758c7a96c72f9c5b1887f11522f8431b873096c742645f04b5d9312102c5ae8b6317922f2c5df8bcd0eca473c5e04b6396ba1d745e54b5d931209bc131840b16c62cdc5ae876117d24e2c60a90d318212d8e4c4864904de098c2058c7d190e4e2c5b190d321322ff2643cbe717c22fac2d890d310fe21a48d58a6898fb09bc131840b0eba2fa49c586630b622ffa4c4c989178d27b61d69238931319244f68273013e2ccc2058be526fa31f45f88c0f0e1231bc5b6898898fb3abc6074b6d83da447c09481230b4a00ac1bf9238966f09cc137809f16662cda5aec27304de027c5998765166d2cce011937a93db2ccc5f28bc7081627b45f88765181927b625b89ed181d2cce3ae8c0c956f282c0ce827304de098c20593790ebe2adc5998b5d16da31f45e182630b62198c43c88bf190e1d9c5e04c878aaa3b041b0920698fb1c2404f8c7b896e4dfa637c11b1d892db65e6840b27162d8e33185b118012d763b18c151796102c9c590990ec6102c5ae876718dd2d7625b89ec966709cc9bc8b3317d61c24131840b17c216c45abd0850cc52cce3b18be8956f282c0ce875f04e62f945e393790ece12dc04f8b332702027c6438c7d216e1cc431d8ab6966712dc3b1840b18f6325c4f6c555238a2124423883910b6165426c81d70222447a324c27304de098c4f6937916ae19245998b0d1612102c9c586630b6e2d749c190d326de2da25aecb7121a62dd2599c09f169a2ccc5b7910516d919269bc9351182e102c324876522a62d8c586938b0cc2198c5b285b716d12d5e4f68eb521b92cde972923908e2441c2194b2f894603324f6c26f04c6102c5ab937d162a27b49c68b5d10fa4e2c4498b2f166a2ce459b863727112d7633185b116c2434c5ae538d96922d445a78b53149f18dc869938910ee22424f6c40b0eca454c527938b0cc616c45aa89ed16b94e2e25b809f10fe20e40d7811109b60e4491c84710866008c883c027003a441a527cb49169e2d4c5a390d310fa224c9c48639149d4e2633d91c70da20e442439238a20b06bc0889104a6fb4374137809f08fa10cc0118027003a0dfc91c9107835e06b409b80f5216b079c0664b5784c61d7c5ab8b090ece027c2059107096e42d47578b550b62198c43f883926f94e1e08884d8a16b2d845ad85b10cc621fc44188392169441e3b1840b16922d445a985b10e12198c43f88a9220e29225abcb4d16ae2cca9c2c1eb026d4e0e25b809f16e64e06384937f8e5e229c41b937d89b204440d75379813e1d9c9bc83a725ca4dee0628432a6f3027c91c932d08e21794989c38d08654b961d383bb086600ac05f80c9035e06b409181faa16f229c4578837216b218485b4eb58ebe4dbc9594eaf896e4cfc42488471072216c85b4b5788161d9c5b78b571d5e4cfc75a8391108e044442d90b4833b0674976524d8b6e1c2c9264a2988fa0b4451450a1871a0dfc2f24c4f842e08242f34a29850e00a4219419d9416098c2058c4f1452067485092e513fd454e595915316654b969a6937326264b949a490d326ef1c2484253758e1642148e1535d8e12427684e933ea6274dcc58a8b1b21a61c2443f88a910722c3425b9313162616ec9ae5373a6c62c629b8c63126ce4c1445e53698c624752989c70f0d0e19949b4887906c24c4a9b4c4b70b6e1c3c332936910fd4dbe1d691b6a6bb1cac26b86290722179286ec36d0e421d6a37ac6f509b1428639090dd08fa4acc21985bb071628c20ceca29189e282c131840b033a4d549a6935d26c60d749a490a1140d4d8e1ae8a0ea6bb27fc58d90d30cf621fc43c88bf16321c243a0836126b94d7e31b86d2a6bb2c4458685b1096e4da29a6d34d162d4d4623e86c09d6b4cfc25b8eb4a2a74d8c59c50a18c6e434c38490a093db2d248e78b60833b098c205819d25ca0d745068a0f140e16c431b866310fe22a439849e7914e1cc20cec40b13fe2c549a88b17033a27b44f385b10c6e198c43f88a90e561c1c86ec36d0eb506765888b0d21ba16c425b819d0cc6454c26c535188fa1d1c219838b071a28c618287049453313c5058c1726ba02fc2388a3114512dae9a48b1a94630eb45b546498c9216ec9ac4a298eca1d74131840b26aa4d7c97f89ff26924d44514835d14614db63249260a6d70d849b4c88105fa0d3299bc87d1e8b224c3684b6b8ca610242f68045266d2d8e5ab8b6b16de2ccc5a68b630aaa4cfc7a293678e1e19fc39f5363966a473c59653478b6246aa514c5b10cc60d744419347145130f696b86d3049e17ea61bcc3718794d765058c4f26ba1124219837f071a4d8c9b2c7350bc94d8e219801d04e609bc11982ad26c303dc17c535d88660dfc22c809726b94d4e9a9935f961e2c6c58b91cf16194d7660b843306fe007439a9336a6b70dac19b53598e2e18729abcc0b0cfe300a9aad2e516294d4e97f9349269a4d468e7934f86ba280a9a6c35d14194d2e6ab86cd1aa130de33f8c36a6930d745084a4f949e473c5244c758cf61a1c63a4c398cf61a1c61c4c258aaa15646125331823a046c4a951e98e320c148f44b658cf61a1c5b24c4f9416313c9985347909a4cfe25b91c4a63f2c345848b0f16322c6c25b91c50e124c7a99cc02b061a4b862658704989f11f420c8499018a1d7c627829f08b21d8c20592e125ca0eb41ae9339141e)))) (q (q (ReplayFast.packedGroup 6 0x1c2499f85551092212c426888110f2230417e9099224a3b02412c825034a2d7a954c35b15c1428e1ad8ad696bf102c5a48b5f213a0d6c56b935d15c142761ad8ad496bf2c4498f92df16312d2658d8b2386b62b8a412c1a5273a2c8c0ce840b104a2fd45ff8be9267e21244348bb926f64aa2412cb4917be12dc5f68825175d2d26384909d17c216c45d68393214618ec5344b23a73a06940ce840b16462d7c592939b16a12c8e5a48b5516464e6c5a34b498e122d242d8909d16420e4c851863b14912d26384909d16914e760d2819d081630045f58bbb273712dc412c39309ae20ec435882510f24aa422190990436021c13182aaa733211499f539784c64e5a4bcc11712f14e5e17e8350a71713b4686537784c64262467c805102521b6467886ca5bb088c5204f3d8ab21cfa0d2c75f034921be43788a493c316bc3858f3c834b27840d292dd26ee4e544ff53778ec6102c96e8bc7259a098c5e18bcb179a4ddc84c50c78bda179c1dd90c6a5bb4e5c0d289e125ba4e549c59380a72f06944f092dd272a4e2c4ef5395a686106c96685490dfe1c0c745834d0bd60b3c22583bb050206b49c1802123a14e4e3808e8aa7230c149c6c72506714e1e07982f1018e07ca96ed2dd034a1d8c9c2cae106b62c6296ec1a525ba4e3c96e938b13c24d0c20d81a508164c849c092cd0a92098c259870321320d3443f82cf10720a0400d8021270647449c381aaa6430d6c56c52dd93c206943b38b110836102c3948b1b161e04ec96685491616098c74e92dd09661bec37f85590c5218b4990861f16254e0e04a81ad270a06ba9bad375163527864f092cca7030d6c4ec51e78716479a969c64725494b46014801d27052c062db86870cb927860d28b0127022784965c35b15a127860d292d125a64b2c4f081ad035e05e409b538186ba0694580835f15812c069c581a525a24e04965826308162c049c6938f86b62b729c6c35b159e2b649c689d8960304ec580538d872642640d7887f0a92044441c84b309b54e2e0d2835d27130d7c55f52d1804a009c9685381a5a64e040149383871a0dfc93b5381885a39dc10b820926ff19442f3537d8096028a9bdc22314e9475631691d4834b069481153798c6a2c4a9bac68716254d4e1ae8b0ea14717547288f48919f20f426e46618e1a2f720d2c75f0ec619840d288ce96af19448df85e50bda0e34115802a919f428c9aa41a5834a1984467827304c6428c205934326a60d745078a090b6e1c2c5ab53538b76191c2f385e504560dfc73b842ca5f716ec32385e6919f069433090a304e6098c2059343119e2c6c58c92fb162616ec3239351a37e17929a1c4cf0a914cee1119118a5d711c421641a58cc2428c4ff81a504c61984851840b26aa0d7450389fd213221fc43492a925cb088c4e752d587263a3a0d2c40b0cc2428c13189ff160e2c444ef8b150726426443f88831072209c26e81a508854626391861ca2a70c148994b01960e2c445858b150726426425a8b00a23f0e1423c842ca147152496684cf071609cc2168767017e032473b8099035e06b409481fa9d8b0c141b5834a967f0c141a5419d833a408a38fc4490dce0aa2330c19d259914a638f87048a374a6c28d8b33013e14a491c8471090e4724131840b0a2e128429584a3035a075c8e88769069a1bf43ad8677167e3b14330887f110622a443085971c8a2f42762cbe90cc2220c4268bf51c822f6a59fcbd717ca46245f84a0b824e00aa294c4e3035d146e139929b1666454c7218a0b076e3b1428d87670ec2472429482a1167e43642f6830d0b7618a41a6836126aa4dcc88f8b1b16ca393228dd29b14163b14139851b0816428c9aa92d526c64bfc1ae8a0d1402280c720884911524dbc9b48a08a5ab102c58c8b1726de4dd45894ec584e62ccc8a98e43076e14bc39a8b3f0bda009c15090c88a372ccc8a98e43076e139460b851b167e009c08284330a2611c437c8ec4a1470edc250865108b20a842f64a0b8a4e4d5428b827325362ccc8a98e4304c6102c50592d52676428a96ac27325362ccc8a98e4314164d54205875d26a5454e00e83b9013a4326219847108b12cfe015813125a9282e139929b08161d7c3b1910726aa43241d584a114161164013830d053e10cc1a6847d06c21ba4314864d167e447e1ae9342967f2c6458d8b3f161d44169758a06a1932ccc60b851b220a4322883c01d07720274219849908b1432609890c8a20b305c9a250c989ca0dfc9a2802a9d8b17ac1508458988f15646234eaf877242f2505c3ab09ca19262968130833b282c0ce809f0c923abc0d781ad02f23b1285bc7290ed142161aa8b869d8b452409b82ad00363ad616282869d5f00940138287190f032c2194c7d908e432263dc027003a04da5b6c09f16c742dc3984b5d86aa2dfa59bc35517112ade1aa8b8a949f0d545be49898ec63032324c19d1416098c2058ab713122d74324937d149e2f245e690d310fe22a47a4863126de2f12527cbc91786293c5e6464996ba2624324827304de2ccc131840b16c631ec59b8b6d190e4e2c63e90d30cc61bac637898e98fb027c63e4c8797ce321c43f88a91d722faa643d0d317d531ee04f840b18f64e2c84c8c7d21a6300263ed105182531ee5f38beb149e2f825b1cb5d131209bc04f826308161d8459b8b632716) (ReplayFast.packedGroup 6 0x19e432f47458e8a130494d84e50a9a2bbc097847b15d91d16295874491fb23f45a98553168923f62ac855516751d1628b874491f71c04185927691f310349da48f7867e0cca47ad0c9069a23ce0e581aa8e8b1da42c18745274e4c7432885e50dfe17042df84e50862049c097802b1cee030c47a88fd11e623ec47b88f90d8a1554343840d1c714c764c493bca447449c1a651cfa24e3a1a8c6c0bf0b09449e185830d00551d1699f8744a19306ac0d780e703f542e6244840d11293ec68648456990f0b141404749883e1d243a8918d263a3a9a63ec38f00552bae38186fb06da0cda3a2c7450982153494d847b15d613940978aef15db162c27d8ae51d0e1c0493b4aeb876e2ba61bf842c95cf19ec91e4ae586161704382493d881a473a3a2c745164522562a98c7d1c81217e38892228e8b0ec43a248598b6e1a1c89391748e8b427444a90a315d21554572835b271e24f474d8ae7090e216c42f885910fa1de47238adf0cf61cfc3a286d10dd60d84314865f0bca098c9d54ae7a1723a6a572c7632551225657490a3277e2254643835b15d62bb4572867b09122b9c2ac8fb12479321e1ad938f127b2b3c20693ba912b2ba485193bf1d36115c243809b2786321c44a835b15d92256384867b112a2c0436886290bca16ec49e9392a7871c242aa8e939d261cba9dfd3bd274e4e3c9df909ca78315645e753bf8aaa0d6c5678adb081a2dba9dece9b0dc2426a9c9c6ff0b8216fc50584e4a13717949c985ec912b426c44a53b98c5249828abc563247938ee8ab8f48960319fc31886d095d32ba423d858915df031c0e98ea695d34a6c57493b908620e2c1c6931e95d30d6c571835b21464a6c9c78989277a2bbc576867b15d210bc572847108fa122471d855915cf145c5734ae988160edc5b385e50c523d24453887d160246dc57453bd88164eee8e78adea7730edc5b39364a76f156472453b58972158c890853ca7670ec48db53b18ac61cfa9d7ce7504594e76088937b83ae06aa99fc30506da0d32982c30506da0d2a6ecc38d0bc935b66b684ed1bb1454e1bf8430990f0d6c5754c4789de21044244b678e02170474349898ece146c4c4851b17e21d7c28d939d17ca146c6078b598e121cbc45483052701146e3b1851a94771554623471f844a088c51d451b8ece1d7c9ce871f08620e2c28d840b190e2d445ac8b750aaa2dbc8a98b66990f4e7428d871f08620dfc1c5801d085e11c405f8c17033a102c64384e502562fa460a930517ea4cfc60353058c9a3bdc204471f8a362c64643871f26094d8e13983508e3f1c7c0ce53058a364aa297cc7250b8e1c12643c51b26c5314602480e901412d5e2b1855518a1146e3af851a94072b1c1af89ee8a37280c9ce851b08620e2c2058c8725f2280c9ce851b0862009c0148b3316ae2c4297cca03273a146c218838b08164b445888c8796364be48a98b128a371d7c28d8c8704e6408a643d39d0a3606745018c87163600a4219847d182e4c149bd910716254e8e74e834aa6f746343928b12990f321c588530588164be2883c6ff0df64eba643c30b190d146e0ce91070a36408a883c3051d0d42fe04d83b908b13a1e1a88e870699321e1db8c8706a1280e3af8767273a280c218838d0716067420591070b624c149bd870925f242fc8a9884717c6390428b8bd4a6f74dec3838a30a6f73f1c53b5107a73a280c2188b33220e009c014840b26f61c2439788a710fa2c041c5802700522d5c8a98bf8a6f72d5c60052f19bd609546725107a5a24c82501c75f1406173c0ce939d06ba4bc49bd9107013e146c82982aaa6f70eac60b840b16464be4250845915f61934204852d1fc14c162d88bf70e124e8a501c7670ebe06741ae939d14064c1438fc51b0e3e0eac91c5305a642102c9bd8b23213a428c2aa835b16de2b6a501ca03140e2844502855526f6282496f89cf117a18d49824c87a5a2321c57953af8492189a9d6c56318994eae380834aa753088452953a78b76191c2f253a58e461c1254ec21f15394e8e7e38a6aa7430c141b4834aa73f11f4374539da53606729cdc4c1272f014c02784e4a703155445e81a5a19e3b020cec19d034a2f1a76dc68716023b6c8ba41a58ec6069298fc30525e92bce5798280834b1d7c0ce81a508164c7c3b38bbf179a2f042aa939726f64e029cbcc17081610bc23e92d327032dbc5e2537b982e16ec32392d30bca11f41d38432a67f15545b7531f8ece067498f81a5267e4dec5e68bcb0e1212849c053899d263d229c0c19d13fe0d6c56892390722299431d915da2ba1fd29bdc19d17854cfe205843107162efc5e68bc10aaa2dbc8a98bc4a5f32c0431692f8a63f06745844b6f96023b6c96f419d8ebe06725a6cb4d16dd4876112822314712dbe9c489de969b0d749c04afb86b62b6a0cec7630ece0672579c5c124392096575835b169919965b7835b15f506760d2819d08162f945f88c0f26ba30320cec7630ece0694412819d182e4b44219847d25a62d24205866517d24c7c5fa466588164cfc9bd8bdf06b61c245798665114e3d2431a8a3a8ccb16dc25b887d113e4e5c332537ba6ba427299fcb0d161e4cfc2aa935d109a2d9c46092dea63f4cfc2aa884d1182301c96fc6870e1e1cfa0cec825033a069459984310052009c5ab4b5f872643d2440c4b70b62)) (q (ReplayFast.packedGroup 6 0x19c404f91c105961b74751cea305f1008e13b85bd0ce219d423e842b07160dfc2f2802304ee0c149828ec522660d2c1b49001019a1b6404982a89d4703cc0d64ae38a92152c266842c851b06743b3828c95474584881428da7ba3a8c1468aa30b622b8c55f87091f8e28e2146caa316920a341ad8b16a53310bc28d4c5d8e121c3462e523384c648ca62ac70f18a948ce2058662a3170cfc19c51638b62197260dc40d1835458689293eaa28b1c9430f51118c7629ca867c4b7096a2f3a7a2c8671e893a8e7519384a1471c44332873e9e8320644154aef86d20dac5774ea38eca0672728c0bf0b192bbe0ce8e871d460084066841b158b15cc2a54aa38ec206769f08305033929063678ed291f71c8c382889f8b8a4a62440c563034906760ce8c748efb18ec551468b874a1392332cf4109e10676332938f033919960ce92dd0cca16c43848fc70aef0d6c51c428d8cf60a320d2c8a51c8e0692228c8a7114a22bc41b883f10c248ca13cc0e11f25067658a82790a2e15dc96e819d0cc90c0e3849162833b15549918709161223b44788b1711024f7c2078b07033a216c45d85930b2a3b0439f81b901c21a2c7c9419d961212dc41b8847033a135a13cc57725ba09e42d8853911fa2d243848b0b219e12e40c9834122223cfc45d88bd1d0e227c42081ff020613c418187bd228909e622882790ebe4582148c2910bad1d5e15a80e31da915de3ab87270aee12fc8c545778eae427485184c702760d34743854d0af615dc1b4801b004200a4216938301991d5e332875725ba0d341b0835b0e121df456947578eae19941a68361161623ec5844757961a0d34260929b15de1d5c8c54665a5ba4cfc332939d14822b14728539da73a0d6c9d48e50a73b18ec1ad8a52833b0e44250819d089e1544205853c948318ec52053959e9a123a56fc63715bd0a3631b828ca4bf205c3c5429190d6497a146c28d1126219c43e91af05224faa728ce510e614dee2a886770eb53d1e1588f46a5ef4dec2ca5161957e2c545858a43149a1c341109160a5bb11449c24e519ca246ba954caf106b62d528a8c30527464b12888c7110972158c8a88742a14700947434c75a1462c3a228c451214644425b3cc7516ce31fa888c451161d443e8878742958f2b141ad93a8958b4b7456348fba2224e74885445188a24f241ad939488a311443ae93e91692427447d829706b64aa247dcacf127a2b72292d38f15891146228852508a2146418288fa852f0d6c58a428d8b621b4c146829725ee4faa9e0d3e7162d2c161ad8b0c8e671c4433d852f960a1652228c45127d20c1438d852f27b511469f48733061a11424d1c5550ab2268a753c55527811146295845127ae031c0e58ea68e674fb4399918aa7db4fa447a8e870052009426f84d0a7d716c432f47778d0e1dda8c5d18b1d0d4fa63ae852115de1c0c260853511f52bbe2a4854d15de2cca4abc22112ad4f9e1ad8ade88a34f5c86481fb1e5a04dc0d380bf003a0ebc219845091f723ec74353e58036009409b53e388fa479c2194b2f892e2cba50cca190cb93f9e0338fe6a7c309e4990d32116214f7e20683931ea620ec43c937706a1427684e8b0ca7bb4e3c58a53db9d0e0d4401293da870f0e1c1f053db805213448c753d9872243b29ebc1ab035a4f560248136a7a717949e8c053045946e625a91b8a26302fc2c5427984f244c2725ce4b0e5d4f3e2418584a79b03d40fd80c909614f2e16f8a64a77b0f5430e4ecb88163b2a919d117246613c2448c6d311264ef444853c98ec62c5a217c47b085d4f1e2648704a78b19ec71d53bf88160e4422753bd90fa391c42c4eb39d663d4a9ddc55926cd226e430889aa76b4abc9ccc04d035d44c61829130a72b1d8c56f539387223d4a996c3ad0bc94c7620691c284f3194c13c48fb8036009447d50af830a42ba5b3c67918ed1d2656b82df14d509e699f82788e8b11ec21642798e8a09e43b48b670ca243b489883b507461c0c185830d1cee10b42a647458e921d1458652d1915a21d42fd4745a67e1d12643c5bb25a11d1613c87490e8a2c3c58a8b09190e1c0458d932d072243b498e532d9ea62c1c41a840d2731321e13c8749190e4c7658b92a9963624f45834c878ca244c23a4c74925512c8e1048c868e9309e43a4933f16454c062dd85e8a5a30f6c8c452af835606bc07380a4a4d7053493552598912473e33d86d0a2632d9c74585e69c7316ec8984b2396460d6c851938f159e2b543a5c40d26b914fe25b853e8e931d1496542798e921d2c95783ad0e921d2c71c83bb04f24b4438085c10696473c3a89258a5a33ffc2f55277a5962c228efc09b26010eee00e809b07763ec284dc2df1c753f46185834a8e971da41d6874a91f704dc47a477b8ef61cba3a5d09b265a1b8404d844f25a209e447d83508e931d143a58fd124ee1d441a687030e020c342a6874901360eec8ef81aea4ef1d2c3a28fd115de162c1d684750836113a7e8d3950a952cce23d858a8e970eb43a54ae5a24e0d2a3a5d2771c721d2c599844f00423f423a5cfb115ca026c37e874b04f20d2a93bc7450b0606743b44fd1880217943808e8695cb3ec493b809b15ca473a0cec19d1fa12bce0aa833284f32bcc0618279239d49de37f87031d1617aa71cc029003a16fc93b474587624cfc3a24aed8b6e) (q (ReplayFast.packedGroup 6 0x245603380630bee33b46db8d7f1ab2241e06c889d00624ada46fc78500dd11462ac870d08a2019c032852d11be24e431385bb0b5a3f1c49b48cb900e0e62245c0c300ca018c245939c918b170c8584715922224bc48c88cb0ab224ca245c3050671015e02b8919125e232c38a871912661564488405780ae1c9c488405780ae154448c86fb0aa6152448a405792321c1c37c80570e5e229c45288af108e391c4308af30e4a1c8447788c5124624cc96f83032506249c33b82c30d1a19bc2058e41122a108c48385930b2a122c0dc80b70ffa523225dc0fd097613c2579caf30a462442579c7290182019400f948f06060d843938af2996735e46598ce6a91f1c84499548d86aa0d8a780c40b0cdd33be335842c88a312d445388a5115e114441b8e47107e218488b8e8f1d8248f427785930b2a04741bb81b908da03840ef8f01079133b6033806119da17dc677548b8cee4a0aa44c0d903be3cc6798806ea90f0ec48765485898e15e4289513ba27601c28ced19d0e55520e276888ea9030c14855547f90ce21f488c947da7d6086c13182a6a483490475c4c3d8b5e22ec45e88bf10ce21cc3bc8c3ca8f7499c2f553aba16209dc9d554798cfe1c2c8e185b70cbe2c0471d84670bf60814a3c509b8c7a426aa3cc0e31e8d51de36e82aca8eb0b448c79206a8e718649fd520f88be483a894c2b7225142360df908ca0eb056483a5471813e115a514c66b145139be0e98e6ea4c703549314161820a0582944c05b25113dc61618f709e23016c7885079837241e2925c05b249541d60db942e911f05749078609111e00440019074a8df011475b546d90ce176aa35c0f51e711ab6137834e8d571aac3565469859645baa33c04d00a206a2a32c0c701921b02a31c151067151869ff940487bf0f7c3539188a8bf1bec37e810ea8bb16fc1d485e48f2303543c8545b8e021be419b54598f6e1e0262ac70918a9515e30b8704a8ab12dc26d545383a60dcaa28c7250c45504e8939412a89f093419954139c86504c015544d8b8208a42f3544b817a4c9a632c123035d30965ab8c2518c951262e0937ea78f13241c752a78e4e4f1a7e1c1231f85315e9538c56965b2cb47a98b469a7f0aac15682ed050d06962aa81a49a6f34dc65e8d3f1951511e34e8670a5c31c8c9705445839650240fd5443a7ee1ba2a20c589287f074c1a6539f89324e7aa1ed3ff1d7d50ee23a858a82f705ec19f543986aa2deaa1bc6e708a93afe2638ebea7a7032c9e95435858a0b2c33854038b7a179ca01943380a617929e9c0bf05e1403e01d900ea12308241424c598e02082c9e94c4b804a424260dcc4b18363162a18c37f00553cde1ab8f36a85f03f40a1542d859e0a1a135c65904d550ae1c5842aa8530ce419a81cf02a9166e2de859a9ca302ec72854278cee19c262ad2a718a9509619a81730679508e169824ca8432ccc2a6541f85ae1b12a0ec1ab0392043aa0dc41f089d506621490d09f3f3e7c19954178056505626785490e8a15322bdc57b0a91504e093810f035605b447a41e783ce50460a581d4a81f1c949ff8704a7d300c40375217a7d2331c90b8dbca81b0ce4a05c10d0e09502605e80bb06e5501e1448b48a80b1c9c97054038b7a19d47ae85e6a7ff0c1c9ff431986321c12a00c50309ee1c129fbc0bd017e1b129f4d3f727d1166e2cd8670a7ff0c2401553fd86aa2e6a9fdc2d50499392e3848e4aa5071c2494147358e6a4322612c559189526c661289b0a7f3073c1b95375a6ea2c529fbc25b049e333a9fac1e703554fce6748e0704aa37ba9f8c12303ce06a2904c727099648228b0d16114854fbe0f381d4a7db027c22a4c278e060cd24d8cc270ac630aa4d1c9a31362158c4d249b7936e26be2a989aea7d3377c90b8cd8a7cf014409b4b37966e2c629f0c1ed0ed1439e0a990e6a7bf135c7a984b5172d2ade55b8b1aa7b71c6c9c753c9820e04243825323a64642129d4c0bf019207ea9c7c30906694db608481aea5bb07342c550b583d642d2924c1cb06e53a8e7628ddf04b2336239ac1cd0355166e01185bd0cea11f439a85e50bce0dfc02982290b361a74351824d0ec63a8c21586dd05524924049802b019a133c2a4902103a207340d5812311ed492690d88eea42b24bc857c8d70c6a248a751c6dd2381166e2de87350bce08a42f280530cea0dfc2cd847d1d464b743b490af0d86030c063802b0a92162c38c920986121c12857c5bd0e2e1acc90a87050056041c90481af0a9207348494ea386fe11f421591f323820b2c75147358e6a0a9c36c938e8e6b166c2f1873526da4e9c3b447358b7a19d423e92490b361a8c39a4ea18e7238523eec2050fb9166e2de86750ece4e3c114822b1d4242bc3b385e506fe11f421592dd0b3542be2de867508fa1d9c9c785e3215e46dc361539d80c603041b98332a15f16f433a847d0ece4e3c750822b04521d9406180c705aa0b5c9ce90aea7472c342b18b0a95e70cfc5794c578e16315a9cec4290056133c2cdc59b0a9142be2158027273a0ccc857833ea73b147429981549d43027c8e082cb1d420be29c7c2ab054e024c9c1c2cb05f14c8e31e9160a5bb11f437d84cf0056030c90a86c2a2c30d5452a4ec584ae098466740238b7a09dc3388023259a0d3c16b875903a6409239ac7350ed1008e01185bd04ee) (ReplayFast.packedGroup 6 0x95c12e8c9b1a0233ec67c8e67063633dc68181b905d244ac1ba800d06f61e8472f8f931a1220042c8843520d6343432b874485d31fbc894825d19f2098464d8d011cce33dc12b8cfb0636340c0dc86cd01c60adc174828908be017c4098f2510a6203c83580830cae3a7467e47ef8be20adc36680e308be1fa43f287ef1e4a218c419912b079a41ac34c8f7309260dd41bd85590cae10d468487451a1940d60b98d009f0306d467a4d339a66343c1298cf9206a3402699c3ff1a0a0fd42028d071a6617dc1bb8f811155468e1fa88ab1a0d34ee0b78d0095ff0b940dc94be954f180c8d1450b95920d5c57f44ff954e34ea27ac4ff09ea1c12282c5050a163b1a4edc523067d26864bc89a093af1444382496ba7fe43924a0c94112d6276c08d89d692d7045408b8ac0928325ac4a0811d12cd286625c8a1895930d6c1aa8ac892f74ab44bd5331954e34f2921d24319bd356e9988d5b0876342a998c43d086e34227f9c0dd1fe6368295bc15d0289487e1bb912aa33f1204a39861900520f82836c08329e14146068919e9e1f012409c4ea3931212126d0c437256d352616082590f2d350e0de86090f761f1c0a19051031934967a684909a4346648c982aa9a3b0cfc8724ccd8d3a41b2664cf0f2496328e00883c6993f286c6ea8def04a233a250dca1b04b2094c6634a1b9b7a097c66749e9929e286c08d89e8993b328c6648c9f04ae3272664c25904c23472651cd251a42328a660cea327e527be6d0921f198125e6998897913dd316662c822e995b094c12c8cca994f256453581d9139d32966538ca5195a09546a44ca59a86095c6524cc399923334a768cc319923334a768cc4a9f7290c90e8a6c999b332412e825f04a63332661c25719854e9625f93a4a9f312242cb54f7867e0cda50cc40d143214f2a7ace8f29e70e448db54f185763c426a1c25904c2350aa77c6fd0e021872322c02f0c8a322442b8788a9db0964130825f1b754af637e92bca9d733e42e98d04a9d3065c0f04faf9e4a0f22451c8a31f5e47baa73c67b2135499e1db926721b1471e22c84550722102c8e354e584ee538e1868350a6130ef4984528f84ee4a3c15580e9014553862e0822921b12d560e68f2c95e30e4c3fa4ac3883a113a54ec0fd038a050a525ca4b16aa0884561471f8e3e2a745784fb39f662462a6fc80b1005537606e8f74936f08246bf49a3934626dc4dd54db8e4a0cf2a6cc5c30ce1535e13b827d04615356850842ca43719e490d91c2a9a7024c156486b85b221aaa68c37102a94bbe1c585450865474e19a8339039e50348e98154a1eb43d49775461a8c200aaa34c48328d13786211854a9b7f120c23d907a8e3b1c74357861e99a7131ca154cc99b7e334c6644dbf9b7e09541288dc89b7f36fc12d8de0a99f149c1df4cb180b2016c02f8cb083c716440f154cd80b2036c15880b69e370ad478d54c78aaa48f274ac70d0aa63a52332c7110cca1d0a8fdc379082647ec1cc54c1897246a2a23c48329812aa62e19446954f531c5538aa8a1f3112402490f8a99704242a444a5894a113aa64c69d20f5531e0cf8aa8a59f0afc1214c278df6309a7c2c5f5057e3e12914c46d259d361601a8379087648a4644c0d100e132160dc80e10f41320e1688286955f2abc6ea8e07049e37ba557caaf04ba094c6ef4aaf9b8a095c6de4aa99a36065468b4aa783363612552caa5190a2aa455c862b15612a966418aaf154e18c45524aaf8c5a18dc5574c838c6a18ec31e8c82990b531c64486331909531e317863919211f3601c82990f9a498a690c2551a4152b601994aca98b098403a54c3806601baa60c2d70d8152fe0f187c70fd552f612683231d8d52ee0128130a97300bc04454b78202050a845ce75211552d6080818ca96714e423d91f0a96306dc0ae9488a95f083c303824c9dd70ad477554ad84b601b2a55c37b08ca0f22a54c02f00dd2ba62388ae8a94f020c0408d149a67118c2368d32a94b20243ca54a3808a179411952958ec64a5417c506781da419aa50d0c9039206aaa4fc043026d527607681faa93711e41c283e0a93317cc90187d910ae1902a4bd095079252560068013046d524e4bf81d9140128465fb898f03b22842a48c2cb1f3a3972a47c37f0e89523623784630b2551f6237869a8d07108c2a6455d8d06157439f5479906e48429cec0db1ad201c299bc5530b294ade22e8490a5271bfc2a4854d071a1d1290dc4370da141b62e1861ea00715a405b475788c2071c3ab487590ea22fa6dbc4290a8d17e633d87090b6e3d247268e492136229c45681c710fa21d43bc865f0bf2017c1a1947890d716c4435887928fa175a6cfd3370cb935fe02994309ae3216c45d85930d921cfa6acc57920d9351e29d8d8699db17dc2f98e2089b7219c41b85db0626136a13dc27b04de06723cdc0590f35334601880ff032a0364579c18d28b201ba49cc437252524de18b8323070d249e078806103a63eea48cc46506f60f1a48ac1c52005241e33592e28e2b16f4338448b8eba015a228c0db00e1031690c921a80af23bc02b871512222464062848b126639142ac92830cee1142245c0570e2a122c394833e818b015c38a891109161ca419f848b018a03042c5891902ae05fc0c289330ab2522c032806300c2156494189151ae2367c66889071a8d))))) (q (q (q (ReplayFast.packedGroup 6 0x18fc6835513880e343c2018d0b07e6545c683463f8c7e544a49cc37912713fa62fa85f31a0e3fa468855338196031c39d873d2a663432aacc2cd19fa020c1638cff05aa344402d82af0196031c07184630d9a1e843cc88010f6e1a6439d873d1a1a163429c8cf5227a32fe1a38190801f070c02d8cbf101e3cbc799800f048932fe004800b197d555e15782c719f608143d7c2450f5e47b299ac6cd2669555627c8d0caaa71e7c3ff954d9fc633d27c0c1b703721dc66798447865a340a113c0830c32341c02f86071a1e033c05f80bb017a089c64d80f101da54fc6858cf719fe117c36782b1051609747c08ed2844f080c10d86191a0e181c68785ef019e02fc019825f00e2421c3bf87810f0e34243ed954d0ee21fb467f82b1051644b411382e70cae53ac367837f1a16111c216554d81ee342caa6845f08c6341c30c8d10aa9b03cc67b80f71a16033c3d4880b0bde020caa68d0711160044aa980b10576340c1968cf302ba0502a05c10b2815554e02c8f8110f5553607b8d0b006654642f7821b0efe1e1c77c88052a9a33ec30c860d1a22343c12f86c90c820f94a75554d84060ae4128823e9dc703bc64d803301ee342c06780b508ba117c23084631a12341c6868d110a1a526c30c953119f608f477180709f4303bc64d80f319ee03dc68580cf017a553467d8fa12a9e0932aa8cee5256d3e8606780ef193603cc67b954d19f602f47d08d072aa209327d0c0f319ee03bc64d815d036e020c02c80f71a16033c05f80bb111e13b4a6184e71a1a1dfc3c4878310f620cca9c82bd1a06344480887590d8e3e842c55551819e03bc64d80f319ee553467d8211042600a405f84f507c1553e22e845f08c234246838d0d0a0a526aaa6c15d0572413aaa5c1c119e955262868d0c9f1311847c4554787d6342a804c1d30eb219ac80455458e4a0c9c3098704aa87195c1435541880e343aa9fc06101de0332a9ec5991a1554ee0dc82b510f554e604182bb101d54de0b58d00892b02ac059845f08ba11842318d071a123434688949b28d2125467f4fa985660ae467f8fa919f954d623b87592a6716642c5553184a254be680952d864233ea89ac383226954ae03294ad00da33e40168207006a00ac1c18d04aa530c846795527879244ac2f785f51a2233ec9fd801b1ded52be071805f08ba0214416880f1b4252bc3678d0eaa4b05c47b4552383a20552a57c2af05620acc15b8cfd19f652bc6885521879217d4687551f99fe096c07182b70d9a4664173828b19f954760199518aa37083c10382aaa71740849c5492788d6249c68655118592072c81750c186ee34127dbc1c91f6d18fe1bb845f0c7e545c2e98cff01c61b3c46785f519f60b54a8883c72a3611f46848da1218224e2a8dc0ed00c23f140668cf3039a4e2aa88c5d3007e0ddc40687cb1272342440a878910262014a8c8c9b0c7e545c23e8cff0d9e5444320551981ba01c2a88c5f11a2217d467d82d500ca20543c48f2508be017c071907d2a22326c07680cd0366072c40782b51a05233e46783c8aa2f18fc16580ed0dba0be231fc3fd1a0a0ddc0c18d1105d217c489586c919fe204c7e9880529d618fc394833f1a01545607186cf0925544e1fe8d04aa2317bc0428d09010633f41748d1105a211f4a87c66b0d8a1d7c959550d8516093c1735187a9e233ec07188871e4a214c236805f1cbe17bc8cc918519fa0b4c8c38d030386542e67995098642340272fce5f1115541e2f894eb2256233e4678640aa0b1c0c37d85ef0be20e1c683550388f64bbaa80c31b1a0152fe02e87a1046e207c0098416a4ab020c92a47e98fd2037c67b8e671a011fa62028d0f0d960b04a7f94bf0fd153fe12b82551a1e326ca7894fd880a342aa78c2e91a1e405ca76c407193552fe2fb846d1e4a3ccc1e4801324014fce0c38d00a02f038c160825524512ba62238ae89ee70734686492788be249c6854693814e17cc12b8f210fb2200434986591ee63422349c3610d9617cc12b82b3202e1a4c23793f304851fa63f482eaa7e71f6442b83030c85417636585f304ae4174956c08119e94176159805d046e1e7c76981ff040a214c1448cfd0d2a3a7c32b83491d0d35262f98e9d1a913dce12b81b301663dcc243905d229e3e0467b505d88f2019c36585f304ae0acc89f8cfd1e421f6477c88010efe1a5432b911f088e341483e83ef19353dce0598d0b05d2341c7b9905ca25306fc67a505d870a11e43658e5b086610d432b8491202e214c4184f739a160ba4683838500ce17cc05981b3056633d40da81bd038233dc6798d0d0a1a1514a4d816d02aa0064a0782430b861f649498833086a3dca7c9cd0b0bde0acc74e806905b21e5c22f846308c2341c6888d0d00ce125467b80f92042340c4468cf303a23e4a74ec0010016417224ac1cd08fe019c24a8e9d019941ae042845d0f2d3a763028d0f01da326c30c8cfb04ae17bc74e8d0307ca34149678ee320f93e4e1ea83db04ae183c2f78067259e3be43bf94c500e2055c0168155021a503a74ec3db08fe1ae63ac9182892b1814687861919f6095c15985ef05a21ae43598cfd0106081479082370fb220cc0e6847f07b6162c2c785a11a161b3c22e84951a1210d488f4e5f86ee341417483fb1a1d1fbe8cc8cfc85d30adc36680e308be017c3f7912904c2) (ReplayFast.packedGroup 6 0x33dc81881cd040e461489e8d0d28e617bc683891509da11ac3d98815079905160a280bb080e092409e8d0f0ad633fc12e8d0119f20114a9341458176031c8c2824d19f2101c687825d19fe546c17840c18366031c64d8f8f1a1e03048c2824d233233e48188cfd04b654c46888083057a33fc6798f7d1a16553c06e913d1e2103067c78d0f193617bc303860d0c163444683846d028a33cc0e48cf701b23de40608d048a0b0bd467f40c181820924a98832b029e44d467c41459f1e343c3038d110c1a341c23681451a1a074c0e6850519ed051668384ed0bde06cc0a253018f662054abb4f8f993606cc05d80c7297a097c1308d0d19f2340467f918506420c6c18b832319e6340c1728cf71d5633d489e82f9053a3bf45548cfd0f561ec41a387b70ffe47bc0c88f8f1a1214e49f18d10a183031c12686071a1e51cc68385ef036602ec8609301297a3434235950919e613b40a2d5771cf20512a5ec1d103a6073467982e519ed4c066878ef707fa011498094eb12c14306687814b19e643042768d0d03a6073467b93f305c94306063814b19e609342f781b3028a1ecc30488150f0a4fcc64d8073000e0f2a818ccf904be096c789cd0f206233fa49bcf13126e33da789c15d19e63404a96957b297a343c0ae8cf307e2341c06c81b300b2073c68182c319ea02044078f251e260fec86083c89e2717dcabe4937aaf652f468780c7039207340e58cf319ea34346818f1319f655fc06d80dd126e33faabfc8b109da55f61f88d06a97b3404abd94bd19f63c4ca94557b88da118ca82d5471a0d52f62f98259058206cca5e8cf3039233dc06c8d48a97b0b040d9815d19ee07340e58cf51a1a340c04082431e1a1f6406d88011ee33dc467f4f1382ba33dc0e68d0d08de340402d80c72a0a036c06e8cff1a163df46878f13297a221c79295772af30fac683557789da0f32a82c1cb1a060b0c0e68d0d0e7a11bc67a8081036602dc3d087fd100252f468795050d3217bc8cc9573a11a33f2a82c0c70d8e399467f86cd0802342aa5ec1cb1a060b0c0e68d0d0e7a11bc05d80c71e261a6436386cb05f233fa789c0c9018e17bc2f8824d062e52f4683821309ea541249bcf7d1a1514161728d0f1936036468180c9018e161c67c825b19fe34048188d110586482c683860d049a466449b8cfd09ce14140418d0d08de3c4a818c0bb0c0e40c48cc82aaa41706cc161846d19ea44f40408f108b0f0b946878c9b01b2031c1038da7230a341c2f786071a2211b47bc91391a090b9664d80d9036603049058d1105ca55dc12f8cf91a02081c8c9957306460c5c2f786111a0e1c1467a913d1f2a465c3d986091a0a20543c2913500de133c003888b0792342c23285869f733ee467a55779936036483fc0750efe1ea478ecf9519e90b9664d80d91a0606cc67f82611e3a1ffc3f6907f05ca0d041448e5519fa0d1c67a520b993603649058cf4aaeb52b467c4ed781b2098476b8364aae7031c30c9184aae30a7417a520ba416326cab88d0708da3c2aab8c1012416326c78584631a1606cc64d919707c63412785c101010206cc785520b819202ec0608c9b01520af416182b719fa340c67f91d1039e33dc6798cf502ba3fa467c803304be3ee27f4c36b22d51a4e03380cd227e0b4c1648cfd19f633fc04182051fd2036c349920aaadf0b0412c845b08fe11cc23c86991a1a342c68480dd20d6157c249556d81ba1e6a0a1d13d02854bbe33892eea7174fcc77b4227841e33f41038cf9004255b430c82272716341aab6c20f19fa081c67c84e700520084ab58d0709da343424190210eb2074c7d091832a6a03e2ab4c20f19fa081c67c84e70052008415e8d112ad2408468684ed1a0e1864ab5c48107c155a615e8d11056233fc1138fa0aacf558cab2d5011a05558e15a82c319fe344407b84771f455586034805f08be0374ab0877f0f06202c77c956302e633cc1208cfb06364664681955f19f9090612c85f50481558606e8157298a01d4a618cff04b233e467d820706425584679556382ae326c06e85ef1116001c008806f0efe1ea477c956319e60c8418e8cfb1a060964967556382ae05040db818519ed558606e82c700ca055c22f831b06460c5c1268d030bde070c7bc8d052ac233e4a61877f10161ea44458011028155860e1913500a608b407d829d20da33f2aafc1c32a7115ae679818101de0b1c12685ef0ad63bdc0ab955f25d2100c1f98d051a16341c1bb845f079220443048efd19e9557e0779527830e3bda2b5c72519e6060467b8f811a1e00740168045008e53ac680831b1a06100c0c38d051a1e342c0c08cf701c2016c07783f31a0e117c1bb9527101a204479287cb0fe254e41cc8cfd086a356c90687450862343429c859109da15aaaaec45f01ba557caae802d006600d467c8d05040e44daaafc05f0efe1e0c40583c90bde466467e832d1a0644a4a9c555d81ba117c02f951919ea0204aad85ef0c0e0f246888f25065a340c16181bf101d556e8c9953119f1541e0798fc4a52b11741bc84129ccf0fd4687463f83020ba43648cff01de18fc02392e91ded18fe68283772a0d06062038d0f01da18fc68081811cce33e412e8cff252a0cfaa8bc6cf1b41526667c94eb2931544e67d951319fe101c68782570c7f101c68781830806459c68583f319f2)) (q (ReplayFast.packedGroup 6 0x2004ab74f238caa2a946874f13860e441c97c47af858213b42fb87ae9daf118c2368d0b1132341a3fdc73b19ee06dc0678cff05aa003c034815d01f2340418d8d032ac63b5c1b28d0f0ff6181c3c191852ae93b4e15d8cfc8fdf070c02d858702ba3b4c789877f0f06202c3d492b70282139c00480111a8634448cf8d0708be222ca9c85ef0fdd3c4e2c3806e9da7070c02d85870002001c0018033028233e43d987ad232620542f7888b1a0e18646888d4388c60b0c4074c85a252340a228c25508a11af668386bd0be2550235ecd0706ee117c1e48f25105a22e436495408bfb3414683837708be017c2c3800f08f617f46888d4319ee1af403080ef2a7e3e8c7d382c919f633f468185f703723ebca9c46bd88f617f46888d4319ee341c6828487001e326c2048c850bde17dc67d9193058e3e8c9468cf900aa46641268cfd004a3e8497786bd19e532161bb845f00be161c7bc83c902ba20546808cf32aba33ec18e8cf50582340c0408c849a87341c22f8d050b0e003c0c080f319363e8c2ce8cfb0bee3de449bc15703f517f623d8d071a0a121c00782cb2a7e102436c85fd1cca33da2fec6d9001e11ec165953f1936117c2c389370bde3de40ab815d19e6018c7b48019004e04342fe940e926f00d41bb845f00be161c959901119fa340c04181b905761e6c40787990f063dd40ab815d19e6556c7b48cfb01f649ba467c587090e34246ad845d091d1ff61658f388ad705b4796426b857a09aa0a1c08305163b4a060d24b078d003e2b58d0b0b0e003c68380c119f6050c2308d0d03a207346798cf519ee1ff464d88cf02ba3e5412c86091a1e1e1449b41438286326c3fec00f03330fcc6834143a55a1ff467b856b1a16161c0a180c119f606cc7918d0f04b2233c3cb8d0d057e340c0e78f1319e633d489e80750f0a06646a14f23801e55f249bcf75120f0f9c68247fd8ad6342c2c38143018233ec0d995130392072c64d8cf319ea44f46818081057e1e5c788825504b224dc67f8d0f1ec634422c3c0dd01c2161a11dc18119ed050e0078d0702860fcc64d41438ffa030467d82bf0476340c7898f7102851ff62f7800f1a0e030467d81b30192031c1f883e51a1e341412c8d49006a34443cd8083010a33f4a878d08801f15ac68580c119f601740d980c9018e117c0078cf3039e07440e48d0319ea343467b82bf01021644070880f016e21ec79287fd1052241c64d8f89091e1b1c7918d111ee617bc2fa86c31a1e1cec1fd8d051ab64accab94f738eda0f2412c83771a1e0fec6824f238ad6342c4838c9b018233ec02e800f19e6072467b80e108be33d404081b3039e340c15f880f0f063c9449b85f700de001c1e449078ad6342c22f800f19e633d404081b3018233ec02e81c919ee03840e78d03057e203c7928906801f15ac685845f018233ec02e81b31e4633dc070800f09da34340e98d0319ea44f415f8081101e3c44792815d1936241e20383fd1a1e3fb4682400f8ad6342c7918cf701c2117c0608cfb00ba06cc67a80811ee63e0c7b9856b1a163c8c67b800f1a06074c686859108be03844478c9b018233ec0d980c905820ae46888cfd07fa0f3468288111e4a1fc4416856f091e124c39d8d5b0d8e241a7b9c56b1a163c8c67b845f01c2223c64d80c11ee633ea007c56b1a163c8c67b845f01c2223c64d80c119f60afc0078f738bea5502791c56b1a16117c0608cfb2a2607340e58c9b19ea343468180dd09da22c22b5c56b0806326a2b5c56b14ab1004687456b818233ec52a856b01b233dc0e48cf3039a34340e58d032af209642fa84ed1f0a004c791456b94aa030467d825903660fac68385f5292e0afc6818f130ad63dc677280749e27072c0e78cf702ba33ca6a4c25905823522785d18f050d29560608cfb04b202ac4678d0d08d655e2467c0c119f606cc0e881d3039a33cc68192bb19ed18fe06f80db0b0f33dc0c08c9a8ad706cc0e781d319e644f49388d0c8287072c0e78cf71e3a33ca060d5090286101c2c38d11018202ec68783f31a0e17c431f88cf080e343c0c08cf70b0e3444679863f0ad633fc06f920b2ac918fe2c38d11018202ec00d82071dee061c201863f1a15089e306824c8287161c6888cf3193624dc0a182268b0f33cc06080bb018e295412690c128e617bc3038d07119e326c0ae8cf7039a072c67a913d1a1a340c2c38914919f343c0ab8ef70ad601140238cff1a0a53ac20183771a161b3c22f88ce94ab02ec00d938b19363c2c67b8a551ee53c2e0a18cf294ab081c67c8033041e33f40418211018206cc05d8cf7039633d41a98d03068e0aec52a90651a163bf606e8d3b88c21e6a52accfd19f233fc152828b146d161e3d587b31e5220542c381ff040e083c67c8cfd04d20a241458eab19fd161e12694730bde341c172c46b2aed089e67b81cb1a0607346868cf50182031c113824d218217bc6888efd08de0b0c3d88f0b10a6036c7b8422799ee072c6818cf5018208441078cfd06a60d1c52a41439936030406c815d0b0e34448608207041e33e467e803300da1dfc3c387a90fda050c68182e5256a3c4a0a1c1b3044e050a2c3cc9b02ba03640d9957b1a76000400180331e2233e415b82bd0b0e33fc7f48cfc9a7724dc06080d91f71051669d8ef68183542c06381451936030449b815d1a22) (q (ReplayFast.packedGroup 6 0x33ec040810d02160054012800f095e17bc8308aa71a0e343c34f87dd19fa1efc28886570cd63434684846b0a7652fa3eec1bf002a03ec0138205068e4954790819108ca1f4429c8d091e5210cc32b826c8d3f003c12b825919fe54fc64d45118f7e19a433587050a9a22ca257c01f001e03343f587bb03b60c9467a81bf06c2542467d810d021603ec0138025095e144434f8d090fba1efc7398cfd0a7232fa34fc02703b6144440e8d07064a33d40408015037e542467d805d0216043400f800f019a12bc3d0881f0f3e1f8c1b080fb004a0dec34f87bf19fa0814779835f04d11a7e02e800f0cae105c29c88b30e0a19a434f48b38ea6143c2c6451183b60c9467a8081002a06fca848cfb00ba009c085810d003e003c06684af0f42207c3f587bb06c203ec0128d0d1166342429d91ef068e33f43df86690cae1c1420b837b1a0e1444ab548b399ea1f74444c54908651f7602e86570cd61a7e3ee8cfc895f12bc686846b08ce341c68484f5aad613d44eb44af801e2074683845f1a1612bc2328d08895f222425384af0e8a477434f87050a1e162a40ec50d2ad51fae0ed832519ea06fca848cfb00ba0204086810b002a02dc40e8d0d0fd6117c22e8d071a121434830949a8fd7042c08681db19ea06fc04080152a1233ec02e8325016e007c007845b019a207468687eb0faa0d840128d0b1f7a03c467f8c9b04aa0bac36395471a0e119468488890bde3c8467e866b0f7d222635f86c30cce1d4c382481d88c211aca824325803e003c0678587019a11dc68541db99ea06fc1b0950919f6042c00a80fb003e00940078d11064a033c2c380cd1a1611cc23a84711a0e343468485f70e7a14ec0ed8889103a51f445987e18cae1efc67e41db8b0e342c23a8d0d08e2342429d80ab0f761fc40c6856d0326163c0ed8e7b19ed0c966888cf5037e542467d805d010200543f088a3101e3c9419284e70a024604683432599ea020400a81bf2a1233ec02e88a30f42207c3cf88531dba0c946868b3f0bee17cc6838d0f29360fb468483e71a1614ec94b8d04967f1cf41b0950919f6042c00a802528fa195c3df91e519f90c964518027208e341c680950919f617dc02e8cf5010200540df879f1dba0d84086810b0032009419291e5048a3c343828cfd040253fc9038cf919fe16f4a6b916a9147042c237846d08d234346838d091d0a526a3f0c7250bde344467a81bf06c2542467d805d01020434085801501f6009c00c80250e0a170c2dd87bf19fa0d4c10283470fc209a413682890cb2342445180b724aa1eec0c882310a7233e473982211a1a1d6c39e8ba09147009c00f800f08b6118c2168b2f1a151f86040801501f61f8479487bb0f32064423684690a72341c60b8d088f7f0d34143461b8c26186c38246c5882e0d04aa140ad9a16453c07b80f119ee33fc64d815d298900563628d110f7e341c0568015016a03ec0078309114617bc30886af0d6208eca02810d099e33cc2c68d0d26022452451c015055e2156012824c8d8b0b0c3628d028f7f0054ab28309015a005401382c30576344467e86190cd25014ab546c5aa020052056c015015a3444161956486631b140a340ad81f602b4240848308fa341c6868d09066233cc27689150d8b39e448c4331802a0434198832d1a0651d47694415a10633ca056c015055e0094056828719fa0aecab240ad855e007c00a80270032009489380ad049a08ee3089456815b009c00f8019224e0d0400a82af01f60094007810d099e132c679843319ea342405685ef0c32341c1a688a31ff63432056c6c506da481c59f401581520abc07d80270032007c012800f19f60b0415f82b3057234446818cff19fa3ce4685801522e60334a9f8cf7193602b41a0912719ea08ec14092a31f4a33e489786c10d7e00cc1288d0d0eaa164420a810d099e33cc219815d1a123deca2c91ee882b17bc05a80a90e0a4184683908723fe342421a91dc847733ec15c8cfd057e340c0568027003e0064893801505823444012800f0cd208ec686841509964ce4287810e882b1d6480484cf0b1908ee67d82b919fa0b04688866b1a12195c0568cf50682007c79c8d0b016a03ec29d91ef0f7e207c20b841506f64564057c3e51a0d02b667d82b319fe003c15780152a7e326c15f8d03003e45cc67b8f391a160ae467e82c11a2202d40548027004a0a1c33490c3061250143ac8d3b0d5e3434086956b19e6520c683401599f60afc68182af001e08ec1b982c11a2211f468484811a0e0dec2418d0d003e3ce468582b319fe02d405780ad01f6009c00c8341224e33d429d91ef0f721efc792881f082e4a5c32b8d05254633e410080150066326c1ff952084770b04688847d1a121204683837b0906343400f8f391a160ae467e82b319fe02d405880af015a0abc07d80250e761ad41408287053a0d0467c8cf5040214ec8f787b90f7e005442a80330ada326c2c8823a9e730b04688800f08ee3ea269dc7550cd21c1227ac47d0cce45fa15ec1c7063a340a108c2bd0422084c27a42bd80520f84a4d956b08fe342468880851e7233ec1f8820f19fa0af41038cf91a1a161c68783f31936097c0198d3b0ee307140e387709e73021423f8d0d0b0e07fc02e82c107e2343c3648f391936060467b8f6383763e2279cc5f30582096411f87d91066) (ReplayFast.packedGroup 6 0x334685847508e234348418d08815b009405687e90c7e4a2c67f47e98fd2215416682d3058e33f4681881d19fd21560568854916711d42cc85848fd3051c683806b19e6007c007845b08da11ac22f8d111a1a342c16a946b1f7a033418480f1021e326c26784cb0ff63942056d50101591a6e3ac8e50815b02b4687869b0b0e18fc6858cff058e3df234dc5ef1a0602b46878607028e341c688846d00d633cc0de808100b6005407d801f001e1e7c3d08f2f0ffe205427384ed1a1a1fa434d8cff1f7a101c6858c9b1f2e34241fd85fc8d3701ac67985ef1a0602b468786071a22016c0a38d0708da06f400a80810f3e1ffc07d8f2f09ce1fa42768d0d10a6009440e8cfd11460d0413f92e70512195c6df869b028e341c236806b19e606f4040805b002a003c39d8f090d9a54f42c548a3828e341c0358cf3010206f407d80151e5e13b46868f1102ae016c3cc87b720f2062c67b81931fad20760a38d0700d633cc04081bd01f6005479784ed1a1a3c440ab805b0f321edc8138347032641e47eb8cf68fd306f4166955919fa342ca99908c815b340c0a38d0700d633cc00f800f0c521fa416a8325103a116c22f80cd1a16453c05680f119ee1dfc64d87a91f29207603581470c521fa416a83250c2217bc67981bd0102341c02d801501f6009c00c801f001e1e7c3d080b70ffe2054304891523da3434273848307920dec684881d0e761634267940e903b42341b38cfd068219ac97347e9a8be53bc30e86ff021d1f762398d0a89eb1dfc03a435382ba33da0a3c06b19e6016c00a814708b611fc23c8473090234346848d0b1a22071404285870f4220cc1f283f11a0a343c3648da084db3cb467b4147828e18243c283f319361f7467d835319fe0f941f8826d1a090d4e012800f06a60b1c27a47dd87e6326c0a386090f0a1ec476e80150f2e1f7467f80ab06a51f7600a87bd04b21f5e1f88d0e8f7b1a4c038479784aa1144349c0050479051e0358cf3028e19060de8cf4828f1904681806b19e6005407d8027003e051c0a084e707e60f8464d85ef02ba0fac1f88cf71a02342c6878587092a17fc18d8cfa8c8301ac679801501f6009c00f81c323c2050427383e10bde0fcc64d815d07ca0fac1f88cf71a0a342c6878495006a161c1a985ff19fe33ec36782610c321e6c37488e48bff096474e8f0c86a701ac679805b002a03ec01385ff058e0b241628cfb1a0633f40e1808306a6203c2c395468bff01ac679801501f6007c00780cd2a7e033c0798c9b19ee05740db81411e22182400088de89eb3b5c688861904990d4e3d68f33028e3ff48f2426da0fa343a0edc6191a22118caa341458f7a1ffc7f1406b802a03ec013810b021a33d404081db13ae01ac68882cb05ae0b4416a8cff1a0633f467d863f068e01741a981451a0e207468684f51a1247bc2338ef4828b076c0358d1105aa33ec13682d119fa006405e82cb19fe3eac12a8145193509b60ed806b1a220b5467d805d19ea0b5c68182d119fa0d1c10282cb19fe18fc4eb80cb0102005407d80270fa23ccc79487b7101e09b40c884650cae1a4a1a9c1db00d6344416a8cfb05a233f410282cb19fe18fc16b8d03019633d4086810b002a17bc8308aa71a0e343c12b87dd0fae08fa035c9d703b633d4040810d021600543208cff058a0b1c67e8cfb0f2e1f4403585ef1e4234cc64d82591a1e0d4c2ff8d0686a733ec02e800f08da1e642c380d91166342a035c7970fa2076c3208cff058e33ec02e8cf50592340c1628cfd068e0814085835313ae020400a88a30f321fa468385f7240234cc6808c9b01b201ac67b816b12f91fa60ed864119fe0b1c67d805d13ae33d404080150f2e228c3cc85871a160b2468182c519fa0d1c08583530cee032c01383e11d0a425c1f68d0d1a1e1cf42f98ba28f2f33d40ed864119fe0b2468182c519fa0d1c1638cfb040a275c065801501f6009c79487b704da064432b86590d2714e42198d088c8354bc320825529fe095c64d8e671a0d190631f89d703b633d404080150c823434237869319361e5c68387e90be6399a3f4c7971a0e060467b805d0c7e1e7c3f6925519fa0b3c68188b50d96399a3cbc63f0bee494467c94f10fd2342a349c9d719ea020400a8b3f13ae33d404080150f36352401a89071a1d190631f801500320094349846308da228c6858d070bde0f8c1f783ed1a0a326c68786cb20fa52643c387ed100a0b9c7cd86408d27017431f89d703b633d4040810d02160054013879f0fda3b743498d030f2e326c0c08cf7116a1b2c36694fd1a1d1e5e4eb8cf5010200540ed80cb004e1e5c59fcd070bee3c323cbc50d07c217bc3cb46938c7e032c05e82cf20ba33f468782052346480464d86931a0d275e0ed80cb017a33d4086810b002a009c00f80a7016607040da81bf1a1a33dc6819021030245cc1698d11193633fc67d82550d2648a46834693801e1a4c2868d0f0bfe0f82459c56b19ed207e2018d0a8fd709648398d0e83b7076c3f0cd030d8b0c74680451187ca3412257c45b01f60094240848308fa341c6868d090a7647bc1bd86c483b7542467d805d19ea0204085801501f600941b081bf03b60c943f587bb095e116c240848308fa1e846838d0d1a12207c29d91ef06f60d1c3f08416895f1fac3dd81db064a33d40df83612a12)))) (q (q (ReplayFast.packedGroup 6 0x34443de8cfb0c2203c468580ef19fe033c05f85ef07e6341c2758d0f030233dc007858f0b2234343fe82b51a061d6495883271d7e162a3fec1b708be017c3fe880b10f600341e447fd8d9e1f9417547bd87e6341c2758d0f01e2342c22f80ef19fe033c05f80bd0a0a17bc0c08cf70d3e0acc42a87fc8a0b0fcc68384eb1a1e060467b850519f617d43de80bd017e033c07780f10d3e33fc68587fd0566117c42ac6b7248a525a3dec3f31a0e13ac687850519f617d40cc8d11030233dc030800f10aa228c67f80b505961ef468580cd1a12117c241837b1a1a0f2473088b8914733ec1f981991a2213ac6878061001e095c45180cd08ee051468548a389d6343c12b83f31a0e17d40cc8d11030233dc16882d719fa340c7908e7d116921561f98d0709d6343c2828cfb0bea1b1c40e8cff04ae29ba40ec199270634422fec0471ded14160cc8d1109d6343c0c08cf700c2003c16a919927f646147c08cfd19f217f406684771a16546c40e86c70d9e141240ec18119ee066468884771a16120c686858701060fcc683805f1f120ac49e98cfe8bfb020c1f98d0700be13ac68780cf01de03c467f8d0b05620a2c12e845f148106662758d0f0bfa17c40cc45fd8bfa207a35ec2b7101d17f61f98d0709d6343c1748cff0d92161c0c08cf707fa341432d86bd1e4a343441685fd1b4234223fec2b308be17d4a8a882d1e4a3ccc80d47fb89fa34323f3c5011a0d1ef623e82cb2a7d1ade0c08cf7002a1644a928d0c8cb7117c7f544eba7e63d3c6804345830233dc22f84831a1a101c2c895151a1d05166838cfb0566017c2c3845b29e2344423e84831a1234340428345292e1e7c43d85f51dba1dfc0a28d0e868b06ec0e28cf719e6060435b8c9b1232204c40a8edd0f121ef20a1cd1108fa34242418d0d06f602140ff805f0b0e116c11c8207041e33e467e82b10516552c0a1879f101e3d1c36787e31e4a44b41e383c90cb613ac27484ed1f5a33cc1a284468fa733fc367863f090211e46888d09049a081c1078cf919fa09743f34227a32633e401987d3090211e46888d090422343c12f86c91fe61442108c211044d1f4e3e9800f23b11fbe23f83e509f23414a4d83f1006a342468787eb19fe09843678ff28fd7003c3e98fa28f5f34043f58cff0faa3e0406c83210f5e33cc68587ef227a41b23f7c0f7001e116c7d147eb8576020c3ea8f8101b2016416c87e904c2096c6878cf92aa6081c3f5806f00ca005401680351a0a50c41f38d0908ca341a3f5c77f0fee55323f4c7d51f0233fc31f80151a020c84191831719e654ac89e91948fab0574a8547d381e633dc07b87d19a161ec668087af86420c6c67987ef1a051e662438255056618fc02c85ef1d3a21ec7c984631a1e181468846b98b7a17aa18cc17302aa13dc28183188d6f005400784e70a1b05b40aa44af81b233dc25781851a0112be2c38d0b001e03641364325993618fc67f85871a160b2c16382c51a2233ec67e85f304b23c843ec8815064a341c8958377082f0fdc6824325993618fc67f82c719f609641658d11058a33f41648d0301b233dc1929537079f005400781550a1a343439e87d319e90c9606c8cf70b0e342c0078cf3064a055c79643258c7e33fc1638cfb04b20b2c68885f3058a33f47908ef90efe1f5430480a70282000c0394191a25221ea0a3c1bb22f902d607b87fc815733dc64d815d015602cc05a819100ca051c67d8cff064a340c3f58ee6864b02ac059806519f6030c22d86250d3e49746874191801e06441658fbc828f01940a3419199ee326c67f832508b6003c066888d19f60f3c68187fb0b3233dc64d83250166116c007858b0b12139c3938539098e44f467a92b71d8e1eac3d887b70ffe06447f1834119fa0a1c3348ebf062e34021e7ccf7193622341b2d50119f50c9616a8147911a33ea00ac01519e905163de94ec815b120c35c406b8cd6320a00fd095292a0f3a00ac0ad0f5e34440358cf3037a02040a38d07002a03ec00f800f05960c940a280cd2a7e03cc07b8c9b19ee342c0ae845f1e2105163d78d1100d633cc0de8081028e341c02d801508b611f424187a11a12343440a837b09da0f1a056ccff028a02b467d81471a0e01ac679801f001e0d94681841708b6117c49386b70199105e67f83651a0618fc3d78d1100d633cc0de8081028e341c00a80fb001e3cbc27384ed1a1a120c93f4365828a18fc3d78d11015a33ec0358cf3037a02040a38d0700b6005400f8025001e1f443cc879f1162207445187b710321ffc27384ed19fa0d0468684af050e033432b866b1a120dec20b85391ca21cec1b247d1828e341c0358cf3003e003c22d845f019a342c07886b7a29e326c4468cf6828b18fc3d78d1100d633cc0de81471a0e03ec013800f01960b5c1688d0319fa0d1c0a2881d032211ac232845f0a7234346848d0b08661adc2cc8ef08f5f1ebc67f863f10a91ebe3f480cb028e341c0568cfb0bee01ac67981bd01f6003c16282c919fa340c1029557068e1ebc27388ab10aa34343e885870f6e342c93d819090ab051c683846d00d633cc0de80150102016c3d088150f3e3b740568cfb0bee21523f4c1471a0e11b40568cfb0bee01ac67981bd0102016c00a87e90f3e1e8476e881510ab406412247e9828e341c0358cf301f6007c00780cf0b0e) (q (ReplayFast.packedGroup 6 0x34341f683e31a1e341483e877f0f0e1fb445a8cf72056064c8148cf48333011c64d863f0106016432b86591a122ba4682803500e21dfc3c3880b0fda066417388b5051209946808cf7064233cc0e1887b08da11bc6838d0d223e168481584a1033a297a0ccc6cb0cfa19e468783ed1fd6341a0a1c065001e050c6858f151a12089c0cc8d06846f098452a42278286342c032800f1f7d06660a18d0b00ca003c0cc8fbb1a19084621a84128333050c685806514aa06040238c9b001e033423b8d110be20adcaa58f5a828701940c082d9008e326c00781431a1e098406681990fa6341c1748d11090611f46868d090ee2542c27683311232000c28841999a1e06641ec8d06833317bc22d804719360604367863f001e0ba4688848308fa34346848f971e4a205441687892a2a22e4a62858f126e33da0a1c181008e326c00781991a0e117c0a185ef0c0e182c3008d11056e1b34108822704b633e4680918706360c8434c86951a060c5c67986570e7a1c140e18d0d1e6a342423d85451f21089e31f8047193654640168007006a00cc4458d0519f2204c2f182070fda08c414482e68423011c64d877f1016397a0a1c1991a0e060416c80471936003c8c28cf90066096ca8c87870fda547c126814323b1066630682108303011c64d8cff0302343c12083451a16066467d82c70c1a089a0ccc3451a1633fc1208067001e09ac0cc84631a220b2c066419999fe066411b8cfd05720d146858587008e326c02c82bd0106203c79991e4857b09ac67f824100ce003c64282c9019909ae11b8cfd040a0ae40238c9b1a020d14685858719fe09040cc80590196116c23f8479090234346848d1104d60af40e28cf284d7196404187a10f3e20043f1869504d61b1c14482f4846f011c64d823704a233e41e78cfe846f0d14685858719fe09040338199001e34042578fa7088e116c23f8479090233e46868d091a220804042920305823b742758236895f34041a28d0b0b0e33fc12080670332011c64d8059001e33f404182b91e423ccc76e84af019a116c23f879f1a1a13ae15e91eb19e512be67e80830b0e011c64d805905960b246888d03190a350a223c3451a1633fc12080670302343c0238c9b001e3e9c223929f08f21b1c6828d09082b00d47f9434599fe060468783ed0483060452a8d071a16117c0238c9b0b0e0d140c08d0f00b2003c7d18cfb082a12bc67e82f904820b246888d03190a54e479988aa895f003c9278fa6888f0b14ab8441583021b8c68743cf858a353a1a9c7b119ed0d160c080cb2092343a192c4871ab63fcc1bc95190cf21dfc40b84128333066467d81811a1e090468885f71a0e06043eb42418db24e0a0ccc5ef001e0b1c8ec8d2127a506060238c9b030217bc1a9819919f61fac8c9834519f200cc1208d070be23444038847d09061dfc6848d0d1016246468084ed2a51090616380471936089c3ee41998302003c2f985f51a22341c1658fe68303011c64d818100ca33ec12c88e1008e326c0c0806519f609640cc806319e6030c0238c9b001e090446341998e4a019c0328629257a018c19c86211a0e011c64d95610b9a342a0c0c04719360054007818104b2097c1a98cfb19f234047d182c7040e0c8c22d8317095e44d468283d91a0e3de40ab87d50c2d06060c08d110c52011c64d800f088e066467d8621058210547d380cd19fa0c941648f211a063be43bf807502ae0f3c67981c32af617fa0ccc44703023444314800f1f46116c1ec8d0729de13ac685847108ea559c6848d0d008e326c1bd912b102a1e2404282c7001e1c943b881990ee601cc06c81570c2f40bc67b44eb808e326c00a858709d633e41038725226a341432d80350a2320543c49518888f011c64d800f088e33ec3f582c7232633e41a284eb1a0e22641138d0a8a0b3b1c12644eb808e326c019845b210e01c4684877f08f6202c68695772a15111e0c08d11008e326c00782c1082a3e9c0668cfd064a3c8477c877f088e341c236876c888f011c64d8071006a144220ac2c1008e326c00780cb08b60d143b68d07113211fc23c8d0b1a1a3424aa5906a868b011c2578c9a8303011c64d800f016a0b2c68580cd0b0e116c240847d1a0e34247cb88131dba0d141a99087006633e48c9818119f50d4e0238c9b04b2097c67d919319f10d1600780b51a16011c64d847d1a1212046838f97102a1e244098edd0906343422d85870596060467d8617033254240378cf302ae090681783528333011c64d8015000600d40198d0519f2081c89a832b0829060602382411935011e0078061033234442828047030233fc165881d0d4e03320c0c81f008e14142f783f31a0e066468884eb1a1e0184007845f0d9e228c16a80cd08fa0d14684882d06f63eba023c5050bde0fcc68381991a2213ac687818119ee018400a80ef01e233fc685845f0f7a33ec30b804704ba33e46808045040e0c5c7c0802b047644d41ba838b1a0a0f246848f25295d011e3de8cfb09d6343c0778cff01e2342c36783f31a0e117c0c08cf7008e33cc35b951510621fb445a8446808f1ef467d84eb1a1e03bc67f80f11a161b3c1f98d0708be033c28285ef00be060467b8061002a06dc3fe9515105a20c44148f250fda0f2432d83cd116a00341bd8d051a0621ec68480472ad250c23fec5050332) (ReplayFast.packedGroup 6 0x604005814519fe3414132907d04b6343c67c8da7230a341c2f7865a8303007c67980af008e326c8a78f1d19ed051600f8cf30386011c64d80af019e02e400a800b19fe340418b8323028633e4019825b0f35050e1039134801702bc0238c9b01e60d4a004c01f19e6340c0e180af019e011c64d805900161894827825904aa33e46878cff001221ec788877f000601ba004c0af003e33cc06780471936020c0048cfd02824a7c3048d050f0a3dd2005c01f19e6340c0e180af019e011c64d815d19ee03cc67f8255044e0004005904d08a1007e05780cf008e326c02c814309ce05140798cf70322202c0c0801f0faa340467d831d0a02340c68381b9057e4b0200fd50919f606040c880af028a03cc67b80cf008e326c02c8d01063a340c0dc82bf10f6020c00f8cfc830302bc0a280f71a16050c22f84612a92341a00fd50919f6011c64d801f1a02094467c82591a1e02bc0a280cf253e34147ba87891066060200fd50919f6050c0a681911df21fdc057814501e633dc07b8d0b019e011c64d8059003e23247d5878319fa08dc1a086c51a0606e496782bf1a860d9c2f7887b1a221cec9fb845d0cd6342211bd50919f6064477c8fab19fa213c057814501e633dc07b8d0b0286139c0678047193645ac67c8201209e4a8477180b10582340c68894090eb21cec68682058b2215ba0c8d52f10521dfc0238c9b003e09641288d0f19f234040c0c0af028a03cc67b80f71a16050c06780bf002a003c28084f70a0613f439c83191a0e39d468685df08be44e42c8848f1172341421a86c7119e3c8c1c685c30859007e057814501e633dc07b8d0b0286139c28084fd1a0e343422f81bb003e0afc3f0414582861f9c67f950919f60acc0238c9b04aa050c27381450efe202c77c8181046e08fc00983ca8303050c27381450efe202c67f950919f60acc0238c9b04aa3be4685845f078e004c11e414599fe542467d814309ce1fec159804719360954057846b003e06ec67b914f2a321e5c003905f0fb1007e05780cf008e326c02c801f046e342c80380012a31050e00a800f048102be0a28d07015e050c23f954b1a19050e057800f032233cc0e281b71a1a33dc0a181570675050e0a28d07008e326c0c0814319f60954057819119e6070c681800f00ce071468690211a22081468586cd227e33f413582b30c7e09b43bf87871df21fb479082e72a1a17bc1448cf91d9a0f820c8c26b040a342c0c881451a0e019c0c0814319f60acc0238c9b04aa0054007815502ae09b43bf8ef91f5608f41218cfd000a17bca4d837d019a342468282d1064a3442136c047193606040a18cfb04aa18fc03a426b815e0514683826b19e60714aaa426b828a1f9a057c2051a1606440c0814319f60acc0238c9b04aa18fc0578d05006a09943cd877f00163be411e40af84d633f40c881451a0e019c0c0814319f60acc0238c9b04aa18fc02c800f015e203c0428d0908f203341688d1104da17bc74e426d828a341c0a18cfb07ce24942f98d0e84d706440c0814319f60acc0238c9b0c7e0164041880f015f011c64d8181028633ec12a82051a161e0c1328d05028a02ba132c0352a3108160a295788323051468381911a1a1184aa34191828a341c1f284f91a0a551c0238c9b006a02cc0a28d070302050c67d825508ba5464684877f0f32526a0a2c015001e05140598191040a139c120d03502a905160a28d0b008e326c0c0863f028633ec1598255046e1db20ccc157002a003c273813f033108160c88063048211941028d08848305146858181028633ec15980471936095431f801f046f17d452a4205828a342c0078f15028a342c0c0814319f60acc0238c9b04aa18fc9148d1114aa0b442fa8cfd1e421f6477c88150efe0f2c0038450832305146858181028633ec15980471936095431f8cf31a0206442f782051a221db42358d0d015606140d78e58840b011c64d8181028633ec15982550c7e48a20c8c181028633ec15980471936095431f81911a2217dc23689251e1906460a28d0b0302050c67d82b3008e326c12a8a550bea3d6c684819119fa3c8477c877f20fa105a0c8c6db256505161e08181028633ec15980471936095431f800f202e051422f8d110eda17bc2fa8d0f032233f416880cd00c633cc10288c3044f0164407879b1e661a4a102c1c3044e340a0c8c14319f6011c64d818104aa0acc22f863f0eda17d468785ef202e34441e081450322340c16b8205044e41046794227838a343436b9010840b050c67d82050106117c0238c9b03020acc12a863f00b2089a0c8c14319f60814041845f008e326c0c082b304aa18fc02c8191044f203c799823c83330554679419188be011c64d8181028633ec15982550c7e005400781c319e608f43ec8ef90efe114403a800702ae0554273905e8287011c64d81811a0218fc0a182af05aa34441668cfd05a6340c0c88d0b0d9a118c0418059001e1ebc1908cf719e606140e1887b10523fba0c8c1430302011c64d8237059a33f404182d31a060b5468882af0c7e011c64d81910d96343c1f683f91a0e3414236803522521e6a0c8c2af059a33f41698d030c7e011c64d800f033206443bf87e500ea22d40ab826c8323020c31f8047193601640c84199855e0b5468882cd19fa0b4c6818199008e326c236846f1a0e))) (q (ReplayFast.packedGroup 6 0x27f6583835d13f927de5c989f7023a2c0a15fc2bf05763772646c33f0f5932261ae8a32827713f409d4c858dfa1c0c7854c7d8e021bf4381918f25ce320c30f4c478972311ca604c6b984a31aa631c125025a00aa4bec1b512f91fbe07a87ee8fcb1c3c3f246d9836a1b6262bc1d32a690f7e32683de98ab1c4479e4c4981065332618c0db29891e460df8790974709548bd4ba188ca48d25ccc43725292cfe22f901e87bb1c8c1ee450b8512142a2b5c1c90ad514360e4850c96671d64a23471d8b861c72598c0d12951297e0178c8882d305a48334a558e7631524f1c72913c5185e0d38616948301fca534a1d80c251ba505c47b288127ae184940c93d3036c84449e38e12315a4ebc30725f1146e32b851a8123024498c49b781ce423a4cec04f1d6d25f606994e892eb06f4a5b493788ce10dc2c892971e823c7a493c28f2971241e02d81c30f3d0ba60318209020a013c01582cf1d3e073c854834905d20552472c03304be5462470c2d10cd642a246fc6fb25711cf60e3873d2361233e35383d925a523260978127113d231e1d6844e91870e4c87a48b1951618ec61848ab8b263b2c29e48a389661bfc9ec84d691334d04398488f85b2121c36a488d876e51742f286ff0b8213947578a0a90eb3a4472242458582091242ac4b50e1a1cbc7a188a7114a22bc41b883f10c2445c74784f10976164c01e81b702b2047c07087a71fb9207e03d809301f1207640a865a900346641a547f78b76484c30e82d50fed1ff612482188ff719fc61e93668fef120c36047ef88ee011a3f5c7eb19221a1c64a47eb8cf619fc64647e99926326433c8c968fcf36d46be815d19d51f962db86870bf51f8e0dd92848fc31c8419a94d106711f762de87d7875a43b23eac67b1e8a1fd23e9c6750cde1f4616886c28f7b312c95547b181e607ea3d7c67f260621d42fd47ad866e0ce416985048f3b366c6b7815d199d1e666ee83471bc51e5e22f84908efb00ec1cb94a501151dd62d686eb236619c2288c05f0a211dce055861e8ee307442c5476d9ece08ba39fc12f09c631f239cc4b50e1a4672379c45f111d1bb60db81e08db3057c66846c58e020c2418393508d7b03cc0f946b7875a17b2351c9e90d46045c08e89748d47267408a8b308d3f19ec9f5469384be174c0399227073519f6233914a8c8306b402481aa8c7f013c02581ae8c4b1e74a0f834a8c2f039c305c049014514be2aa852e8bff19d415585cd88fa47ca2c3cc25190116062e581808adf15bc2c08cbb04a236622c0c25b049e32e22b7cd95196e09546c94511a43e11b43ba44f58e223cf4851911d1182056491844eb84ee0aaa26cc4890da112be1c68430892b219c3f986f30bad116e22d8df31bb60944678445b995a335412f8dc088a353245548e5b2419111e0a5830526b5105e34e88c487f31a8c80e43ed872617521eec5c507ba18721f1c6ed09b10f3e1ed9212879711641b3c45506fe10ca1b2c58121cd0d4e013801d02610d161a28117023627aa1a2ca1d022a2cd219dc33b142e0454595433b822e046c4f1432588f645b2191cd771aa2056c672432198921564631431d8df61c0c19b4319a7f619c2174c5c9254d050e032814285cf0c1411b426d84da2e62166c4290cdd0af613e91bf206d09b61aa8b3c84d70e44205947084830e44920423f87ee139211bc549044f1534a1f8b3283b71df4638419983a6162a0c8c2770ce906062118674816700ac721868a815f309439f40ab8e021be419a404785ae45c200fc157026a34da00ac0df0d79003e070904280170134a1840058d761b0c23e8674800702bc001801f19e6011c64d800519ee0574067907e80133b947ca4003800602bc05f80bd008e326c0048cfb05660b0415c869f04a233fc6888cfd1a1e33e436c829d05e500260028cf70006011c64d800f2a02340c15a95630fa233fa002c0af01e633fc00182b51a060acc1b240038006001468380b3003e33cc05780cf017e02f40238c9b001233ec005846308ba34446848385002a03cc67b815d1dce1a7c687860507ce0f8468284e72aa23dd200ac003001233ec00584611a1a121c0028d07015e02e402380f909f21252005c01f19e602bc0238c9b1a16453c07b8cf7111a33fa004c0af008e326c0048cf90016342c8a780f719ee33fc12d87e8801700146838047193611842318d0d1a2218643f74009815e02f40028d07040e076c1264005803e33cc057804708be11b42358d0b229e34440558d0c8007000c67d95010011000e0028cf90402000c826800519f2011c64d803300060602002c003003e33cc05780b9008e326c00a800b02ba33dc8a781910efe099468280050fb23ccc40a81990106021467e89b71a1106660238c9b015e007c679815d19ee453c1328d05019e0164407819907ca341c8029518800b000c057801f19e6011c64d800b02ba33dc8a781910efe08f40238c9b000a54620c8c0471936007c67980af019e0164956864110f5002e00f8cf3255a190400180af019e011c64d805910f613d2001c01f19e602bc06780471936016412a8cff01e633dc0ae81b7255a21ec3bf800b00063c42005c0af019e011c0378c9a8013340c004800b19f5060605780cf00e105160a08ee52959002e956801f19e6070c05780cf017a011c64d805910f6203c3bf8f250f5a) (q (ReplayFast.packedGroup 6 0xb2416587729edf0924a284f4f9e9e2ff27adc361261d35c62ac9117106e35c27a7c63d14d93d3633b8e4a9e8f0d745884f45820a0ce27a1c7250c3e51441ec86c09e8327aca144f3d8296033279cc559250523ee26488fa8eeb0d843ba4f35813e06b2435c67b10d51ac635891f708f241ea799c2a91cea350a70ac86510ee4faa695c19b25b1349e70a8d2b087210dc6934d2b9c2610f46954e159a5a389421d8e14995f35cc6b5825b195d223e44792389e5f3bd419c4f29854e0aac728c0e905f10cc60e280fd0661005e00b8e509acb005c6b24f23802e4b226c1c0171b0535a600b8d689a23005c688499d802e2672631c01718c5266600b899892d7005c4b54971802e25c2464c01711911fbe00b87ee911b005c446473f802e1cfa15ec01705791b1600b86c4864b005c192489f802e227a47dc01711f50fe600b83f89e2b005c78a400b802e002a6bfc0171afd02d600b80b4808f005c02340b3802e02ca790c017281d3c7600b90ba95cb005c57246ab802e1aaa78cc01728d13c5e00b94169e23005c85a4f0d802e504a784c01728613bee00b943c9deb005c9ff4b2f802e2cba778c017224d3b9e00b92229dcb005c8634ee3802e46fa76ec01723a13b5e00b8fa69da7005c8b74ecb802e44fa763c01722e53ade00b8fa49d5f005c84941e9802e07a2742c0172041033600b80cc8057005c0154e43802e390a72fc6af21b936de48890b09b4f18dc4f34cbb8de20fb264ec09f055521ae3bc886b0da527be20690fc93cf2d7c4f3493380921392497c7030a9924ae2418fd49247005c6b48db70055247e3828911802e3dba44dc6af11891e4e44d84d8870309cc04f879307020e2c22b4793802e4db40154269802e4b342a482731ad1080e04c863f0555051606d8144807300e4149820301121e4c134490d81e64bca480c249228923be082815491af502c0aa448b86ee0e5a120ccbd19ce164467240c58c12483a061c9ef033e3272032c10100c902e622f83c680cf14e421540658a720632031c09f0559015e41d862b00ad0186053806e80af16bc8d0402189c64f9a00bc017125e1d94030401791de005c49180671256015c032806311ae32ec4528e4706aa2404199921906c24c0c4994017802e0082030c521091500860338057018602e4032806111ae0be4660401780ce030c05c80170042192c46b82f90466015c0328061242d019e03389230c9a031474289331cbe005c0108233276648fc9d3890d04822442062c05700ca018464f88d680cf015c0338065018a369c48f8e9d9b9e36f42fb8dd6923f3a74328891f11ad369e00b80211b4e3a762f78e5f0e52485402b80c500ce019456240c580c6015c03280c506c20cca748c5af25a1031633b8e9111de031472f8e4d12653a462f790af1cbd015e4778057018a24ca742c64d244139f633c86d09cf714b419f4e61a4761bfc86640579cc2015c4888e678a42276a730c7650a660cfa02bc73b09ce015a72fc763125d39463818d691be709f41a84dc180a24e626dcc30521a936061678c849abf46649624d07876e49a2525cd070da128be2e082070bcd289e21c88848e3f1c7c5254a23944e288c2b18a2e968f065c3c84b3d91fa2cf45a34d359b0236e469a90811abd33266d986cf1b490306060889c903b10f401d83770cb6537c1cc40c1903a1eca006ccc9001a030268cc07f010a34626dfc54508f650aa6d3c6510465051e2c881469b3336c469781971b1d365623683cc8d33118c15b86cd0d311eae3d587cb07310cc627683309b27117421c848f1e9a02326b2ce4309c93446953946087eb0ff41fa84071a22081c0228061029208cc85d94a29a23101c1fa8d11040e508c1fe818728b6528a688c4071a211fe60df908d068e1fe43db818e8b0b35942c24d838e0a35a626784cd005534461fe8207008a08cc2dd94a287eb011477b80bd230a0ff410383f50c0e1844a5143f59a220fd46b44d11808a3bdc05e9185040e34441194d69808a3bdc05e918507fa081c30994a29acb1d842c64d6197fa44446084d5b88c61b34249416382c6041478b8154997f194c65f43e3906e0f8a6a4c19108fa42c26a1c04b046507c60f880f89a7734ec0da81bd1ac934ee6c18d609a67172c13a86709a4309dc1544c7996ce31e2688c64b254933be23e8cee9a1f133c0874d0d81c6545a685c0811f81051e22e80e1028e3f925adc0db04c235a483e4b3d96b6158c59e4d09a75a31c2683c4370cb934169b4909f15d9340e2a984b9266e13c40eb813d03a92b1671a8ced1bdd25de2138ac492a30d144a8811d12ed3406231933499ff0e7ca0d406d806203640af806c99fb0bcc70147eb81060ac440747e98fd61fa24ccc651133251348df4cfb84ee1c52436c39310da0fb267cc6fd0e02187a67bc47d23e133d613a821899e7108c83d4cd58e1e15543a14cd189121b5257cd2631e322be265fc3ad206d32ee38586350e59326e3258cda985b035c64d4b53875a1ae250fc47d08552686616811d16a50a961269199058e0a924ccc9990bc925e64bc89a1143e045459c4139804e007409c4cb98e021bfc656c151021d266685d822b0bd925c6a26935092d74ffc3938efb12d50cee19d8999023a25c264dc43908ba3dda64bc9a11a7932566bd8d6b0ba635d2648c7010f592c0e5e28687178d) (ReplayFast.packedGroup 6 0x358409d84f30ece080c560920502de092c291875f0c520d9c06683cb0cee2684a778c171fb926866b0813b0a4613cc902816f04962b041b38c2b01990f2e7dc872f115e2184452883f114e20dc7df8c35151e076c88b8d03134228aa1b3c75f1f721d9c39788a7106e18a403d83670cee467c7df8c3508122a3c1c88e8e86cf1ba407483ca84072b04902816f25ce13cc3928d610c520d9c35383d90dd24f4c64e92c304050d9e560816f027613cc1258f1106ce50440664c4795224a0a1b3c09506ce3b0a560d20502de4b9c6b0813b09e61d9c12485230ebe1c943148ac11f4e12bc75b8c2b156e30d433b8c47078253ba623cfbf1522311a615c14b0e4a0cdc0c281d4895f1a9c1ec89e5095e1872101c6290c3a080c44f4a79903e06724f2c6a707b2121240fcf11019a3adc40f44f39ac21d7c7de8d610276148c3af84a9093a05bc12584ad019a052c0ab920527de06cc25dcfb91f7e12ec27988b18ab2279225dcf3913c909b67dc87290e5e229441f88a7108e20dc61a826d15223a4c25d88b114f253046154a91967a158c2ac93fc84db09b49e18e93147618ec5484c359f721cbc4528e471f7e4a0c8ab8f3927fa2cf254cc55917bd13ce39788a5107e229c41b89ff0977445c25a8e8f097613bc27881411cf2487a268c3d509a2186a0b7cd610ebe1c943b38f3d153205bc27983611ac204ec2918629023a3eec37444f386c21d7c3148ab71e9a30d208ec3611eaa2adc1818b3d13623e44088811d11e63a9c511416f82761c9431484f300f23f2c19a816f067913ce6b0862909e63a8c36e8cf89d4704ec392942489e7358409d85230ebe3ee4314872f114a20fc3928ccd15323cf437486a91f7e13cc4eb8f0b1d453f2e95e83d51de92a666b086290ece3cf43af8725199a26247e5854b15313f567258b6a986b187c37f8548953304ec3148d611f060cc403d83610a463ee47ea8621081219dc1c8872f1c96229c54c88371d1e2a3e547863b18693f5e0c2816d06713f567ea8fd71fbb0f942274fd787aa18a46b08725199a04ec7c1833100f60dac1b083050a463e9433b8fb90c52418426892c319861cbc72588a715322a3c5418aab106e4b527eac6291ac21c946668f8306d61ba47d2ceb71f4a2d327e5c725060a509409d4f3d9ac21d7c3148f83095a3cf41b0833121be3eee33b8fc09f233ee439788a7106e0c0c4d891171f7d3cf66b084ad0c523e0c09d872507d6188495e86a91e7a0cf2751cfa7045e330c64bcac914852b065a48ac90a164f745838c75161a1d2c560413b8e4a358439486291f2204ec751849d0d4e0f643748f130c3a17143af853709fa02fc9e993a908f6358424e85510e5218a419f945b06c20c0c7dd8e771dee10247e593ed192d3eee3208b6a9d473e443948ea30a6d210e1e0861b0966210a751c13b0aa2358431483db1d460c14a77875f0cee4a0c55b4ea387b63a8c09d8f910e4a18a47dd861d1faa1c94394833f066e4ac4263823a9fab141c11d4fbb82763a8c1258d611f7618a430886e909fa170c2a88f910e4a1ca419f833706c20c0c3af81d32a7e3b4ca298fa5192f04d400f8a11192d3eee751824b02761c946b08729095a03340a981d329ed3a8e09d8f911ac21ca47518fbb0ebe06627ddc75f0b16074447b4f9b8332074c7c4c36f01991dc6392875f0ee20cf2751c6290e4a1ca41ed92bd09fa462a6d6d1e3081104ee7c88729027614da198c36906610f7e1b5834c86630dac066413b9ac21c9431483db268a0cc424e83df0d4e3e0c35884850dd217147cd889f27a604ec3e7c431075e02747d8433187b61c947dd833107bb1c0c195851286633eec1248d611f223a8c1ee86110d3a19dc394833f04960f6c3af87250c523f5411d84c709ee34449f190e506c2492472587cf026a28446d88dab1ace36b41988d3c8f9f519c3e784088577071c02f808305763e227eac6770e520cfc6b084ad019a054c87283611f83392c55b43dd9f7609241258d6107b64d14392862907ba462401586ff1f36439c06684ad00ee1ba4204950715763adc9f381b116993eee6b083db268a1d7c31492bd1f753a8e1ed87250c523f0424e86a70d623a8a7e0c30507b64d143af87250e5218a419f8fbb049609247e086770d3a18447ea8361065a0dac72580cd095a344403b8409009a050c9f38fd703ee284400f933112a53f5e0ce8fa505593f5618290e509ee08ea7e0c24b07b61c9431491890dfe170c7cd90e7065a033425686e91d6e45427ddc729067e1c94314862128a20cd419c86770d52227c1b090411c9601dc256840900a6286c53b4fb98e123ee24f8c9f11f753a1e75b8e8690873f0431d884317a53f064218a66988f311c3868fbf94ce18ec5e94c479f7e18ec5e98bfb1762311c5f04fbf94ce298c5348c4714e13ef653b863b18013eee521863b16213ee63868a9998a618ec54c4faf8a9a160a7d4cd7702ba33927d3c2a71a860aa20c4cf11025206227d2c36b1d6e06727d1c50125793e8675b8b4c9f371bfc30985129f27140419c4f918ece35827c7c6ff0a1251427c2c99d09c93e0e35383d90c413d3e0e788d690ab156442a4d619e9e18dc3948d609f031c0c77a8f7d876642f27bdc12713393dce2b184b9066a0ce41b0813d0cc913ce39284b30dfe1c0ca28833d078204f42794f718e4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7560ea862900ee46dc97d93b30d8a1ca418b853689e750e458544f187d20fd490941d580ee4ecc29192fb236e0ed446785bb0e4a18a436283e507ee484c9528249049619dc7718d83045a05242c18e39279212cc278881f1e22075418d92e889e30e445b58eb92506229c87889b089a313443eb86f90dfe18a435b936f0d8a323427984f10a6d13ce3148d07111a12ea278c7d70b7e1be437f81510a02287498344d18fae128431486b726de148c2688499030e4c1ca4d88c689a3148c3eb85c10b7e12849b783ad029205c40158453a60e012ca4d845289770414098804f077912be3a28988895b02f4254d37d055112663808498877b18a42f685e7077a3c7224cc6f90765111e2f683a71dc90f662a98c7687670ce41d983368797129c24c80cc876728bca114367817e03240fc43178b761c943148e392412050c7c7918a827b12d42ac86652216443c088813d24590aee6b4854e84db0c14400926a80ef01dc15d807704d90aee5fc863514d908c6014801d046109b6316863b14dd08fe6848c6083cf131c2bd41db817602fc2c4413b817644c208ec725066a0cdc125814f23b50306260870480ef03042968d61023a1a9403b85510cee4a0c7de40779ac2030408e86a50d521a9c33b872503ce0d840ed813b047e0924308832700ee0dac7e040778c5203343828e43076601dc204423f8276358406087290a2e0474354876703ce0d843528677067e18a4a2892bf0b8e17140e7815506e600647868fd48277358439280c10e52145c08e86a70d52079c352833f07aa467c307823f2812410409d8338847f0c148e941db83ce0d843948d610182145c08e86a51f721aa43538677067e1c943148487095212b43f7904125360fac95f8611064e1c1420184df1c9634dc0ed89a31d25079e060929b1ac2030428b811d0ece481435286771f7e311c7de413b9f0227c208ec729067e358406085170e4a18a409d81e70dd204740e98767047e187437f875f03a63d541738582847f0f6491741e78e4a18a4254849d095a3e6c3af858b03a2516c15d413b9ac21ca419f80c10a2e1c94314875f0276032c064849d07b21ac44f294ef1e2626241b9833702aa4a6c00c8105095e0eac6b2413b8e52358406085170ebe0cfc3928629023a0d8409d824b03ce1d9c11f861d0b8609b41b58ab725360c0c5488fbe84db35843af86290dd23e941b9423f8e52358431486e91d8e030428b833f02760c9c196861b09820fcc26f88431a6e268a0f3c11d1ac203043928629095a0cc41f5861d13e21bfc464823e82771c943148ccd0c3e33e42e38339039e437c3748e871ea904763948d6101820cfc39286290ece0474a77861d066e48144f888c9294104763948629067e0474060824907aa184c39287290a2e0cfc09d83668313390c790413b9f021c1419b8e4311ae0724320411d8e4a1dca060c11d1ac204ec29180c103a6062435286a703cd06266b0811d018204ec3af81d30c52148c392831703cd030608e85511ac204ec29185ef0ebe062433b87671f721cbc7df928304da229c45288af151e076c41b883f10c2165425a91171d1e13c406085928313358409d85230ebe0474392862903120c5e1ec847b0ece18742c186ff0a990626392813b0312092408e8d610a461d7c0f381cd062e0d9e90289f0862f18a40d586410246227c9de802a831304740c481d30c5235847c1813b0a461d7c0f341898c5235847c1811d0aa204ec291875f031219dc0f381d129b64af41e0826da5063efc8628a8e83cf1d9c2c541899f0633e43b3877082e70fd4204416f893a12b4066411d823a05bc4f88d610d3a170c8588b4c82df3584136811d13e226244f28d6102761d7c136811d02de05cc18d8725088e2dac1b086291c9619dc7d086e8823b05bc0b9832d06360c9c124824b1ac204ec29187250c5204742e186b10d3a1874788861b1c9e1344491807903110476136817302de092c6b0875f023a03244f2898906e504761368d610276148c3af876702de05cc18d83610492092c3928f1103ce3eec31486e9023a15243208d6884db04ec6b0876702de05cc12585230ebe1c9431484a1093a12b419880cd036609b42e1869d057509b655b848706c2055c3148e4b04da19dc94982bb87d61872101d0f31175079e2238a7882e7358409d84f302de092412587250c5248140b986b115521a7413f86e91d6e079c4f841739ac21d7c902813b0a463ee43b3872f114a20fc0ab817313fe2adc7df84bb096a22c418181c309e105ce902816f25ce080c279813b0e4a3584314934302e61a9c1ec86e90c3a4f4c44f80790132102402982aa82e704ec10181e7240a05bc9738d6109e61d9c124824b0a461d7c39286c71e22033440f80cf00f608bc1b386770c22467c7df8fbd1c964a0c79c871f05760c5c11780cd019e3c440c981571c964a0c79c81c70ad21c7c15d81731ada124c6c1882d105e00b43c187c700de078465b42bb9b9e370c6cb82bb1ba10d9e31486e9157606b2101d2051ac204ec291875f1f7213cc3b3872f114e20dc0b7824904961c9431482030b862aa434e84512522187413f86e9053e11641c883af1dea3c8442184b309ae26c455b420389e605bc124813b0e4a35843148ac104061a9c1ec89e50dd253bc30e841927a61bfc3e78e770292043c0bf83368407) (ReplayFast.packedGroup 6 0x17aa5b1c6f116c527b625089ec9a07076456b4d018bc648e266dc2df15a5334e031890d1939325e1558eb50559253661a894d1a7932367398988990f4cf44ff4c8592860d744b74c83825e049c78e4c77a4723c249f64c61817a0bbc64282a6933f096c9ce495186ba4b92110d21d29f6088455f488f911e018a3abc67b278a4c4457387570da10d164a88345133d317633c84d8988f086c1c88a90987b2c2c1ae8a00986b44145f6472f8e5e2d324d0c40513410b1e1638f7087bb1bf41ee4c2f81c6356a3fdc70f0ff5249e0688926840b118410241e381c2078a379c0d90de51fde3258c868ee719443b943cf8c960f3a270c4e10fed24062e389009857009ca0a43a78b7e0e9a614c0811a312e7e1a48d808d17130c345473f89be1cfa2ffc5ff0ce12d3e02c8ed09697016489d469380661a4a5a0c48320112bfe15b8d0095f718e461e4acd81ae4a223fdc6390ff52b2606f953a801f06ec007420583760812560c0df15fd0b06160922883c706ec0f145f98c6a17e255dc6510d892a4664e923328e12a3e4ef896f03b22c3a544c01d013a01447d84a8599061882435cf4910d622b22bbc577148529e657d8b1294b33ac487b8fd90a7d28ee8428b1694732e04517c35516210bee33d8c5485470a8c17d4a0784e608624f8cb1306ba28224f2cf47140d1b0623b86c093b70eac22c49c98a5a04c401583a11ac908fe51d823e938f081c15349b1854206b24d5cfd11f4d269e1aa8b8293430fbc1fa862092cb12749cf88c692bb15342a58703287d233e14e8350916f009c00c8ee6916326242a5488d8c5a269a190c3210aaa2d2a421c4b7235120fe2bd89c906b6272a40fcf3715991cf6237873c9003013c015472387262eea1e7c723079d0e0e1c183be8f9f3b9c0d783510356043c04985a923f23b72254c4a9054d186e7a98b4e8af70d7c51c45699ad2153228fc1052a450e9e1d385e482e7466430d407782e601dc28f836d0f9d01de03b851f0ad11346086833680ef13442bd805300ee0e8c77a851f069a1f3e9918a430c7a2c5a397c19d0c1f2b242858abe8bd3013c0d844d18a3e13442b4458980563c7495345698bd2183a1ddc3bb0459147e3af817289bb3b8c8db44bb9d7e170478b449b8292048c68742d582361bd20eac30510b105ce25d852703aa1f3c2f481d50f9e01dc2dd863d097618a42f2839105aa2cd45b981730e5d0b5603b85bb03aa1f3c28f863d097605cc5e48c5d0c5217941c882d50236137216ac5892482271a0b9c62919b616ec2f2805307463bd49b7872507b605cc952921309360b542b486c08e5f49045a0451f8f9e18f40ea851f18ba01dc31485bb0bca336c02983a30c7a3c842598bc90e5e229c41b91008a3f147c25d46f58e5e229c41b87f30dea0c5226ec72f114e20dc2f2839109b91f3e0ea87cf0c1d050e935920902851f3e394881f067e1c942688077236e014c1d18ef50b76075440f87cf1b063b8c31484f100ee46dc40085a90975200603b83a307223bd403b85bb0e4a075479088012792043419b8d3706c225944ad895f0b123d4c2b188b710691f3e8db83a300a63bd49b785bb0e4a18a451787cf066a0ce42b48f4e903f14cc25d48018b761c9431483db1a22092490947f782124f9a3e7c725049224047a182d70669199601486648c1f183c539477b8bca12b46834773876217b23b8c0c701760bd2256c6f90e021bfc3d6810502aa031c0e784ac8ccb009c00e83168c37186c126460f8c6229ba2f4c63d0c6a30122c4c9ab0c7a25722bdd3b900ed05ce2dd87250c520f6c909824902e63b8c1d987f7268905ce0b985e889a301dc2dd86290bcd12ee85b81d58ece07521dec3bd0c5251742f286ff0df23e121d9c5bd24110c668cc8318862f18a47718f1d0bc9075603b8629062e12ec0ea83b1290e517437f86f91ef613920eac57b09761ca403b84d10c521b140ea85690a6d07562bd87290a6e1ca403b81d50af60c5c31486c50e4e0cfc1d98151133216222bdc4bb062e075403b86290c1e40dc1da857b00463ffa30ec6a123e115ee314857b1332166c8b58f5f04e24fc40b786e90d42207a307c52309760c5c0ea872900ee134431486c50b12266401394150246183c1a88f5f035d183e55b861d06aa183c52c8635173d183e30e89e30c1d187659e93752505183e1aa872f114a391c7a88ea725be2e0a2c4c19d0af7325c56493788ad31c9c31485bd206e48244b88705076a500c7ae8cd308fa19c225dc1d50e5201dc31485ed076212ec29b8077062e18a42b485e70dfe1b147e144bb8c5215a42f3815113b6126218bc1d500ee1ca418b857b0762521c37f86f90b1212ec27245898c521b14646457b862e1ca429b81d5062e1ca403b86290d8a1c9c19f83b302a226645a645698c5217b4a248ee2862f14b418b44ad8b82093405543178c5201dc39484d103aa2d3430784ad0d8a26642bd852313c61cbc4528e47072205242c4811128be343c19e861d06c20c5c2b48f3f16d51876867877a895b46148cc91930959183e31480770d8a07545a689990af6148c1c881490c52179c37f89990c1e043a30dc2c7054d183e088860e8c2709349fd91ca8c1f278c2c4c72f114e20dc26e89fe8af701dc5a68999029218a40ea86c50bca1bfc24c817f021d15a6617863515110c5e61486351509)) (q (ReplayFast.packedGroup 6 0xd544e649d586ba27524fdc35d06aa27ea00ed28f1f623d5c00e90ef14961c0486a4a4b8322352421544ab90ce12aa51ed43f0b15277633d8a4a8c7b0d6c1ae89dc89b72b7c51e863d15e912ae1c984da83e312ac03d81f0945b109c4c44a07860a2bac71c40559936015230dc7610e5d09b6182860e821f3c2415d405584da01541d88b8e80ab2e441368a070e5232446828721021e1ae42f58d5f0e02170402a833f19ea0cd202ac5eb0b821c0435c872100aa34fa087c729021e0ed430d83fb0bce28b478e461b876a0e8c6488b91140e09b403b810f0e62341430d8ef50e42357c5cd85c11a7f3c740a4833d19eb0dbca1682ab054e024c17c461b876a0e8c1c887210b7a3bd43828d5f19ea35a430d4c9184da281c3948d0506da32441da8055067e284a682c729021e1da45c8c10f04da281c394937f0e021bfc4cc8fc3145b1be451681510a6d281e0878a070d721cba503c10f1a7e1cba0a7c1510f59043e3b087671f4209b4394810f140e2e442f587010df217046af8d05067e28b47f180ab2852053c7ee4d058bd6170437c87010dfe015478e8123029250746824055813204a402a4b91940e043c39487671f420ed429983fb0bce3c742f386f9067e28b46af8b910156053c7e54d5f9f4a05ca503c60f021f1d9c7d0826d00ee1ca428e8d5f021e281c2f5833f095a16a40d54a078b521d9c1368fa100ee357c596836b021e147439481ab11de0cfc1fd8498821f07b40878a070bd63c7409481aa940f0c141da8ee31e3a3e94503410f860a048c0a48e4f021d364e06b8d929abf0c145a48731114a391c453887d27ba216453c4d3f87f642b2630c6771e0109b69768fd11a7e09b49aa8c6113e128ce68c930484db3ef41364a2d867e2e7230ec5bd0cea187438a4a138e420db46af930484db27fc7e8826d00ee3ee469f92ed0ec21cc445388ad106e21f43bc8c3d1d1e284c4fe89f124364d32509c731115e21844568779162a0d745198a2d14264b1c26c85510cee437269fc75f1fa134167ee833c84db01dc1368fb926aa4bb44f88731114e229443e8e471f82318698282631a0a4d32136c75f04da51245a68fb902e61ca419f872718c20c1419c81511331318669f8fe30bd631847ea4fe382e61c9c5ce80ab039e3f76a168fcb9eaa0a9a136c0771f723f2c976836d04d93f562f5804d1a213186630908e9fa33ee403b8fcb8e62229c452887d1c8e3f069aa8b6b25da07544f84ec981963b227dfc4c11e15320e37f8c8309c932467738b2d0b7e17aa5cec6ff19212e6e2f583fb0bcd2e4e09781ae8ffb0c1c3fe4b91a5ce179ca26942d01552e369c795230665126624c85e69643074494d461b914e186c41b835516412cd61238e36965b0ed41d18ee6953f2a7c2448a7e8f9f3bc4721802b09c61f3a590cb8d1669186e4538837165a2c8421f861a971f17ac641947a971b229c41b8b91087e2e3c7a98b8c97232e6c7a98b90966b2e747a98b928c37186c59a4fbd87621ae221fc8ad0ef2229c411843e96432c747a98b209f77120c86845ff84ee17fa7dcc6b9169a4bb47d8d28f009a13aa7d0d0ad07f61ae221fc43f09b2102c7d04fa5a332091c7944fa18cee43427cdc2c905f13e469f081b089773afc2df84ba9f1f327c7418aae9f1319442f64a15942a29d27c2cb2f08b1086638282191c853e0e1b88f889ef73f847e982a89ee302ec8c64a15942a304270ace15235d30ce5dc8c0d081a2fa21c4ce7507112e2632686e895c318fc95742cd8e9a0b32531ca8d186618e462042a380960a8a50bca6d14c6279c5324a1585be2b820c2c185142a12e450b4a0f88461a0c2a586ff0e9a48ea0c2c4b7096a2882061c185030e030a3c9c79329f10d665078359171114a626385288143006c05042d785ae3d3a339c6710ce61724215457f8afe15227abd28f009213aa3e9cd690fa53d3ea298548859b2444166802a9e9b16bc2fd4e938da2121c7494f47a5be1a1ca3f88ba9e8724440604f17931a3c5c5074f3d8942276a79bc391111d2a169738a848b1b120c2c6435786ae2b82621cd690a910d5e1ab8b8898771334214854c98734ea48c14c37987630e461b4c3f817a02fc3614c3b988630ec61f47d388520e3a1e8c38507a21f4a78bc1d917e93c4e31589c498cf3d5c6334d8f838a363a786c4210ce93c2ea10854898d7109c8374c2599d236cc0ae8d7a8b0f30942c38c6b0aa6317a776c6fd0e0632961f885128a13142419c40c38186329247dd2e111f600aa256c5bb09593b96ab6879b01a234b2711cee50be617d47114ee59bce17c46f84e3d9c5a386421e8d309c6f00143384dfd922219c2149cdbd1a3e0a4c6ee4b23853a2c8a64cc031005e000a634c0d903c9196671e8dfd0cb238da62dcc5b18d2158c64c4edd89da388a768ca81081a2a6a75ac2cb0d7d3a8e7118df10bea38d2437d42306711cb6437872c9d27219c43e87f5277e458a65dd133113e3c82096d49b089d049693390d9024a04b478e44db9976136a36ac48909b253e496386d5291a0adc0dd8eec9d0f499c1db94e104563592739ceb1022243aa623c5b122ba311c8d74dc38ece1cba6c0d34f161935b6583835516ed35865278b0c80f33adca6980cc80ab01e402a4d5b817a1efa68cc2631a09343e585835b15a5342632886b6940b4d4c5024d078452) (q (ReplayFast.packedGroup 6 0x11f430e8d4f0dd102968508ae905e21ba423e91dd085a179c34e8ffb15d20bc437491dd0bce179402990a108fa1d8c67787670ebe32d477d8ae5085a029419f8c26996b179c02990a11df63bd421685e700a62b9405286fb284902962a4813b25ba4bb40d6859b0149319e3078af5845608a401549538e360cfa4a5cc9900dd0bc64a585e705e2252e2de929285e31b74850894b019602fc23d8549099e25c4178494b885a16f481b867100a63b9c8b549459a6e080e27f894b128e254c101894495d32ba41fb903695d34bac5748dd895b3036403a4a0d941a43b432885bf0b7a4bac2044a0da23e16f48764a0982ba53724cfc05f010a119440748c98566093c92d45df8bbe4b0a44ec22129f62c4410f8ad883b328240ec8bee850f28340ec8bf2818301dc392852d0ebe0a1c06087290e62229c433889d0722139487784bf0ece160ca50833f0c9a38c46bd8d5513462cf40ac815b062636cc67491671ba922762ed86a98fea1a9658a822314e10a2e0e788ee850f138c093812f09be0a1c4eb88c9005619349de4287818204bc09384df1f961ca4095833f0d4a1a9c35485cf113a00a46828287051602eca048079133e145c477499f8666181c1108dd4851704ac09786c71dee1b743268ce91c3237e46ea8e07006a0ac4145899e913b137c09788c91e410a0e0ce828288a3232427240c18b862aa4392889d04fa0c1438280c11c8611442508fb8913b532444e8af50852114257ac89d0e4a170c7c080c108a1227632694c90842170c34e87d512022e4c0c4484199c6339c29d8cb488a319343928450847f319c11f8c528f5708bc3b3859f041219449e890368b3f067484844efa1aa1c040c8409588461a0c6f0895d0dfe167c04a44b5896a1c3c2ac8c550406428c45d88bd118220dc4208861222e13bc2ca803d113a0f0c3d544f58ab212d427a450f8b7a09dc9858af51de24352283c5070a1e39d282ec0eb0ebe12c2731c5c30ce20a741174b35887a398c32d4a21914e22944238e471441035606a87ea8633466459a8318a09f04d469e4ca388ba10dc78f446b8f52202c276846b194649ca6cec03500de537406c8d9c98cf08fc6335049a09225a2826d3a9187e4c9c3615047818e411a824c2df1315411e05d82f899b7336c5ec4f9b992e0a9c0748f9a9f3b032c7ce5043a3ce4baa820c7b1018e399281ac0cd1f8a072c18e503180b2017c670502ba69635327a2c35302623bd47a24f55a5463d5266fccc70ba6337a6d8c3b70bd90b066738db11bda38cc70f80d905813f8e37d8fe2a04f379c2358dec95630d144bc867f0d452a6e5588ab50b6e2a6a5cec6f91739408613987fc92d70ed41d1896b1dc540763908768a0370aac48682ac99070ec464185e4a0333abc1565017a332508c1a550098dfe16fc0a743958aaa0e52223d44d005608ac223414f8e4e3bd40a7802a92d7054455e896b0499341e2e08d069fcf1bfc9848e42957b1c9c7f347af8e1e1eba268c4d10e092a6e54b8abd15022a6c50c8ab489970c2426544538ca212849b783ad1a121f5c1d38c4b0dfe1be478e8a1d08a518f60ce863c9c6f16f471b500787961152802c39111553ffe260939b275d3ff62c9910d26cd3fee10383189fe71c6c012831913d53fbe2a8934316793f562f285e700a63442797c04502e23cba7b0c3cb08b1367e3928fd4999b2a9432a8dc899272af43178c9298c30d446308f608fab1c945548e55199909ae3ea826b1b3d0b1664e806307220b149b092389fdb2f648858c129fd750a444b9185066e25560638154844b08944aa496789ee0cba4aac9550446259a7f4c8ef29413f9e18494629d4b235c75281548d170d4c34543afa3ce10c204dc3af013647321e8c13121dd0e3e1e88421071d3f9638d8fe38dfe1c0c7a04b2196423efa7eec4c105cd080e1018c54988b308c1c98c4492af0c141b690aa916f0cc445b4225844a255a7decfbd03393f569c6810528513f460d28b0c8cc31c243304fcb860a32ea110c5cf04412d965b28b14995b09d478644cb899632b25c9c09917253f06a1692e706693a4e33d8e929f7b42fc77383a50842113a526c09b2635136e526835b09b53ee604d9316812b11543378675012a3c8a7d2c42100553e86068877c9ec745240d74f57813e334c0d64a0f941e1da24d3c9a7162524ae50786830dfe24aa786d3431245363e2518ec29af3189c1f8861e87a30f541e84d639af2363c6b14d79837a07046bc4f019a0a2672730c3fb080248e2495c423247637844ae892a9a7f04149eb4d0580524c92411c8af10c222b43bc88a71046429c36a4cf58a92190400b4c9188463d82647c5511cc131862059376973702741d791cc972319dc4624a21a98e31848e24a05884606444f2c6ff0d05230e758853f032a43da1cac5591441007602a89e513fa4bb41828b4d00ee2e4461e870d118627fc00e9355173628148ae872b072a323c99f8b6a991f229472388a710fa15644408f3f271247f41b0912321312e6e03b88c30a4e27fa50cc5631431230e38688c2972301dc4f3851713fd2e3e2e18f20940714e472d463d8c7a280a3fec5c70ff92bd62e48f0c8ef70edc3bd413d8e2204f208ec30902391cfe093873e8e7b0b0c39e4aeb81c23d8a278c3ff09e10cee0c9833a85cf4cfc1734adf8fea41dc64749cd86ba) (ReplayFast.packedGroup 6 0x37ba0e2c04d1bd2039c6cd80e91bbe039466780eb1bd602f40e28669054242a494e85e3280519a666792172a3a36f20e2c37b010a06ec02f80eb1bd6118406780bf017602f43bf87850f12202c56487c710663e5c1e38de3092617bc27384ed0d8e30fc35f8d6f03ca1d54334815711ad02c60738d9b037603a46ef805f01d637ac23080cf01621dfc3c48783101620cc3f581c5091e30bc6ee8375086a33bc6f840b181ce366c0dd80e91bbe017c0758deb08c2033c058848f0926545461784350d8e37bc6f886031bba1fac3f88f250389180e67792b30c06479a3f8c37704cb0fec6f241c581d637ac0748ddf185e37c423080cf091e10d48ee84930d8e039c6cd81bb01ca333c05f888b0bde4acc61f8ddd0e7631243f8856d0a7250ac39087048163017c0758deb08c2033c41688291e4a342c0748ddf01ca333c0758deb017e0ad415b82b11bc637c46ee866b016210b4014837523ce01ac44587550bde1892058c0e91bbe0ac46ee82b71be2039466780eb04ca37aa036c0eb1bd637b423081c500da37a41c280b11a3e03940748ccf1bbe0adc1588db71be237744168cef0f06099604b844b11c2379490b8264816337b40e2806d1bd203ac6f5846101621e3c3ca8783106636dc6ef80f301de366c6678b3111ca057c6a240b19bda07140368de9070a02c466780ef01da377c6cd82b7056237c46ee8cef0cd610d460b926324da36f46a294cb04122002058c06d1bd202c40758deb08c2033c8408ddf01e6366c83f8d4502be067c809d013166142061c282b7056236dc6f88ddd105a33bc3c1843514be0b6c442507f81d637ac23080cf11ca1e24419907e91cb01a405d88e5166101b60758deb08c202ec840882d10561e0c40388190f1a01b46ef80e901e603bc68f8d9b199e10e49368b311a8a23960ab879d0a0223ba036c0eb1bd60ad415b82b11bc601b468f88e51bca0f9c17483e987d2333a472cd47252d0ba65d18a5e80db377416c80eb1bd603940738ccf1b3642246f78cc11862239403681570f3a36f46a282a105d142260758deb0c520f9c6f28035086e09941bc8b990732096c70a508181d637ac067848f087210dc68f8de501d242346ef41c581d637ac6f68461038a347c07280e9199e377c84095151b6e37bc6f483e719463792840cccf00b203ac6f58461019e420a6dbc0eb1bd6033c24784351cb603ac6f580cf092630bca8a86c71be237bc30291dd293614a461f41c581d637ac6f68461019e01fc6db8d6f00b6071443d90809b6f03ac6f58ded08c2033c05f80bd1b6e366c0769507199e377c02c8d0b21114236a8a83e71bdd422601780eb1bd6033c3bf882900e2123c5d1843d210f0f9c6f25085999e01640758deb08c2033c21c848f210720a4685cd0b1b0d36de03f80eb1bd637b423090831b6e003a841c0eb1bd6033c840c82920ff123c83cc43d07ca37926dbc05902e30fcc66740f782e235ba078c66b173e540c55391f481d7033c07580f11a3e333c01780f71b6e01ba83bc1971b0d3e2e4708ddc9b6f36dc6f880f51b363e2c839c1bb037206dc6f68de31ade13f462b4f8b8f0a1f1c07b80f51b3603ac68f80cf1f1541164ba8d869f1741146c3421782ce23ba07bc0f1199e01640758d1f005e01fc07a8d9b01ee377c05d81570f3a057c6a288ef020a139c28084fd1bce409c6f681bb1f161dfc3c1880b1592035480f83c71bc637746f2837512ce085c028802a9f17033c0388401174536de0788ccf01d6347c01780f51b36033c6db8ded1f1601bc28fc1570f3a057c27e851f1a893e2e1f58de708da03dc6ef82b701e2333c02c80eb1a3e01fc07a8d9b019e1dfc43d81b51b0d36de1fb8de501ee377c0788ccf00b203ac68f80f51b3611bc0dd91470f0641f46adc4011bdd17de6678d9b1662055c3ce815f1a8a23bc27385010bee379a680c8ef1a89334e9368d4484d716c404f91c7090e09aa4f2c9e5247532b635d8e3498cb133c3414ae992560672162c5d70baa086c1624a479b8217aa311c61f0c461204971495b855a0a9c04c8cac88b7116c5748cc2822b2744523811512b50a1e143898a96ab07644c347199dea3e2a2bfcf350afe0eb473090368aff15fc4f6907719a6027c6328af48aff16a44f6809f275236dc38c907708662d548ef8d01289a111c6b493430afe06bc3a887b103f6041c6ad91c096ab2d549a19072a0ef39841d3471993da1da46db8653074e27b483993a90e3210ca680cd0119a541ce57a8cd28e334ea404f84cf268606bc96e8b55039a041c38c92390f621c142f080629b6f0eb4a3847dda86a12a230ec6510fba187481b4a4da5861b743738a4d1b6d09f6139827d051941be19f8fe2a0db09bc154506b965e3ee463b4db1965e4fb21dec65119050ede1db8629077a312c6d84edd8e2219ec9d84d7d9c663b746be5067a6de535242fc55910bd41961bc843b0cfa497c0454e918e163a448ea505f803652ea816c083205939be73781ac8d131a242094fb18d92124270dc5390b0517de80f83cd1c3617dc6f24f9d8f564dfa729c35f0115051607e81449bc304bc7214dd9a90e14da6a7c40b0cee434458a4ce383a63b2a65ac4b90ac641622ffc5bd004609dc35c85ff03023ec2574cf9d1d692b9603b8e5285e301dc9e240a595d242840528431085640dc85680cb017e)))) (q (q (ReplayFast.packedGroup 6 0x366c0078de5087a00ec2038def0d9e1e5c415878d0345003e1fe800581e2347c0758deb0162379c22f800f017e02f466782051b363b4c6ef800501aa023c132821b017e02f46cd8ed31bbe03ac6f5845f01aa18a401780cf06ee0a6c598815708221e3c3ca8f25100e20cc59f865b07324b6c24887131e9a445496b44118b3a00bc0678f9901150a6e3c0878d05362212047cddf1b7a19a47ac9262800b02fc00780bd0162379c07882051b363b4c6ef8ccf1a3e03ac6f5843d1bca023c21a800f01e2347c0758deb087237a421e8de51b0e523c6df80bf017a02c46f382051b363b4c6ef845f00be15444168005091210448c1875f07f633043ae8a9510ea2ae2208c4fb09fa1c146b78667037a451c6f84005886a03c468f80eb1bd6003c21c8de91b7e02c46f3845f019e02f4a8a8493185e37bc3638df123ba0b9455387050ea60012102cd1f199e075c10282950f8a104220ac97d1b0d10460678d87032e06d40ef41a3819e41dc04540f18162003c07280e901ce333c6ef829501e237940d18c310ea9068e0758deb001e02c46f380e5199e039c6cd83ff052a03c46f280e91bbe117c06780bf0efe1e1c3c488630fda20cc0d184930b1e0fec6f78cc1116a378c0cc873b0eb237c4711869887ff139c27e86f31add068e00780b101ca039c14a80f11bca03a46ef80eb0fe237aa078c0e71b3603a46ef80e5199e03ac6f58de708be017c06780bf017a00d40d18f7900de17bc3bf87890f06205c41980f10d8e1b346f890110d7e378c32b81b92a722e646ee866b1bd103c60758deb01ce366c0748ddf08be017c0678da11bd2361c04081b5159200543f58de31be203c46ee42959b36147c66741a381ca0e4407584088163003c0758deb07ca13e46f283f11bde02c468f80e501d2333c6608ddf20fa1b3c3c38415100a37a4a4d85ef00ee190a058c0bf001e0fc46f783e51bca13e40758deb019e10f40588ddf01e603bc667829505b637c40d1949b070e37a43a98da10d8e397216dc4631f61068e6f280eb1bd610f4043800f019e418430a81a31bd21174247858f02761d6419a42959b3620b441587830f1a239466941a388b236fa058c00f07ca37940758deb087a021c05f83f11bde13e416c86cf07e6333c07c8cc101aa1674735841508c637a46f8949b0a8a4182007c0eb1bd602fc05d80bd1bda118400785911b3603b475780f3199e347c6ef806d1bce02c41f880d581d637ac0678def05d21b3c8a140b1801e01b46f380bb017a02fc0758deb1bda16446cd8eaf20f2347a036c0bb017a02fc0758deb1bda16446cd8eaf1a3e03b4667802f01e6377c0368de9016210d4244843d01aa37946f8837f23e20adc21681a3273a0fec5d141a39bd610f46f28ddf05320a3c6de8ddd00a6082478640b180da37a405d80bd017e03ac6f585911b363abc68f807f01da333c02c80f31bbe1184058828905320a3c6de8ddd11c242a46f88657056e1b3457f92db0abe1a5c41840b1817602f405f80eb1bd616446cd8eaf1a3e03b4667802f00b203cc6ef8461019e22143c787951e4a1e0c41982e914be124416e8f770ab62cfc132406d81d637ac2c88d9b01e6377c05d80bd017e3abc68f80ed199e11841bd843900da289c3c7878b1e4a205c48c8553082101b60758deb0872033c05e828905320a3c6de8ddd2152195c209881b102e1e0c4148a5f05be1242007c0eb1bd637b4230806d1bce02c468f800f1b3603b40798ccf1bbe00bc0a38de9087242146c982db23fd051e0768ccf005e03cc6ef814701d637ac23080cf01aa123c8ff882b242e1e344428289051e3e2a06ac0f31bbe03b466780eb1bd6118421e82e51bca377402f808f01aa07046c3408f8f060fec174400f80fe017c0758deb08c2033c0dd808f15d6003c4078829040a123c667843d01de37946ef86cf07fe37ba047c14701d637ac23081a3199e03bc6ef82b11bba0a5441588190f1a023c6f4837b087219f46c3408f81d637ac06780bd0cd60b949318dbd21520a2483b808e85cb10d421e8cef06fe379214ac0eb1bd6033c24784932a2a10d421c86c71bde180c6f441a3828e03ac6f58461019e00bc102878f105a123c21a8439087a37a46f2837f19de377414a81a30111081603481d701d637ac05d8f250f062cc40ab879d02be351408288ef09ce2cfc0e2c0211bc9051e02f80eb1bd611840678df1038a377c07980ef1b36333c1028de906f610e42478147105a20ac17288190d1108166f881c51bbe03bc66780f31b36017c0758deb017617dc2b688b9105a20a43c182e5109e2cc4347820502ae1e740af84e71a0115b60e28ddf01e6366c0dd80ef199e03ac6f58461019e02fc3408685166a3794172882d10a2123c2b684350a7247c2172c0bb1e4a1e0c6ca82e51662139c6b7815702be34022fbcd9b037637c403f80eb1bd6118406780bb15d6003c40786c90efe3c946f783fb0bed071602f80eb1bd6118406782b7210630ba058c06d1bce017c6f680eb1bd603a40738ddf1b3602c46f48085038a37c415b86cd15d507166f4837b01ce366c0748ddf01ca333c02f80eb1bd637b433b8801038a3792400c461006a328c21b91ff105a20ac0a38ec504b6201c40c82b1073238545cc41c59bd202140738d9b01d2377c02f80eb1bd607146ee82b115d61fc6367875587f6) (q (ReplayFast.packedGroup 6 0x2c46ee808d0542485c56c80ad0f0902c60dd859108c23124056c7c703c902360328d1f01ca333c02c80e91bbe00346f6806d1b3606ec0758deb0b22118400280cf017a085413f83491b0e378c0408eea801f019468f80e91bbe0394667800d1bda01b46cd81bb01d637ac2c88461019e02343e287c90f8e1e0c4198c492a2a37746f7800f1b3a530c0378de51b7a00b42f182a12539003e00280651a3e039466780e91bbe03ac6f5800d1bda11840368d9b037602343e38c491bba0854007810b017a055c0af8d45060a012413f8093026102360068ded00da366c07581e31bd501960068ded00da366c0758deb0b221184067808d091e20bc3e381e300da0192046c0eb1bd610f46f280ef01d637ac05f8435087247c46f4406d801a37b400280bf017602f475780f31a3e377c0a38d4500da1ee40468289051e37746c381c1042a09fc0cd80ff1ff10236036878f017602f405f8eaf1a3e03b4667802f01de03ac6f580cf20d2289c0468de51bd210d48f8406d828e351405d80bd017e3abc68f80ed199e00346f680051e4a1e0c598815b1ade042c28680b109ce379c03689190159051e05d80bd017e3abc68f80ed199e00bc079800d1bda001437e870301d637ac0838d870382051c102820b133a0dd414d8cc1046608b42e785e30512379421e9069294a0e6214dc005040a082c05d80bd017e3abc68f807f01da333c01780f31bbe03ac6f5800d1bda118452f8ee50f020ad415b82b10f1a378c6f88ddd173e0d2413f866b0512289c6f44205817602f405f8eaf1a3e01fc0768ccf005e03cc6ef80eb1bd600346f68461019e485c6de8a5f1dca0a643c082b705621e346f88ddd144e02341728de8828f03cc6ef80bb017a02fc7578d1f01da333c0758deb009e014490b8dbd1bca297c14c8f5920d103be00680050e061522058c10b0a021432056c1471bd101ee21e9395201d003e0758deb001a37b40738d9b0b22039466780cf1ade1e7437687c50f821e0c2358d9d0162421c6f3400d800a003c6cd829b040a37940068ccf015a00d4a44807b1a3e003c6cd8d87032a35140248005020e0ffc3248f0e80f7003c032d0771b3500360078d9b01ca347c83b82051bca03ac6f580e51a3e10f40778ddf000a00340078d9b0536403c3c587950f6a20cc96d8df100f60ca434d8d6f00ca361a03dc005001a1bf403d8b8c87ff08146f2800f1b3603ac6f581931b0e0ffc07780e51bbe347c01d843d201e3b0c3ca883325b637c47378de3056a2414793845f08230fcc6f343ff832608146f28005001e366c14d8ccf015a0ea601a9488840b0814078429b837206dc6f183291add099636c8d86840b08140408d86840b0014034800f1b360f946f3820501d2377c02c82651ade06dc0758deb08be033c056804d07521e0c3f58ddd001a1c0c14d8de3002a37c45a08b9e875301a400280eb1bd619a4058820b226d0a6e034800f1b360f946f3820501d2377c0758deb08be02b402c8ac90efe0fec058426580d202b402c800f1b3600140758deb019e0ca40858de3060e09946a2803107ca01bc6f3877f08be0814074800b1bbe37a40428ac884cb0014006810b02ce548a056c00f001a001438086fd0176055c46b879c801f003400287010dfa02fc05d80ed199e003c6f280ad02ae235c6b7815b230616746a284e302731d7429b40ad801e379405f80bd1da6377c05d8eaf1a3e03b466780050dfa1c0c0758deb16621dfc3ed80ad086a10e46f4837f0e8a361c32b813925b2066c6a2810700a200ac4ce82151b7a44b46ee4139800a02f41448299051e36f46ee820b00a63bc413f40ad96621e043c6802f000a1bf438180cf017a4144931808b05120a3c6de81931bba361c10580531fee09fc0cd8ef1075204e46a2400f817e02f47698ddf01763abc68f80ed199e001437e870301d637ac067843d1b0e003c81f905103360a2414c8d451b7a041c027899d1fee0dd42e7922a801f361c05d80bd017e3abc68f80eb1bd610f403f80ed199e01647698ddf001a001438086fd0e06055c46b8d6f02b606f42ce8d4515fe3dc40838df1015a378c15a800f05120a641478dbd1bba26747408c3b0b3d003e0758deb087a01fc02c8aff1be2001437e80bb0e02055c46b8d6f005e22145668c2d0f1e379c6f4878329361814174400d81d637ac273800d1bca09940078ccf29ba1dfc4058b3f05350996132800f801e0a6e27c8de6801f00346f280e51a3e00ec0758deb087a139c59f880d0f1a003a132c4fd09ce00346f280eb1bd6333c27c8de7167e20343c68157017e02ec05e879d1d5e347c21e8410801b03ac6f5800d08be03561f28de68163333c5988ad91a3e03a4660400d89ce03ac6f580b109f213f46f38d6f01aa003466781c3a41e068e3049044801b03546f38005019e02ec07780ed1bbe366c0db800d056e0ac46f88ddd0eb20d2486140d587fa055c0028ccf02b6351408380208163378c05f80bd0162366c7698ddf056a035468f80ed199e00bc02c807f09ce001406784f909fa379c6b781c3001a1e843cd815b102a485c6a289190416041c6bf8de8816302c4078c3fd199d02c607580b11bd503560758deb01ca039c6678d9b016313e41ff8de6811f11746f4400f81ca347c07681a31b3500160758deb019e02c46f380f11a3e001407780ed1bbe) (ReplayFast.packedGroup 6 0xba452f843b0512377c50d8de920aa1eac5068de3057e08c434a865725d503be0468deb07ee37941f58de706ee10046f78193001a366c2d380e51a3e0194667815701de0ba48208dde81df039468f8065199e00bc068808d1bd600143bf878110161e34895808b1be210d423b84b081d705d46cd40e5801a366c07281a71a8a0194667815b1ade02342b58dea80cb023403240e5811a37ac0068d9b02ae001407285a703e903967818ccf011a37ac0068d9b02ae07246b7815b20b63512046c157000a03940068d9b01d607cc04681571fc200346cd81c91ade03940ab8ccf02b63514076c527026903ae0068d9b02ae07dc072c08d001a366c0ab8005034e35140728ccf02b635bc0e481fb001a16a46cd40e59e060232067cde712320f346f485cd1c4502ee15f8efc811b02346f283e5011a37941fd8d1f001a366c0728d87039a37b407680cf1ade02346f28ccf02b6351427181010396378c05d800f00b6035c03f81571bde03ac09a81931de61b744868ddc81db02346f28157000a17f2075cdf11c461b2439e40e5817600346cd81570b521ec2067c0bb019e06bc0068d9b0392055c35e40cf811a37940ab80bc817702ec0c98d1f000a055c0468de50bfa333c0178ddf019e36f490b8fcf1eb25462067c0bb0326347c0028157011a37942fe8ccf005e377c06b805307f60ba43c0878d124e02246ee82891eb902f60828020817702346f28755000a055c0468de50bfa333c6ef8d1f001a366c31482e90f1220cc72c8ded08c254542c781f68163035c692808a811b347c04680b1001a366c0078ccf087a035c0ab80bb051241a43ca88331e3e12442c786c7208102ee0ab800d1b3654446f1800f199e016421e80d700fe001405d8193201e1e2c3ca883309221b1c17a82af10f606fc6c340bb82ae00349c38d9a816302346678d1f1bbe02ec403808d199e377c68f80b1017710f43c7881b105a221493192db05120a3c6de8df11bba082447082d1050237a432b92948163377c6678059087a00ec03f8f250f06297c174907d242e096c05880bb1a8a00346cd837708be0f2459f83990e26139c2d78161222635bc4388d87037a2bfc7a640b1801a366c0ad8d6f016202ee1f88de681630ddc59f839909ce173c961850c811b347c21e803b011a00640228dbd080e37bc2e980b11bbe2abc93187cd0f1e004c46540b1882210f401d800d1b360f041bb881d0732388c4018f19101637b459f84ed09ce02b62868d6e811b055c038400f88c611846f88f191bd900360ab8005001a333c0078d6f02b23ed46a24071800a3bda036c43d0ef901962018dea801f00346678157000a003c032406b800a019681c83fd1bca361c6a281951ed237b420183f31bd6409c070859100f600e67f08d1e801f0034667800500f900360eb815700d2057c3ce8d45020a0a546f6800d001e14040aa8d9f0192361c1be949b1bca37a41f5853b126e37aa007c00d00d2075c14a8ded02be35143ce810501b2055c6f38d870072003c09a84d309c64a6c6f2803506ee04c41a980491a3e065c832877d087a37a421a8e571bd5003e0e7834d032603240638d871bda06ec08280d90042379401a806b0fc2309c19a85490e0e1c6c0078c7b27aa14dc68f91c920ca10ac6f4400f9b0e409c6f681d7035a134c0c981cf1bc6031c6f381bb01b20164034806d09d201940078377006a073c6f180c9010206ec06c805900d2082404683c9015a1e040389217053e3ba2056c2091b7a07fc01483771bc602043e5876f09160e6c08184350ba2174c2158fad1efe37a2046c80d1e4a1f2c407848b056a10d48bc8dde80db134c6f38377006a378c0dd80d900b201a480f808d0a4e203440a800f167a1f2c3c48209073601c41118dbc80d737946f18d87204e379c082805909ce13dc281806d1a3e0124046891f231e1efa01cc06903ae0a540af8d450f3a04140ab81550072347c28b93d48073361c8138de71bda06ec06c8197005e04140aa84e70102016400280211bca407c832880d1e4a37a43c6880f201e0abc78a8dea801b01a40eb82951bda06ec0af8d450f3a041406c805902ae1c0c37e8701001a347c03f802f06520c141838de30042379401c8de7204e02b46c3802f1bda06ec06c819720ca01ac6f440ad818e0abc46b880f09ce3c9480f406b9bc600bc6f68059015a01ac032cddd057e0192035c07f04fe01ac1448df101120b0c7834039820a14046c3819720ca37a41c2949b133a35e46de806b00723772056c1c500db378c017807f00b2001480f880d1e4a1e344078089056a0b0c1448ddf1be21b7417a400d80d2075c14a8ded0376057c6a2879d01b201640ab806d001902366f38ddd1de654e4008928680db361c04081cf1bc6031c0248ded0376041418283071dea054c09883750326310c0078ddd057e0d1c0328b970a7637a41c28de7204e466a032c347010215841a38081031e1fe43dd9002801f378c13f8289053e0a846ef9217158229a42a98a66801b012438086fd052a1e74082815711ae0ca418283070e32139c2808de3026204dc1ba8de7204e361c39f8081078e3c94a9c880f1bba0b0c0358df0800b001437e806d1b36019468f80e5199e003c0c9800d02ae057c6a280491e8900360328d1f01ca333c0748ddf001a37b40368d9b037603ac6f58591019e))) (q (ReplayFast.packedGroup 6 0x1940c9808d086a112468f803b01de040e59880d12079023603281930002016c238800d000a12c40468d1f020610143728ccf1bbe042c96c41039bde000402d8471000a12c40468d1f00ca064c03a8de5001a0fac6f383770806333c59892d90efe0a24405912b1be21b7c0818dde811b1b1c032800100b601d46f290f9034e0a246cd86e10dce361c0da8def0db6377c0408df101be0adc5ad85110119019602d8001000a0194224860a80cb000403280ef8806333a032cd1f0002016c238800500ca03bc37084b081df003459887810f1a034403a8de5007610d4729905080cb347c000805b08e201d46f28109027203bc006806900ea000402d847100ca001409984a1141a4b0a09ccd87001a2cc43bf87a9020a35bc4ba84e7004e37bc40580690002016c23880751bca330464f81390942283436f842d1be2398c90f949b1bcd04e6006800100b611c40328005026712c421a905105121ef2084c06900ca04249558c9e8213000402d847100ea379403292ab01df37bc68f800d16621e043c680051b7a174c07784350942414493182890526377c3b88ed681df12c400e86c70c89016e03a8de5000201940028de900b6041403e8ccf0802059c6f781090266012402780ef1a3d042603a8de5000a016c03e8ccf006a37a400681930212347c59880d1087640f2084c05b020a059c7b48ded1bd200041f58de708ca10046f7800500fa333c03a8de5001a069c6cd8d870a96036429d8f7912be388c3198cc10dbe26ca02dc001080235bc02d8de881df36f464f85d31b09016e000800d07d6379c02d89190117068c408405b80020fac6f38403199e016c03a8de500ca139c2768ded08ea022c0c980c51b3605e409c92dc818b00d4a58408b800211d41f58de708ca01d46f28403199e00d46f78379010a0014045877f1016205ca5585ef1c46315c6f180c51b362b246ef90710dbe195c10884b0818b05e472c408b999e00340398b311982327c7958d1e80eb0fdc0004051801a2cc43c287c7082900260dd800d105e1f1c63440019bd600040bc817d02ce366c6678d6f0012379c1f28050801300040bc8d9b02ce35bc0db817d199e01646f580e1001a117c37984ed1bda022c1fd8d870102001c40780751bbe002468f802f032e522203ac005002a0ad46f88e851bc50026000817d199e01640bc8d9b02ce35bc0db8deb01c2022c1fd8d870102117c003880f055e0034062800915b1001e6f783c1199e00347928783166201bc03a8d1f000e330464f888b20ae388a045c00102ce35bc0bc8d9b1bd605f46678051801a3794a6e877f0f523e546c340019bd60014045818f0002019409a4001800237940348d9b0326361c0da80ee8003366c0288001017a35ba000c3e51bce117c1fe9031199e0fec0708065001a06dc37984e709da14dc6f6875d02121e14598806f00ea347c0008cc1193e02dc1578f4a8213160c29c81b703261eeca5a8d8680a30f946f3845f07fa40c466783fb00a2366c0708065000a04cc07d8109020a361c69d8d6f01021bcc27384ed0a6e37b43ae85830a7207143dd818d032e347c847844b0a990716667800d0f0a02dc1578b3100ea347c66080c59e96327a045cdeb00ca003400281c51bca01441fe83e5199e379c0458e59026607f46f680fb1ade13b40629272811737ac66780dd1bce00340c981a71a3e361c0178b310efe1e043da878d0116453421a8de9004202f407d8d6f037a11ac0c694b31bd907160e28175199d07160328135001a064c0d3903f1a3d03be00683a9199d03964c889970c5a264a032c0651bd6134c00284e309be3794296851701ca10d4077818f9f6a333a0a3c62d1e2503be00680dd006a53743c087890f9620cc2458397073a379c1ba837907e237a46f7949b05b6174c6f88dbd20c618544ce40e581ca0034296851712fd03962718de500ca37ac269800d09ce03bc6f38377028e063c667803501ca53720c7c52d000a3ed20a3c4e31bca14b4002843d1a3e185c024860b1b36064c6c381471dee333a0a3c1b5001a0ea2077c52b0a5a138c6f284df07e237bc077843d086e347c6f48049070a447c5c7949a81df003403b899681cb354c3c0408d9bce0fbc667406589c63794046806509be14b428b84010a5637bc0728147206e03ba0a3cde9001a01dc4cb89c30876103468f89b5216615f482e40ef9bde1d7c38e8aa481cb1534072408d89c60194006800508e212c4201852d0a2e10041f5852b141a37bc6f380ef1cae4bac93c808d0ebe2c846b784ed1bda066419940ef8806333c00684d309c63794032800508e210046f783eb1bce0ddc3498dbd009e12c4506900a81cb00342c189a31bd902263af943a80cb10d403280891b3502364d4888d13590226269840309c6333c6f280d9006a00341f5806f1bce1e043e5848a80cb10d4269800d0756145c6f281611ade100c20083eb199e37bc6f380350916200c404880b08d61e2490f8ded186237c478c8dde801b00346cd8157011a37ac2d381f701ca347c0328ccf005e02346f5800d1b36001420083eb07ee03bc363849d01121b7c0238ddf1982378c15a939d02170a24081c28f053237743d58dbc811302346f584a10d8e37946f38def0326039468f8065199e00bc068800d1b3637c4711846d243e203440988150f1a214c3c4808b0112) (q (ReplayFast.packedGroup 6 0xad46f88ddf0cd60a7c050828080d701042248deb001e01ac6cd404d808211246f5800f1b3603840288d45001a11ec02640719cf241d2020c00f1b3601446a280411bce396c29c83f31b0e1b64667404180e2333c020807d801e01440d54071802a37ac22f800b1bca0ddc02f80710aa2003c6cd80e100a2351401e840b001a53747bc877f10161ed459f87131b0e020407f81b5032a1e940c68fd90ed638fc25c82ff0b723aa2038c00f1b3600546f5806b81c201446a2800d009b37b40dd85911f92002c6f2800d0f8a1e0ca6e8ccf08221f04006800b1bca1f143c194dd199e3c946f6800f1b36014459f807b08d600e60358d6e802b003c6cd83eb0029003e0288d450016379401e800d000a01f468f800f08e211242d383eb0962379c201840100be333c6f78039055e1b6c6f890df1c46487c23689251ef2029c667800d1e4a2054407878901b601cc6ef82a3143500e6007847107d6379c0058de500a235140068005064a3f146f690271b0e35bc27680ff009a49ca007c00b1bca00340028deb011e00e466780dd014602b46f3847929360fc46f780711ade003c06681b3232d003e002800d1bd6023c01c80ad1bce11e4a4d83f11bde01c46b7800b1bca333ca6e87870fda1e0c06e8059055e003c6ef8cc10d9e0baa007c0c7000a003c1648ed71bc6557c6ee40718a1a05b47e28071023a0cc4298875d288902b6006800b1bca00e466794dd0f1220cc3bf880b0f06037402c808f00fa347c002865b015a35bc28681c90032361c04080cf038206fc6f68de308f60c941b79182819f117c002880f055e033423e8df1205a1a0415b8ddd0f2e377c21a9176815b117c04780a3001a002c6f28039199e53743bf87a90f06037402c800524e637b41928d87055e02040de880e814701446a280fb01fa02b2047c00b1bca0034047877f29ba333c01cc1830071023e273800b1bca202c3d48b3f1bce13e40688dec807300e403ec051001635146c3819b0022100c6678de5007a00340818435011d01b693984ed009b1ecc40a901e801701446a2800b1a3e0fdc008819b1b0d002e1bf80511a8a0034002844b009a028c0c983fd199e00c41fb8deb01ba01bc3c08ee100160efc269806d0241002e1fd800508964644a26800b00fa034c1fd83f71bd60ff406783e51bce333c06e8007110e117c6f7844b08f611f46f693431be2388c31091530d920c8432b869080fb0fec002844b23225134005800d00a235141fe8ccf00620fdc6f580dd00de1dfc02680a306fe47cc216807d2685034e1fd83f71bd60ff41f28de7199e0374003882d08be37bc02680050896028c8c8837f0b1e1d9ca6784932a2a1b246ef87611be245dc2cd847d1ed501f632b81931b7e11ec6c38051000a06ac19281cd0b4609c46ee90291bc63a143a886711bfa19cc65c8f0a80eb11fc1c284330cae396c21a80511a8a161403a81cd03a61f0c3e087c91b0e366c6f187b70f1a20cc0ca8fd900fa40a41a08deb1bba28a424784631be102360288d45039209946cd40379f6601ba008c0511a8a01b40088ccf1bd6035c0288d45006e021c006894b011a4b62008c3fd1bd63794807878f0f4e003481f8ccf00a2351401b801109aa037c08f8411201e1e3c4038f250f1610f403f805f01a60ddc59f865b07321dac389821d0c560c0476f40df80a23514036c0ff1b0d0046807878f0f4e035c01b806d00220482069c45f087a02c2068c0511a8a00342738501153a35ba067c3e51bce0134225800523220dfc27380511a8a00341fe83f707f6145c6678deb1bde0efc01880dd08be5134037800b0efe202c06880cf1ade13f49a140d1801a070a047c0511a8a361c0cd8ccf001a00146f2903f1bd611c41f585a70962379c2008377166237bc3bf880b22561b6c6f8408d8f023b84825401580a235140068403199e00c406c8f311bce100c66780d900a235140188d87036a0654243840b001a07841fb806f0db237943bf8783112a202c3d4801512ea407c6b781d1204d01f60288d45086a11249368d1e802b001478a847100a235143dc8fd9002a377c76b82c90f3100560da80051e2a01f46f8801507d6379a00ac1b50102017c236801480fb00341658ddf01be077a03dc4ed01ed01d60288d45001a07440e68d6f1b36361c0ca86ec80e30b1c03b8cc112c501a6a6e8f871945014600080510a6603b2028c0010b1e00340c980511a3e01240d38d9b1b0e06d40348de500f637ac07081e10f8a1e0ca6e8ccf02fa01c2034c0010b4a014468f81a71b36361c0da8081032600042c7800d1bd603840f087c50f921e0c41980691bce017c22f8eef07fa333c56c94c300b6124c16e8dbd0546377a034c3e900a2347c0d38d9b1b0e06d4000858f001a064c6f580e103c21f2441987c50f0601a456c94c31b7a016c15183e71981016e21a844b011e123a028c0010b1e016c667807500a2366a03dc5a5000101d602d80011b0e01d46b7851d02c101d60328ccf001a1dfc5984065801a3f3202dc05b07fa379202dc05b01a2034c0758cce80b7064c000858f00ca35bc02d840307e637ac6f3845f00f5016e0c9858f001a333c81f8deb0b4e366c02d86ec80cb00040c9858f001a001408281671ed237b403e8ccf207e37ac2d38d9b0376404a02dc7c500771e0c5984001801a000403a8de500b6) (ReplayFast.packedGroup 6 0xe4477185ad0e0216ec60381730062021c01b82a701d230ac01c8c9f05f20cfc164926a80732ad455c8a811da219e4865865c806f021c131829f19862ad455c8a8115da220c4138443088a102c76884890ae22a82018d44d0bce16ec0b98055215a325c53a845b267e1fa2005c3fd001617b200ac5f51c01002e00580451e3a0ff42f2400f801e00466768ea2801b19fc33d8aac80170fd47338abc801331043198a8c800f08ac397400580a235140078ccf0062002c0038d9b001237a4042800d000a0fac1f883e51bd637bc6f280dd29ba01a421b837924561dfc3c485d3102e20cc6de8b99252e368468682db0cae14e431c8ddf1be22c8c73f8481008e37b46f185570175003e1f9800b801e001c6cd856b0015003e00a80071b36064c0088d1f1bd6002c00780dd006d003e0048de9001e379c48c88150f1200540038d9b0326004468f800b00a2351400693e9006f3cec6674015801e002c6f380071b3600246f480511a8a003401c8deb002a39a4667803101ba00da00ac0071b36002c0e480050b1e39c401c8deb001237a46f38465002a333a01cc0071b36169c0038d9b00160724002816d03e900560038d9b001237a40288d45001a00c406e806900de37943c48833091e10d421c89b71a3d003e00784e7000e366c00581c9001237a40288d45001a0014286816d021a39640fa8d871bda153c29d89490a4e0cea007c4e7000e366c00581c9001237a40288d45001a064c0078ccf006205b40518d87002a16742d38ded1bd6070429d80dd15e500560038d9b000a07ea007c4e7000e366c7db800b9bce001c6cd80051ade002c00784ed1bda060c72c81931fc2347c2018010801f35bc0048de91bce2464006808a801735bc6f380091bd201446a2800d199e00c400580151231002e01c8ccf001635bc6f384e709da37b40038d9b0b3a07340288d45006200246f48de706f61194006800f1bd60374037877f0f12202c40b883329562e84209803d0921003e6f380071b3600246f4800d1cda003c29c844d1742347c01d881a807301446a28ccf0062002c6b780fd001237a46f3837b08ca001c6cd800d1bca01b401c8ded09ce16740208deb1cda14e45d0881b1e4a1e0c40394ab00e60e643178d5a8083001c6cd81cd001237a4232800d29ba03743bf87891ef2205c4198b99252e368401ec6790a724f3c6f8400f800e366c2ce81cd1bce00246f4800508ea39b4a1d84b1080214e46f78ba110361aac7928e232955002e0288d451ade03f40048de91bce11940038d9b001a001421a800b1bd6003c6f28403199e01b46f681cd08ea1684258803909ce022201cc03d203e005640888150c121e24030942e801f35bc00583f71bd5002e0048de9086e37946c3800b01ba03c2005c0511a8a00341fe8ccf006201bc032877e800f002c0208deb0b2200246f4800d000e379c0078de500d205c2007c0d5000f003c0038de4801f00246f4837b001601046f5859101c2119c006843700d2123c667882d00723c9405c40078082003c68f800b1bd6164407081bb001a00141fe83fb000e1f14416801503c1010600581bb001237a40288d45001a0fdc6f2803d0082100c1f58ccf1bce03640378783133d010602080ee8073002c02884ed00f600e2020c0a900a235141fb8de5007a00246f4800b08ce0034037877f07d6379c7bc846b1ade1004020804d1bde377c05a8e22809b00246f48d470119010600282b5056e378c7ef8df0802b064c02d908e8017002c6f6400f80a235140cf80108017002c6f380091bd201446a280150082003c27384fd123201c46b7404180a2351400a8de5007a00246f4800b1bce0dec232800d0b1e166429885331bd6038421b8069091e333c41684071e4a201c6f7865b073217bc2e78147094a039200ac0091bd2002c6f3837b08ca017c0288d45001a00141fb83fd07f637ac6678def01c200c403780070efe202c1e48e231d0a378c0dc95391bba3c8c0e88d871ade0654a58400f801237a40058de708ca017c04280511a8a00340028de5001e11d42018401199e37bc06c8f791eea388c3bf907310f60abc06681d11b0e35bc0ca80c4801f37940048de90016379c1bd8465001a37ac0708437001e101c66794dd1ef21dfc3c4881710664a5c20987970a7219e42c1874d1be1003e6f28de71bde361c0048de91bd610dc07080511a8a00f41bd846500be0214006800501fe06540088d1f002a343416d800f1bbe37c46de82cb1d0a24e42e98de3100647ec779876b0cae37740ff829f050100560ca81b5105e1f1c76c400f801237a421b80050f2e343416d86c71bbe37c416582f6801700246f4808500a2351400683e51bca00f41bc83eb1bd6038422e843707e60fc46678def29ba48ac3bf87890ba61ed440b88331b7a104c6d08d0d0cae361c31c8ddf164603fc0da8fd9169e2d2c1338ddc801301446a2800f1b36002468f819f002a0042004c041089237ac0078d9b009a37b42c884610016379c0708435091e0fcc0048cce809b002c6f3800f1b3601042248deb01c201446a284f907e60fc4a4d8d87199e1b6429c8c1700ea163c38e85828017003c6cd8041089237ac07080511a8a002c6f2803d001a017c22f8d87010203fc0da8195009a21ec05b87a30f763e32026c07d00d6013400282af019a074c6f182c3057e))))) (q (q (q (ReplayFast.packedGroup 6 0x2862f180a0831b081c6a1417d82fa18bc31989be82fb26f431c89c082db139c511855902d905ee09a8fe102ea06b20bcc39f071d05ce4b7835d129d05c62ac93670cfe3ff445d848910ce12d418992d682db154c515416792d2340c4ec41538b7a19c471b8c3f0fb9053658a8077235d051e5b38c7282730d744a1413392de088c4ac411788463ebc8664115822a045c08d89ca824b1c3439588af10c2229472390e1276e4eec2ac87e30d1e1a3413c859282430d745214119898246942a4811906fe1d146dc93b4823f406c0d84119a1d62ba205ac0b5095d014604a80508067096c019411386123f0a085c47b1459042632889648207199468240ff8b8e3dba04ac0951255030e0bf80c281fb49943bd40f98e2235c207bc0290fa503c62dd944d01120c1447d40ef96ba2c3a076c5b7235903ae198948081d320dc73940e58eba32b206fc0770e61036e1d191b681b30bb483640d780b617fa06ad04912b1034e1d3844681a3145c09290d9019f0cfc25640c58cfe18c471d40bd867e21ba05dcc8713bd02e60b78b88814f19ec42f408d96a22d0c0468b24814714b4295898d0a5a028c053898a816b006464640a78a5a029c3af898e814f14b44bd80a70a2e14b44bf930f015b0d8490240a78a5a029a054c5bd290d029e293898281471b1c293852b0ed214b499f897a81430cfc001408f845e0072046d4c11629022e51a835d16e90226a1985e6810f38446c88db31bf2381c5a38d3080fb388c56240198ece00645748b4c80f72b1c5558af7043e2d8203ac16701790046112801080e70cd4935833e80330064039809d0a9a1c0c9b18d688033106c03a80191d6e074c90240198032107c03d8e8d005635fc04e932e80f70ab4153809d04e600aa00cc07b084601d4a81841f08361d8c00c830d1dce50fc1a88ecb1d6e09bc04b84a7055a3d843af876700fa066477d872702a2132c07c85e1071205ec1fa939080fb1d9c3af81f70a464b7203dc075083615fc04f8f35039a3adc031863f0ed901d650288b080e7257422a943720da0f2a038c67b0d3e458c037c263081624bc1a8406d8cf609aa035c5590e6501a664c89e880cb46e4908406196a6015202ed4191df5016e2de8191045208aca728429005501462bf830515de4812026c4b71441011e29683d080832c5403b915c807b15fc9e0403b8e161cb42fd403381b644b401987de801b0034559401381320aa2005c2f3045e4f0444e803b06b600f46e2833f05e608bc44e93c100764e14005932106b600f414886eb0b6a004c8af403d85be290a009c1571b8a33346e49155002649f201dc89d27824c849c2800b007600f40ab89e115b62afc39785c30c1e0d7456b88e90e620a4445388af10461bc4423946d10c22b3c1c8892b15aa22ac51085511cbe2d2201ec03b270a002c9e09321113a15dc11782f3067e37546e2904911d22afc56b88eb0dde046c39882910232044c45385b50b661004a368dd109123a6201dc89d00164e1411785270e62229c2bb82f324ee1474299833f1b8a336c8249479157d004e00981871989004e2f7846301ba3de4a6e8dc70efe183477c82451b7500464b68973043e2582005c4db270900266b58cc702ba365a001c009079e00c40058521157a0014009801100ee199460385f50082011c528803b1a4632846948fab007a3be4015877f005a013c03985170006046c5464047802200240028521079e01dc60385f50be6002c3938031198209646708ceb07ae00f44b590371d6a2aec7c9404180122af401883cf0022199457a8727041225ac81b82851d124b1201dc009157a00c400583cf0022199457a80770a4228fc0028c070bea17cc2e7803b19c2335c67583d7007a3eac147896b0fb2336481b8857201a3ad201dc0110012001429083cf00ee301c2fa85f3157a00c43328af50b9e191401d86c71bf637dc1eb803d12d640dc75a8a151be900f6393820b0a1239d2008c013001200140058ce9007a0044698803b1bf1004e0048031157a1c9c0258f1d12e23b3477a94010671004601e800b19d200241e78031000a173c1048f5f12d634c481b8e19005e297c5918d850efe1e047038e291df21f2c1598243047a004c1cc8435141a447c9598010807b002455e80310016330401e8b23057a45aa01ec03d02a60534004800b198233a41e78031000a017455e8df901060ae402086c715763e7c28b82c92a2245240b78f4b1b6635547168d3122ca057c0cf8aeb020638c471e850712d5010601e80310082083410594008083002455e83cf00620104115900912e10106004800b05e6330201ec0090e4e1b1419c403b9fea297a004c0090b7600c4103920909b9002601882070a42464c8cc8897001200ec1958151029a1624025804f0456145c01e807714a228fc546804112c500ee018820712d62e742f240098062081c4b585e50062081c44b919923261484380900921ae012c027822b0a2e00ec01e8077180e18cc0048b71138a2bf4020c11b0006352c1478d4c807b34c47088e071bf235548dd894103261e446c8403ba7f6466438a8dc2806300c47c4937f25f60ed4733849902a23c7201ccd411a9a096c65440318a421adc02a8031270900de01b803919e2096c6ed403984c2097466540379c16337412f8dca8063148435b8055215a002ca2685ed0bce) (ReplayFast.packedGroup 6 0x38fa135cb4529ea2ce2133d36f00aa08a42dd825f0e4a360c06d8ef480a32d34028860e84cb1ca4005425f84564c2c02a4195832a46da12ec7ff021909665308a5b038628da101c00716150496101928080ff01fc092424580fe1d5a121c07f0da9090603f8906847b01fc564420380fe1dba05bc07f016d065e03f887a821b01fc3cf40bd80fe3b52034c5bb0c96179464d80bd0c964dbc2dd872507220e8c1da83b109e23bd471c819507ca03fc9529451062e19dc125810d09a24f2403485350eca1d74625819706a223d415081f71289065ea048373249223cc69b937d040501a632583e5076a03fc64d822d0e4a02f403b8c9b09e2065432583e5254a16eca28824b07460ed477a8e3901fe0c5c08684d127924dbc6c18cf7047a0fdc1d885ef032e0dac50383512546163415082410a66161c7028ce71c3e01a47134241931a14dc1918cab03821d9c3678c5a832f065c05e423d89e20ed435790151eba09dc11e898d249234da11ed24925d102f664d864b017a0fdc93040bd8b76192c121945107ea02f471080ff047a090420440bd8486192c05e90ac84870f948db42418c960fd467482411c5211f483342418c9617bca5588110c121b1432585bb0e4a38e477180fb021a4f246bd8d911aaa06f40ad8140817b192c2dd945107ea33a407f936f0e4a40dc358808901b61b147908ee31b0604349e4842b017a35ec6c88d5528063d7c0ad82891a5634c211ec5bb0c964a941f285e4836336246fa83471bfd059e78b8167038630d20b5cc010e462f320b2c33d02ca05ac0d8423197d6089499f8b7c844b0d54586421f8b7a40dc99691f0843b0e141c6862681f3046c07c4215842a38243678e2e842b1b243658e0284234c3432a420da61a0152102ce310bea387a0ffcbc3179a1fec5e241fd8c5e4cea0f9c57f2382293464e40858c662242041c2731fcd020613b850f02a501fe478893f010224b403f80850106081445388a510fa391c0fe893521a624a40ff948106c2392c98181f283fb4cfc0ff40818ece02040fe8921041a23c20fec21b03fa234403f805511e215fc46c821f11d5020603f8211125201dc10a8921040a229c42381ff00fe07f44688081010a067418283bd0afe243c02a8543045208ac48b84bb1ad21d7c11b4215a35e43ec852421180fe084449081c311d623c41aa8db91205084647881fd11a20d544818023127d083611188d8840b037c03fc07f11a207f61ae88f083e72e44492407f92621d9403f417782362f0203fc07f127e23c203fc1ff03e608140fe8c29010201fc0418d151e6a06bc13b8a890702020403f931f1a2e4c4c0bb93a883fb07cc6148205041a09dc2178431131247a4102875d03f908360f98a4083fb246c0fe8908840b07cc040807f010607fc0d78db9185206b468a827304de08446158215275208343ae8204841b30a4040808300fe34541378211035e30a40d68081010601fc68a827304de30ac10a8c7b0e8a083210acf110252109473b4211835a1d7420d8f11040a083429092dc841b06b40d793430a92452438182ad1d8e0d32102c5190409082e7b182aa840b06b494d81cd1f7d07ce3ae8763123624b404f81f303ff240c1aa88f083e736e4484892903e624d20fec935125a021403f844103e62084422893a83eb04544ac41f3810a01fc04190e30881079626284c1098600a45c9802a83c70d5458441d183a239020efc3551615074620584ee8387070c0e894068387142c0e181df0a2e0d6c0f186370c5a077c1448b17018229e20f1c28903be0d6c0e8819d03c22cf4056925283c3130461d82371efa3bc208cc11921dd077e03b81d106b62c3c1af828913be2c6c75c872f03be183c04a83051fa1077e93b89e7160d0746144933f0c1d0716368937b0b25070e1448b4c838335346b9815b19b106d6014823283673ccc15341a39eca0ab2014c0290b9609d405e419f80563bc49b1419780ee2cda0c7cda91b66174c6cb4151981a30546198b6e82074e5c11940bd8ce2287c33a40a182a20c240128727017a3472039cc350c720a1a003c0a1000e1ae47c492470a461d7419f80730e5e17ac6af80aa80e702840038f890d720db43078d07285a3e6a003c07306da02840038d070c1d001e29180a100e6001c0c79037236e1d743a88102831f16f44b341038e423bb405e40078eba01cc1b8836f0142148c0819209032e067c0d1800724121c842c4818f0055068e83583ba833f1c8426385790a5235641979257194a4cb488f419780e60db4976418f8e060ca41e993c7085e144a039c52300e61d74081c5bd0e5e16ec2e0822b067e4022039c07304561d74291833f04da5004872407381421d74390807300524a9c1e993c7060a3b3408180db0c260cac1ee9485085e050e2bf92ec820748243ae807301420f4c9e38ecd12e2040c2648365254e0c148768721079e050c291875b067e100420385170cee4acc0028c7b031e4bb404981fb166e1cc44568779265628ec4bd91610da60954654824102362c3a0c7c2a9059639940d892ec82871d7427e852311ed01ce90487211dea00ac103807281431d7439083a3076a3bd40c781970bc2050c05041978eba0eb40c78055165a2cda0cac3b507463bd41ed864b0b7603fc47d418f86da063c90483a30eba319c1d68055166d063e2f085dd0061)) (q (ReplayFast.packedGroup 6 0x399c0a740318116194401840c3861a2662045c651019602242f2944d0746022c7739423063601a2057d343021d022e32880cb0bca022c1f294508117194406585e5074602242f3876701162664778835105421d8c0d781231bb1022e065865101122624a2682bb0ec61d7c065810906d20dac0b78999060a19442f380af13d63d5404586e8815f194406585e7290e1d9c3af87d700760da41b5816f060a17941c880af119e510c25440af863e1c1c182829d05421ba433b93f7015e030c6cc811386ba2cf2084c6510bca0e8c0448ee681174fdc04540cb8e020d3408489890ec6052436e84770dfe02fc3288767118e266406585ed055a423c08987730a6d032e2408477017e032c2dd85bf0df246142f084091fe2061c79741498ebe1bfc4c485470ec6042406487010ca2052423988c70dd23d542dd876700aa301c2c381508293127424241098e0216ec3af86510c4a0dac75b86e906d205ba05ac019016a26248f38419287e46d450540d3914a391c453887d13e22dac42c935481870f7c0fc408b81161d8c73d408ba5da022c45b899881174bb436b8763067e034c6dc937d0db61d9c11482890d4e0d9c9fd803b1332120c24086a70cee1d9c0a4934502120e44061808a821312040c3840881870d7459e817f018634d403b8a9a811702bc4f18a55011502be0c284d7106a20f472388af01be02bc51a40d381a6042445b40c593da30ac4cc40a784ce16ec18280db04be344201dc1e71792029c5d480851796037c456877900ee03145e084d916120d545bc803b267e2f32062cb0903ce2f240428bcb01be22b43bc807712160d549958761179a00ec71d86d11c96392415a80e308c2071c12e403ba4ee00ec5e281e7179219dc33d8268814f49dc05382931785029e58480851796037c453886700ee49dc1aa8b7913fe027c05383910bb61fd410d84eb178d029e0f38bc9010a2f2c06f88ad0ef2229c433807724ee00ec5e29239111e121c10d86d1235e09aa042c9ff24ee299401d8bc503ce2f24042936f03c62de45e186390a6a1d7404f8bcd00da2f1c7ab82772586082a042cba90eba2f340f38bc90eca2f042448521177a029c1418bc6807749dc0f38bc9010a19e45e3803b051e2f0a042d32b24ee0c140ff8bcd03ce2f241489175117622f443e887321aa2f1c04282d900762f0c0628bcb03fe2f340f385ef1792195c57686bb04c60a9c53286330fca095429a86531ef633c2148c30506c242ac5e38295056a0a4214ac1e717920c140ff8bcd010b021453242918682079c5e481ff179a0c141b090ab178e16dc1a582630cbe21e445f9367038e0d8c3ff887d1126242c08686d10c662992086c0e308c20432062c1ff179a079c5e4890b01be392c45683610ef24cac1a08305018a2b44855834b1a322f1a062d371038e031458082b505c2118412ec25d06c507fe3ae8bcb0e161d745e581e7179201dc93e82911612079c5e4835516f2255c5198bc68077079c5e485af0c562c2414a8bcb01be1c2c4f08fc706b622b43bc81ff00764d7c36880e311920acc77f41ff83fe2f3458481e717920d6c5688679178e255c9944295852a07fe0f38bc90b9e17bc39d829b053207fc532429b83ce2f24387867f22ea2bec532429983ce2f2433f862b05320a6c368429983ce2f2433f862b05321b4c14dc89310ce2c240fe8a64853311840e3890b056a038c08687ff03c60d8a14ac75d17990a4e2bf89fe85234f2c568428396120d6c56883551b722de2135c67704d323145e341e78ebe49dc3b38bcd17820a442a88555177e079c10d8283178608ac584835504d22de20f3c76717822f341488559177a15545df85510ec62f2c0f3826b1786342402a426b84d62f345818bc70ec62f2c5e2862d23aa229c452887d1c8e4fac726834303aa2de20f3cc91003a256c0f38c6b1d6d0a463b18bcb179a09ac5e28a650c6a3924929867716060d849d5932a851f4cac01189fe85070a0c3b18bca850709ac4f08bc484d71d7c584826b178e4cac20b92ca84d74cac93b8bcd16120a0c5e185b10ec609ac5728bca8507191c078876301b62f2a135c22314c9042e2618fda811f0d3406d872904d6023c005836d06d20dac32694c90d3a1d9c0b7810b0dd206647558cf4811f099400c808e84d7036c394826b01b61ca4047836906d60db48128283050b1d9c005426b8032002a133c2292041083638182fd237a139206dc0db0b760834325860f060a312c74582bd06a1036e32585bb0bca0e4406d820d0452097c9d9826701be229c1aa88371e4235a436284b309ae2de45df8bbd267e22045e64267a766099a0a1c1430c1d099e9b7826b0ebe2c5c135933f04ce2c1c140cb0f01be01dc39492ed032623b441181570a6d09e631e881e84db0bec92c8b1e84d701dc06f8267161e229c41b826b04da2c5c9d383910b76191c39282791e7219dc1f292a484f3037c45388371652135c2598abb0e0909b64578861115a1de4453883704f22c7c1369259162909e68708559258e2c7442a81a1222d09b658f94f3087d099e325876104ce0d842dd872501be229c41b807700d20c6c30f86771c9a09aa133c267240a183a133c0df114e20dc3b0826704d61d9c58b88a51c8e211c136826716762ca406f88a7106e4e4c8db426d84da2caca79924084db158c8ab8edd1a9e) (q (ReplayFast.packedGroup 6 0x4c34059852d0cae276c7f080910a4e07dc0b3800b067e1b7401940b38dfe4c3405184c50df614b44ed8fe10756363c7dc80b32066086419f8247206a00cc44e8d4102be331a019cda31b2e32f40198da48123030c1d584e5098a14ac227841d0a5a145c07d8d650122044c902827f12aa053a089c3311d3d03ee107906e81870eac227866d0cd6276c21080e3083a14b47f0804909be14ac2938b8f0e0a032c2048113018500fe01a803f196d030e28b83ab0a5a3b3c0528c51009246640518f051fc2134c21a8f5f02624c3407d895302ce485c92180c31b55044e28b87210b064664782852d1fc20eac6c782031ebe4c3410886e312a6485c12c82c106aa2cf2071c70312663bd2065c3ab0a2e0fac09640c3997a00d46b3848b100620243d48789122a54646598daf0b0622cc0e98721066d02be75e929a814b23bc0aa84c509c9022e02680648113046c043c3e30de90216089808a802f34dc4bd4015a58e53e407181bb0179000e03280690006005421386b521a1005604290370762000c0038c070e421d7c85685bd002e25c41138ffb05e6285462c84c7000a381c1c38014802f000c39085bd011200943628d82800740dc1d18181010a16f404490ad000619c43378209084e005c0528ee70ed2030c04385bd0ce242b48b59169019a0a840f880ae818715d462140afa15a16f433882a10412184c81b83b1015e06b41fe8cc107ee032a057c5ab03d2459c0614087a39608b200bd0ad0b7a000c3388209011235a41678f4f206e0e8c85685bd000619c4104866f084e3b8c16780170112061c7ae40178b7a02246b490370ece3d3c0578ef1287e0ecc2c54003810e000c0a990008007000c85685bd1ff6021c04487670d4206642a480170e9e3f8c0a588de810f06042de8089215a021c0529015041215a20a9c4270906152a043d0ad187e40dc1d88181010a1da4a4889770fa2021c2cd919118962b840d681ed27cd021e85685bd1ff6021481b83a307620224773818126fa054c3de8c270ed215242d1808709fe01dc50a81b113f1089e2de8089044e0b344914227a15a313c73a87470e29082e2138fba830316f404490ad030208240eecd690d0504fe7ae8f5f026a09c40d681e925b9030e66080ca810b01a485685bd1ff6148404285351fc9021606190ad0b7a0212061c5bd1fe625c2042cc5925e9019606185210416030c29a89810462019454c8bce80cb2f3c11880c317be2c34032852b0109019638884f52422019408d8355106e04fc885885b05861654a46836303ba1ffc120420b8eca030a0ffcf3f22124b520b2c1ff0405030e0618beb0ebe0592061cb051ac2059456a80c30cae00c410540d9813e03641829437200e47040d1836b0f7d082e1828be901be229472388a710fa030c42c8be317c2030c5f480df114e21f443380770e1205946c080c1188e00ec5788bac8187082c4128d8104162fa40b2876701862b540e18be0844b027c79e420b844a2f946dc8b7c83e7008c018416582ca2f941188be717d2037c4528e47115a1de403b8709278a2b9c88191cf161a0d5415a81c712260d8c3ff810c82cb05945f08d81213a008c6b041658b9e002c0b28d8104363d5c118873b03e62fa406f88a700ee082c1118b0c8417292453d84ab150d059658685cf00162fa406f88a51c8e229c4338077149e175c0b2827729021dd45f540c38b7a030a101c30506620d320ffc4971585038e07181dd0b2d033e26080cf060a435494940cf8a2e43a4a7081ff0b7e318c06741ff810607ce293876881070c14390930501061c120f3c06d0519078e5e092fd161d03ce07981f883b309c4a1a82a8839b027c20f839f08ad061e011808082db19ec0b6418584ee07ca0bfc4b70aaa40147a9416d90fe22f45514007800e4cfc97641658e52255c3af800a829f3a7c72a92748293088c1aa89f70929050e31f8234821f0c2c6f940f19d9a312c746863f0055001e3af933f000e050c99580070ec203c410d810e822b01dc5b6410f81be22b43bc80771472183c51d8f37113103c606f88a710ce01dc0778a390c1e175c04f8b62800f35b4995876101e203bc00380770e42279c51c80df115e2184456877900ee28ec24494f909b207140eb867706de1c544d8916881e3015408440078ebe03c430d857f000e055c0c9810f0ec228ec6b681150502139c101410f86da043a08ac0df06aa22bc43088ad0ef201dc0778a3b1ada23fc121410f81e2186c2bf80550452001c3b08721260a0c140538a1304f60a84126816481e3186c3af933f01e1042651c80772656279c6b640078ec21cbc3af933f000e03c651d80df115a1de403b932b1472369c44c839101e2086c4478d6c81e3037c453886700ee05348d78f50800f1ca43b080070a6d015e02b8e8e819704d45398959022a40aa061cf9d0c39022e0b68a23072a289203ed2ed0063030c3b180310ca2513403e80f1202e042419f8727157a3da419c407d82121d9c328875f0062160c08781490116032c1828a3d09061d8c062833f00fa301c03b8db30a6e076405141498ebe00c40618651289a1d9c51e847f09064b4c80b410f839a1d9c09d8583018a07e2084c0310ebe1d9c291858313320c34267822681974af431084831479022e3b3847f018628f2018c651289a022c1828fd50dfe16fc2dd80310456) (ReplayFast.packedGroup 6 0x38c06f88a710ce01dc5398223235e3222094c39112a251b208ac09b12a2038a074c07701be229c07184a108b20e44a368951013703f487580fd0016001c07180df114e0d5404d887d00ee1ca408881230252125407485330ed103a610d8c9d04c6018c04f84a1286e51dc63b840b1a6609f484c81528137002c07180df114e20dc03b80fd01d2027c04d90eb0222125410d8c9d00c609bc9028f3506d63b1c01d8db11f0a106c1c8945500c9026e00580e301be229c03b897b0136125408d803a8137037c453887d00ee03f4074800b01c60d5443381150e12311c4bd821b044632740a98a5718de019404d81cd04ea3194015411581c6037c45380fd01d20d544bd800b000e21f441b886700ee2e5408d83e31d62311c0328ba50136108c08a856881d303a40a741559b724bb20a9c22314b9053e07180df114e219c03b935512a246ba08bc11517360772071c0e301d2053a08ac2750b0103a60a592ec81c7053c06f88a710ce01dc07e85cf013e038c3b38f5704360b142ed85ad0722076491c90eb26c2013c7b340e381fa053c06f88a70e522c3c0a9873b01c61da41b0948102aa4cac08a80e909660194648811682ab089407e415381fa053c06f88a70e52055403280e902a61da41128b3882ab1ca40aa875f141d0556211809f08aa1da436d89e4829f2c5407e8077029e2c5c4358b1b02a7002c003414f8ebe053c06f88a710ce053410d887d162a03f42d880770fea0e44548815300324bb20a9cb0f01be01949768305034a2daa0a7c0df114e219c0a6821b10fa2c5407e85b100ee1fd41c88a91115a053c3b38b16829f1d843bc8e9316d5052e6dc80fc82631b3470240e381be229472380771c963b04999867701c504b62a3806482334a6c0324113860a046499f81e1024e04bc3938f4281fb03f42e78729050903f607e8007169249dc30781c318ea1cbc03b80df060a279c0d2806512562b3a07ec5270a2e183c07e8fdd00c903f6307933f01fa2d2207fc767278103f6293860f16b231d207dc1cb1d8e4062071cc8f00c90346620886d1841033e2a9806481970ee43e74083819e020c3b440c3a7423ca2052ce171c2614ec6c540719a6e2562036c0af0ec62c2c1aa8b7b012a2f4c0618bd70b622f640368bab14ce029431c93471126219443b80cb17ba19ec03889dd13de0192061cd0f03be36e45bd40959a1e025461e802309e502565eb8bd91a1e01b45d580af01862f44329809500ca24f43ae8bdc812b30ac949897080db343c0368bd30afe30f2036ca671616032c5ee80af06aa0d6c1ae80a516f62b4c5008893013e1d943b18bd117b218e4036809517ae3a9c13b8d210ff60b645ea86d30cee5362065c75d015d030e3b280af815e2f6a059cb0b17b60d541ae8b7b140207cc0118bd917ae17e406d8bd4814b219c05281fd17a902be61e80b317a602bc01d800717ba13cc06f88a700ee2d7c5d58837012a01947a9839101d2363c0b2828c812b006404a8bd903ce2f5a057c0b3015e2f4a059cb0b187a0d545bd80db17aa2c2c06f88a51c8e229c43e835b15a6008c5eb933f016502be3948b0b17b6149c0e18ad3018602bc5eb40c397b6037c453886700ee02448d740b383aa2f7200ad2c709b2334423782b7002902be6dc94388123024458540a5814a2f6c05786390ec62f62057c22306aa2dec43391af06b62f5c6dc8ad2814b088c1aa8b7b10ce173c31d91af06b62f5c569841704ee226c4628bd917ba198433b8e4d24fa0d8416c89aa8123088c53340498d9e3812019ce451d5a0742005c52d001614ac19f80908017012401984a10a56002a048c0330a5a145c20080fc80930eac01984a1093e14b428b84d3086a100c29583eb08020cfc07e8049014a064c04f94710ed21c840488aa519d238647108d3106ee3e82048c0ff010a02448e040a580924bb2048d20d15090216163936080934cfc3b44033806601241d5852d13b63f8429580cb0812021432a8e87013a48e468389c9020a3f9c34580e30a4e0cfc80e87ac810b0eac01989db0a5a48e434580e31fc2145c0248527014614ac04e80911c8635944e48105067e07dc3d68721010a00647df80af018e513a042c583010a32ca048c52d0066276c7f083ab0a2e012406584090a4e028c295844f2472417c877905f004a1a2c04e8fe1067e07dc69b8155019210cc7d286d71a65012602480650066276c04b809d0756113c20592390a5a145c34580e30a56149c048841d0b862e3c0758189096634cc35780850a7a212445480df06b102462958fe1182e10cc20480c908fa029404884e5220e3592048c4df067e4e343008f20809300cc4ed8097013a0eac227852d0a2e13042958cff0836149c4eb802b116e0cfc08e8f83015d00ce04883ab006614ac87780d10a560124005409180664e6c02483ab21de3a5c293852b098214b41178ecd045a3ffc9b788c7076e417c390841b033a22242a8835704f239245b2835506b61ddc56540498066006430740338066149c39740338a5602441d5844f084214b44ed8fe1006613940248b8f019610240598dfd0ce2041419f8b9c816710841d584e500922e3c29380e30cce1c1439080b30dae0842059c517045e114c3b4403389be14b44ed83ab0a2e00cc0258d65040e41ba019c9db0dfe024433883ab089e1084071841d0cae)))) (q (q (ReplayFast.packedGroup 6 0x237203fca8b001629fa006c04122c2006c02d80d7006229cc023873b0019016e023801b00821cec8b0802900ca155402d8031250629cc006c00d0cf64ecc545405b80ca1554a458cfa808f006c020916100523ae402385bd01ae022a023c05b0036011c02a821b00523ae44578861115a1de4020870922c201dc0188a7300fe238c58a8a7f05aa090a03fc70900523ae44528e470082458400d803114e615740238077115a1de4144925915ce473c88182f111b6157c24682b50179016e00d804700aa00a475c88ad0ef201048b0835d00fe2914032805b00ee00c458a925914e5011e0148eb9114a391c456877900820a248b0804706ba234c03f8065003228145398077048a2c5203fceb9115e21844538847106e230a023c01b008215fc0148eb9115e21844528e47114e211c41b91610682233402380650aaa4d7452c853f2786531c87b8ec108d21eec0df82c301c202da023c01b008215fc4668eb9114a391c45687790512458400c8a0514e601dc12289d280834584014858f0082011c0328ae9107d011e02380290aaa01042bd801b22c20d042c78eb927860c0c94188a7115e121c23183610cee0b0c423886121ee03840dc807f081614f42a084bd03161eec05b88dd1f7a233203fce9b21a206744e840478052010475c88a7115e20dc423886102fd010600d805522c203c441f402b800e2752014c121139e00045368a6b0ece29cc2bb82890ec2458401180df114a391c456877900ee235453b824514e1007611582290ec215fc1848c2b268615a424d84270b36168c09f81aa803729b4000c0fd012e010400086ff0986130400d80e300ee037c4538867012e006c00e821b0251006e00d821b000203f402080290df6025c260870303ca0ebc03b84bf0dfe0a9c155801b0132390c10c87fd1abe1d7c3b386e30dba160c0158b15167a1962015c00100ee12cc111830f14de4934538402984c6006c03f80df00820004260806501fa025c0f288a710fa229425f84b3005216c43524029a34e2c54187806d0e1a1bda00dc001008212fc07e809703ca037c4578861114e219c03b84c100ca46bc0a684950222149c0368bf10aa64bda000c0410a4e010428b8001012e006c00e802b008e4cfc01480910446049c0978fcb13c601fc173806501960c3c0368a770b62103465a40918082145c0008047267e0c1406f88a7108e22a403f8b150a4e2c3c173806511fa53049c08b44808f010404b801b003a00ac093812f000200a428b80df115e21844528e47115a1de4453887d10ce01dc03f8047162a1fd429380ef01220304390875f162e486c24484d9134e071433b889f19760c9c6bc40c1962a010404b8ab704da315451d80c126e9011e111916080570004014804101be229c433807709ca0e4435440018082006c00084e5072203f48eb8db9134e010404b801d00ee037c453886709ca0e442ea85ad01fa1c9406089d70e0a047c1848099074200aa000c04109c6010429380fd0036025c00e8db901be03bc0208729025e049c488812b067e011c456877900ee01fc2e79161019e269c075810300023e3c1278251080e1b8c66c410384724664a138e9081d7458432a8a3b1abe334416c8aae819f011c07e801b012e00746dc91610446037c07780410a2e04bc0938911115e218403f80c1171e28ec1ea80f71616033c963404781fa006c04b801d1b72010406f88a710ce01dc03f8729223214b419f852701de375420089a71ba203042448a3a8037037c453886700ee010404b80fd0b9e1ca410d8d050bae176c2d683910052011c00d82332736038e52592ec808f149c961851709ca14b47be81031e020cfc0da8d33040e1c840898b2105ae0cca014c07701be229c43385db07220104272814d0222125200dc01b004a011c01440cb81be229458a830f01963d4438585af05ce2f5c37b84b900c9032e7a88fcb180502768998b8e80ff027404b807f01be0c1445480e301964cfc5dd40e988a21c12071c097176a01fc020852701fa1b1c39489570ed101fe020809701fa038c04e807f003a01dc06f85170436229c43391af176e1d9c5dd8bab176a2ebc7ad948080ff025c5db80410a2e038c04b8767018201b403b8bbb17662ebc482807e81c7025c3af8bb68187130411b404180ee00ec4f380410296027604b8d6c8083025c04e80df007601044548d6d060a2ed45db80c301971c240b6404181be229c433807707da1bac02040c3800e027401d80971826369c5dd404181be229c03b83930956010204ec76701fa025c06f88a900ee173c0848341060a36e4065809d161e2c5458389e701864e0403240c3860a037c453887d240a31841b0930f1651027638480770b9e00ec50b809d1f8e16c406140cb800e00ec04e8bba818703f45da8db916ed027603b89e681370e940654097812e03a407e80e3013a173c04d8277021e08cc061409b81364bb204bc0e901fa038c04d85cf012e4bb413b810f1f4d025e04b829f25da03ac20e903a81d3045404d80df114e219c03b812881c703a4071814f0136002c0038077022e03f2094d1af26a9045e5b5886b26a9038e07480fd022e03f403b80df114e038c04d812900ca36e40a44129825247220a4c00b0136038c06f88a700ee054c0a48a7282a7001c4538867139a27ec4f989f5235616b4026414f8136) (q (ReplayFast.packedGroup 6 0x3c0e5837305a61b84660800c801f072c3f7875f06e6430c16982a7080a26841f7800f014d006628b801b013e028c00c8583131251c4a1b81a30135006e28b801b01460c14061808b01521934053401b814601f401e80b30b6202dc28b83050186019494c808b0b0612e400d803300b6024405487111432530482c80a70cee212418783110e4a240443485d91aba0e446f080e88037019401e808d00360174425884d0e22103443c88c10e86449433140b78a2e02ba03ec3bd00f9000600080d0816700045ff40a980020542046c0010119029e0008c068147000459b40a18002324a04bc001188902560008bca81230004619408f8002298a045c0010b0d022600087e8810f000460d408380024e12040c00116ad01fe000937280ef00045fa406f80023042030c001183101760008b2480b700045dc405580023082028c001183901360008b18807b0004606403380023052015c001184500a60008c5e803b0004640401b80022dd200ac001152d00360008a7480171ab40664007a6860192000c00b0a4e00540038729000202a43b4400b801600ac995400b8036037c456877900ee000400580330afe015411480150b7a097c003802b003a003458389a7156e4dc42a88f0d007a4e8a006c0df114e0004019800b0afe015410d802b001a02244bd400d8056037c45387f300660004005857f00aa086c00a80070b360a8400d86c700ee08a42de825f001a1ca47c8811102460c5439c8ab705fa1624059401b8056006c3b38a3a8037037c4538837002a002c00085bd003a00cc2bf80551ff6001c0068029162e19448768abb1332228c2cd83910e0a0a747a9801b00ca126c4a940298016000406f88a7005600cc2bf8055043620dc11480150b7a001c1aa808912f600a45d3865121da2aec4cc83911faa126c9ef402981be229c0058001005600cc2bf8055043603bc0438111011225ec03b8229002a16f412f8007009a01949fa8f0d0aa2082c724858b0cee0172000c001005628e2005c02b0c1d001e015860f01be229c42387f30e4200cc00a80070a2e00ac00581e51efa01442de80610762320c382821b00523e0410683f101ee042c032840b1c822c2a028c00700661d7c00a800b03ca3df4394852d067e1c8403b87610a2e00740068655014601440d9919904ea08cc7c74051a08e1ec47418fe9184900ae01980150056018401180f0805700546dc802a808f15545e0403d8cfe136428e8b0e806700540aa8b4c803b0074182805a803b00740288265007a0144019801d002a1d9c39285c30e0a1d7c25980df008e193404787d4807b00cc00a85c30e4a1c1425980df114e211c00e80010016001c037869d29921d9c679840b007a0192037c051003a099202dc001003a28e2028c015003a000486a8a38808f22bc43088a51c8e229c423800100ca08fc29e840b299241ec33b923d18e2307c9638c8a807b08fc29e4033802a00cc00e80011b7228e2019c0150b8600749d28ebf0e4a1c14259872900660a1400092a8806700542e18065000e037c00e80011442300200ec19501b5006e1fe8cc0802b00cc00d801d002a00f439780310afe2adc6b680ef170a0ef4995874b018a019201ec033003a005403e872e8067006c85b801d806600f400e8015003601062bf8b6a807b007400a801b006600f40538ab6807b006c01e801d0ece037c453887d181e304c60491c315da01bc55b403d802a00743b3801b007a036c5dd806501be229c43e8c1318124c74607403d802a0154019822b0452007401e801b16d500f600e801b002a1ca455b8305014e16240508123099500ce00e801b16910076020801d25da005400e80771e92006c18280a701a5007600a803300aa149c01e851d0a6600747f091670359007600a80410e520cfc00d87670d7600cc02a822b00ee3d2445388370b5206ac0d68111026e04147af801d020e0d44032897b1d6230dc3f34041802a1d9c00680ff0082426c33b80470fee036a023d4e726ae426a020cadd01fe005400685f915b600f628e80da8067003401e803329ce0a5a019c03d002a15fc019800d00ee3d244528e4700822b9c9ee4041808201942b385650a4a0bc44748abf05c60b741aa825c808301dc7a488a51c8e1c248818524807b00543b3803c8067014400ac01b00023004384801501be229472388ad0ef2000403b800d17f624745fe82f1239e440c57382dd038e04343ff8363000228ba00ac767002900ae0009320802b006c00a802b01be0c144528e4700660694032920506c2436c458403380023002015c00117d9006e00d933f00531d84077401b8ebe001c28b801b01b6002c99f8a3b01be22b43bc8077170a00a41aa8b0718ba2c4a014cb8318ba2dda00dc00116224cfc1aa8b80802b000451c400d8aee006c8b08029001a16f406b80231a9206440328033043e19443258081000e145c04a400d8082458400d803114e601dc144800d0052001c52988e706ba00ac398857f115a22bc541877910c200544114041a2c2006c0188a7300ee00a42c787290016145c0208a9f15263a5404180648083458400d803114e601dc01493b300161cc445687790082122473e8a6e808300348b08a83146629f2006c01b22c200a40208289008e016c06b807700623d2453988ad114a1de4723800d09b201fc12288db0016) (ReplayFast.packedGroup 6 0x1c5c32787651b1a01e4290802b00521d8c044805906820d3486a835100de1bfc311832d1aee04040de8f6d02810176000805900f20c343b2852100560d3402e806f80ca021c23d819880cf000418480250e36093419c93f927b50166014897a805700a401e802a805f155453b4029800200a467281570ec600bc6d7815f1f523544298852b0a420414145914927aa020410b8e0d1ba234b40c990471c06096c78d402f80021484000802f0392055c0b0853103ee00042988157219100be000802919ca1c6c3b1805902ae35dc19185310a5614840fb944b20824f940d38e031b1a34b4080802f011a3874037864f0ca6019c1268377000a3f8c97882b3024a422c1008dd080df0004046802919ca0c8c0ab85310ec641042958e03275214843ae8e2d08124b7413080211c5629dc53980071fde1554037408d800200a467281570a621d8c8208e030a420fc43ae8e2d04c229dc53986cb00da217c5354081805233940ab81f7026a36bc0af8d5080870004082852b293d00a6000803302ae02341fe852b0a421d7404780811aa2010ca4f8c7b026a3bdc05f8d8f027600a4003408f8002148429581571fc202340b18d510352003405d408d82ae00cc0ba8fe1035e07da044c0d519f901561a28054803b19fc00e40838e1e1c445ea4077845e002403b8cb280cf00041fd84011d4100a6033802880ff05dc58740798eba000203bc07b0aaa1c7a037cbc118ea0d545bf804700da484438888351c8e48141b093030e82440c5f78677118a2fc202ac1f7050e413a029c0010a42016c02a8053162e00043ae80618076046c1aa8fed015a2e1a02dc52b00010156000852b0002148431980530eba01545ea8b130c6600ec07c8c0880ab000429086390eba01a4588863917a618e401d80f91801014e5f986330c722fbc0348bec807b00f44d789ba807b158c01e404d8ec60002023c521000100f62aa89a480671d94000402b9c3638aa011c0c71d750076388911b222d002e00e800b2142021a000c00100fd007637f805d12e100666638d6b02b6350200ac9c71f4d004e5ea856307b1002e0058086801b34b46c6819b1aa1000600080a280171d14032400181064cfc0068527000200343b380130166002c04f8f350b5606bc0f68c7b08b2115408883911b824f9c2058ef129c64354131803d213221fc43488390fea5154047400b8016025400980b30726016a005c00d002600043b380b3060a0d4486a8263007a16c4005887f10d220e48ad801928aa00ea005c65f234e00aa000c00d0ece004c059801d009a002c0d681af03da044401983610046022c003811900ca102c9f39149293e1bec381805309d6410c1a8803d223e098c2d8909910fe102443486290baa175c000809704464c5438880148047003400581ad006607bc0114033869e0d34137870303d201e4032400b801a0264049803300f2011c03b800a808f02640198093004500ce003806500c2067a011c00d00f2338c811401d80aa003600e800d2409007603786c70ed10066189804c8027008c2bf81f3267e023400c8013006600f400e80a70112011c02d401d80b600f404a840d032a0074037912110850066046933f03e6008c01e857f0032016c037803311f206540364019811a4cfc0f98023007a15fc053808900b616dc0198a19003201b428a803a811b4cfc0f98023007a02342a8876900ee01e42d18641035a024c066826f29c60d441a7819f0e061bf459982d3010e102c10e80a716de00ca023c40d0032011c5b7402980523892046c08b000e019437f838b033e2bd45234055813e06bc79a81ed0b4616ac03284e1247100ae02a867b005502066bb81591b5d00a6715853b1b190076040801d0aa600a203ec07d011501962a480648117152c03240878a9a019203ec42300c901e62b9806480ef15d40324061899a019202ec4cf00c9014e263806480a316f49b240318612134200dc5c902f100662db870f01da103425b887f26d63b6a009c3bd0ed100360069022801f18fc119400d801e0a7c00681ad00fd003e006800f1e6a01fa007c07f001e09dc01e8031016609cc16782630ece00341b08013055a024c04c875f00320dac198816f0dd219dc74286a727d6310c053887f10f201dc0328869117e335404b80a115bd003e13b803104e6003403f800f00270a842f48232801f01fc13b8273059e1d9c3af836b055a02643148031016600f40b780790dae01742a88c43131212141eb808a801b072c00682ed05de028c066836d205e0d843b380f303e602cc007803d0032006c06c803300ee00ec02d81ff0a4602ba007c30504ee0fe45548d331a92405c37c8fd6801b003419f800d001e450403f400f8ece003403f81cb012648da006c0a300fe0da400687670396003c02881fb2752039c07d875f1a420aa41a481f30032004c02d805303b604ec9498ebe80a700f40c986c713122b8c032806101161c9c6938053070501867138e2b19ce34bc207840d005e02c2028cdb90ece00340e581eb0ebe07cc1828013001e0d8401e8019003601f42a580650a46022c713840d010e0184028813d005501f605985511d0a1ba4314805d8172029c7a3803280370c9428d4013830a02d49f6400f83961d9c0c1949c801b072c3b380f503f200340f9800f059e0a9c0099052801f072c0b7400d8ebe))) (q (ReplayFast.packedGroup 6 0x5a00ec3730e9e092c86f400987ee00a4000805d00b6011c0348005009a0c141b4836b165e3cb47f4943b271a4d8400e86ff0b8a170c30892eb025a06b40c680a50012256401e8995013200da004c00100ba011c0348005009a30946598009008a174c025401d80b600a40398a311c9e4f5a00bc0770021002e04385c31e6a0672002c0050052016c04d4005800201340148069008e016c02e840307fa07dc02a8135001a00140058a8f14224bfc6438d550d920072005ccc91fa6063a002c13503ee2532000c04700520002001c07306720cdc1699248800301cc00085cf00b6001400580031a0a4b0c7f591490e060c1450e8016800700145ce800b000601cc026805b00020094203840107e200340118d671b5232f46cb8dab007e04cc1bb845f1a72007c69b819327924f5468d843d201e1e3c3ca8f25100e20cc59f83971e3e13b442e40238002016c039804d000600140058025080200342038b9d004635d46b582210266007c69b8e6127ca4f249ea82a5004e344a011c00100b60134001800500160094200800d01c2101c1f88cb1036e00ac4b789590446373c6e68cc708be1bcc5048f7909da1dfc4c78dd3032e008c3478dd68057016c039804d004a10040068407173a057400f8d37248600249f293c904424f5473082a51942009e7f1843d010e35b2012c5cf192a063c013815d02b2009404d817b009d009e2e7896f12b2088c0be8dd4804b337c674400b80e6512c0028091049a4664183833706a25112002c00300e60134002800b28964ea42b581690a1a0724012802711ae1ec41f084090bbe29cc12692168017002c010c05b0025001602d800b000a004e69f81aa800b00140268c39209a15ac28681c9001a001c3d88013026238ca002c00300e6013400085cf004200ac61c944b275241342b581690a1a07247578025004e001c46b8ea507c210242ef8067049a3a742758005013e01ec2aa9224805704440d5800a8043013402d8021005619dc33f80351a7a4f9410b8043020a29dc0639047229209342b740358ad605840e487b1205500ae026802b209a05846ab402b9a7a36d4051821680430004005805b005619fc0108b0f12de01b427a803a8057075c2e78b4900da00ec79a816b00ad00861aa81d700422dfc902828b0355008633f801d80da447401d400b809a016c000813503ee0154005862b003a355469e840114222a3c04b800d0ff6164497f401d80b6013402a8001026a002c31581f712f22ac40f18083003a36d4297879300461aec03e89fc803b078c01d8a8f02e2524a001c04d00b600041c883fb07fa000c03a94a103ee0154005862b1b6633a46aa81a113fe057c02b8946801707dc35180a080070ff4026805b0002000c2708fe3063a08e41b0800b11e64322005c1f700aa007c4b781730b5e18ac3d793488007000c1fe805b03ee007c64240038016000c864400b80e6016c9f381070f59000e02683fb07fa031c0398b9d208e14144f58cc1012200840384001806a01b400e804d00023014005898b009a016c001806116e5002e02c86c5009a01cc2de83191e81000e01d8c0b0d0e13d2000c05b006a01b402680010056000c01d84f50cf64d5a001c05b12de261c01d867f02e24472000c98f003a016401a806d009a002c5b48001162a19e4047805314ed000602d8b3900b202340008003164e0e442a984891d65002e02c835517161b145a4804121aa2eec00590b9181d00d60498bf7161e01b400e804d00b62f0402c802b0d76025404786c5006a17b42f28049232608541f5835516fe48141b5832d287635f2024c6ff00e602ac7b9806e806b2c3c1c88e8f107620d443c8e4706aa2fbc5f881d516fd00ae00e805900da01cc2de8001215a000c36283f71c36158c7a0800d1c62464c024401d97a600ac02d804d17f21544600801d17fa4eec45d8837162200d44cd8171222d00d6908803a805700ac600855917d900ae600805b009a2fe4015801d978226e403f801d18d900ae5fc80a71c3e0f141e1805f009a00ac203840107f6339c0068e17006a01ac7138bfd277619fc24488c11c660e64430949108fa40044018e051c1e08f42ca406b806a03741e283c3086e0e6440188071012205c416878917422e6424894dd097219e4035815d214500ae5fc80a71c3e01341028e31000a17c40158e32814f526c1f583e51c4e003470b8437089e2ec2051c0c701921b0a020c041169102865aa8d3c813f0bcc117871f0e92371204dcfe102f606ba04cce050d9638c2008c22f002203546e2404f83ee35540278d3c812f04d40fb81f5194e34f204ac1470cfe31e2049c04d17e500ae35d802b27f5008e01190fe81230ce419983052491014602e947304761384204400180a20002047c0e50001023665f800081134f6c0004087a63e0002040d359000101ce38d800080bb193c00040598ca60002027c073194d012e6298555189901162b1855314ee31c431c8c7e805b1cdc000402b84260c62014c535000100360008535000200a44b7895900b20174144802b0ca602041118dd11d1a08cc022802d0096013c6728d2d001a2282040c0291309017600080290ec60222015c05d0056020471680590052256486a83512332001412b82531c064a8c6e84081800238b401489590e021d8c044897102f900ae02c83050002) (q (ReplayFast.packedGroup 4 0x4c18483368013017403983eb29de0cdc2b580208007001c0148001009a01cc005805b00ba00242e1800300624f349eb4009800e00a4000804d0d82519412580088007002c00084770052001c251811d00ba0134042805b240a1acc9eb856b000640d400d8ef50c7e018c307400b808e001c0058089066600a42868020801700040028029000e481402680730c0e092430c8611081200c4034804700b637049f393d70a1a08cc784873520820c7409688411ac6002c00c8cab038203bc12d802e801700144ac803d007232bc70281451ba500260398333066a02ac7d188d6800f00a40028001008e017400480071fd2005c18293910492002c02888f480170004023805d0052001c7f48017272209241b4800900d20014026800b27524104757800d001e03ea006c00d009a06740a180110b8602041f2801d19d2381c6988e351baa38f436682b704b62be200ec21500a629ca005c001008e017401480071fd2005c9c8800900b601a400281ab27ae31ec7279545001636b200bc3730e9e092c67c938c800f00a4000805b00d200140268073018e072c0e781d311e60dac9eb81ad0c824f941848e4f2586001c728809d1f820a9c00b40098002011c0348029000a01340048ec92812511475e84b1003a031c0e788f3035a3cd487c808b1ca2) (ReplayFast.packedGroup 2 0xb403c80330052000c0028001009a07dc034805b00ba04d404b8007009e014c674815f1b65001e4b781390007016c02380070052002c00181c91fd1000e0148047000e016c000805d001630e4026904100060024039920500d20ccc18e833700ca53bc1ea8ef51f72280c83d8c7d002a183a005c07327ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38629 : (runProg 6 (evenMask 217) (s38629,get4 s38629 0) p38629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h77 h84 h90 h91 h96 h100 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s38629 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z4982 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z5642 u32 32) u96 96),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2643,(R Z7690 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3806,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u69 69),(R Z5146 u84 84),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2022 71),Z5852,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2832⟩,⟨⟨(R u1 Z398 1),(R (R Z4370 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R Z5333 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2224 108),(R Z6891 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u121 Z2962 121)⟩,⟨⟨Z589,(R (R Z4830 u32 32) u96 96),Z589,Z589⟩,⟨(R u65 Z1694 65),(R (R Z5515 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2446,Z7290,Z2446,Z2446⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z877,Z5021,Z877,Z877⟩,⟨Z1903,Z5750,Z1903,Z1903⟩,⟨Z2662,(R Z7752 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R Z294 u69 69),Z3837,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1108,(R Z5176 u84 84),Z1108,Z1108⟩,⟨(R u100 Z2068 100),(R Z6721 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2854⟩,⟨⟨Z462,(R (R Z4447 u32 32) u96 96),Z462,Z462⟩,⟨(R u91 Z1375 91),(R Z5365 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6969,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R u30 Z664 30),Z4867,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u100 Z1740 100),Z5576,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2489,Z7421,Z2489,Z2489⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z941 u27 27),(R Z5072 u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5786,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R Z2689 u36 36)⟩,⟨⟨(R u71 Z327 71),Z3885,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5198 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),Z6791,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2875⟩,⟨⟨(R Z514 u27 27),Z4734,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1447,(R Z5387 u90 90),Z1447,Z1447⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7085 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z720 7),Z4895,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R (R Z5610 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u121 Z2542 121),Z7500,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3762,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,(R Z5113 u84 84),Z989,Z989⟩,⟨(R u7 Z1986 7),Z5817,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u7 Z343 7),(R Z4170 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1198,(R (R Z5245 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2171,(R Z6841 u28 28),Z2171,Z2171⟩,(R u128 Z2921 128)⟩,⟨⟨Z573,(R Z4762 u84 84),Z573,Z573⟩,⟨Z1553,(R Z5407 u90 90),Z1553,Z1553⟩,⟨Z2412,(R Z7175 u77 77),Z2412,Z2412⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨Z780,(R Z4942 u90 90),Z780,Z780⟩,⟨Z1817,(R (R Z5626 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2596,Z7586,Z2596,Z2596⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R (R Z4986 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1867 100),(R (R Z5646 u32 32) u96 96),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2647,(R Z7696 u28 28),Z2647,Z2647⟩⟩,⟨⟨Z268,Z3822,Z268,Z268⟩,⟨Z1076,(R Z5150 u84 84),Z1076,Z1076⟩,⟨Z2044,Z5860,Z2044,Z2044⟩,Z2838⟩,⟨⟨(R u65 Z422 65),(R (R Z4427 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5342 u32 32) u90 90) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2230,Z6895,Z2230,Z2230⟩,(R u57 Z3019 57)⟩,⟨⟨Z593,(R (R Z4834 u32 32) u96 96),Z593,Z593⟩,⟨(R u65 Z1701 65),(R (R Z5519 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2451,(R (R Z7343 u28 28) u77 77),Z2451,Z2451⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z5033,Z897,Z897⟩,⟨Z1914,Z5756,Z1914,Z1914⟩,⟨Z2666,(R Z7757 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z305 7),Z3860,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5181 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u100 Z2073 100),(R Z6738 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2858⟩,⟨⟨Z477,(R (R Z4455 u32 32) u96 96),Z477,Z477⟩,⟨(R u91 Z1379 91),(R Z5373 u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2281 108),(R Z6994 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3071⟩,⟨⟨(R (R Z699 u77 77) u94 94),Z4871,(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,⟨Z1746,(R (R Z5598 u32 32) u96 96),Z1746,Z1746⟩,⟨(R u128 (R u108 Z2499 108) 128),(R Z7445 u28 28),(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z958 91),(R (R Z5080 u84 84) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1954,Z5791,Z1954,Z1954⟩,Z2694⟩,⟨⟨(R u71 Z331 71),(R Z3979 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R (R Z5222 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),Z6804,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2884⟩,⟨⟨(R u91 Z522 91),Z4743,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1484,(R Z5391 u90 90),Z1484,Z1484⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),Z7105,(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,(R u128 Z3243 128)⟩,⟨⟨(R u71 Z736 71),(R Z4904 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1788 u36 36),(R (R Z5614 u32 32) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2550 121),Z7520,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3475⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,⟨Z1044,(R (R (R Z5119 u32 32) u84 84) u96 96),Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z5835,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2758⟩,⟨⟨(R u71 Z363 71),(R (R Z4201 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1206 u32 32),Z5287,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2200,(R Z6846 u28 28),Z2200,Z2200⟩,(R Z2927 u118 118)⟩,⟨⟨Z577,(R (R Z4771 u32 32) u96 96),Z577,Z577⟩,⟨(R u91 Z1590 91),(R Z5411 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2418,Z7199,Z2418,Z2418⟩,(R u128 (R Z3315 u96 96) 128)⟩,⟨⟨Z788,(R Z4947 u90 90),Z788,Z788⟩,⟨(R u100 Z1848 100),(R (R Z5630 u32 32) u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2610 u122 122),(R Z7591 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R Z4990 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R (R Z5650 u32 32) u96 96),Z1893,Z1893⟩,⟨Z2652,(R Z7739 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z286,Z3826,Z286,Z286⟩,⟨(R u30 Z1081 30),(R Z5157 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2053 u36 36),Z5866,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2846⟩,⟨⟨Z440,(R (R Z4434 u32 32) u96 96),Z440,Z440⟩,⟨(R u30 Z1294 30),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2235,Z6900,Z2235,Z2235⟩,(R u57 Z3030 57)⟩,⟨⟨Z625,Z4853,Z625,Z625⟩,⟨Z1712,Z5544,Z1712,Z1712⟩,⟨Z2463,(R (R Z7360 u28 28) u77 77),Z2463,Z2463⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3694,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z913 u84 84),Z5044,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1922 u69 69),Z5775,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2671,(R Z7766 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z314 7),Z3866,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z5185 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2080,Z6757,Z2080,Z2080⟩,Z2863⟩,⟨⟨(R Z487 u90 90),(R (R Z4463 u32 32) u96 96),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u91 Z1387 91),(R Z5377 u90 90),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6999 u28 28),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4876,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u100 Z1752 100),(R (R Z5602 u32 32) u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2512 57),(R Z7450 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3753,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z973,(R (R Z5086 u84 84) u90 90),Z973,Z973⟩,⟨(R Z1972 u110 110),Z5800,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u100 Z2704 100)⟩,⟨⟨(R u7 Z335 7),(R (R Z4071 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R (R Z5237 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2131,Z6815,Z2131,Z2131⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u91 Z535 91),Z4748,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R (R Z1498 u77 77) u94 94) u125 125),(R Z5395 u90 90),(R (R (R Z1498 u77 77) u94 94) u125 125),(R (R (R Z1498 u77 77) u94 94) u125 125)⟩,⟨Z2401,(R Z7132 u28 28),Z2401,Z2401⟩,(R u128 Z3247 128)⟩,⟨⟨(R u71 Z749 71),(R Z4911 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1792 100),(R (R Z5618 u32 32) u96 96),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2570,(R Z7526 u28 28),Z2570,Z2570⟩,Z3500⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3786,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1053,(R (R (R Z5123 u32 32) u84 84) u96 96),Z1053,Z1053⟩,⟨(R u71 Z2007 71),Z5842,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5292,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2212 u44 44),Z6883,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u108 Z581 108),(R Z4791 u90 90),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u91 Z1598 91),(R Z5415 u90 90),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2428,Z7224,Z2428,Z2428⟩,Z3321⟩,⟨⟨Z802,(R (R Z4966 u32 32) u96 96),Z802,Z802⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5634 u32 32) u96 96),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2619,(R Z7596 u28 28),Z2619,Z2619⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,Z5015,Z859,Z859⟩,⟨Z1898,Z5715,Z1898,Z1898⟩,⟨Z2658,(R Z7746 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z290,Z3830,Z290,Z290⟩,⟨Z1088,(R Z5164 u84 84),Z1088,Z1088⟩,⟨Z2059,Z5872,Z2059,Z2059⟩,Z2850⟩,⟨⟨Z454,(R (R Z4442 u32 32) u96 96),Z454,Z454⟩,⟨(R u91 Z1370 91),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u108 Z2271 108),(R Z6926 u77 77),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u30 Z655 30),Z4860,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1735 u36 36),Z5552,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u108 Z2485 108),Z7412,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R (R (R Z5060 u32 32) u84 84) u96 96),Z917,Z917⟩,⟨Z1928,Z5780,Z1928,Z1928⟩,⟨Z2679,Z7841,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z319 71),Z3881,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z5190 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z6780,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2869⟩,⟨⟨(R Z491 u90 90),Z4570,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1391 91),(R Z5381 u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2295,Z7050,Z2295,Z2295⟩,(R u108 Z3117 108)⟩,⟨⟨(R u7 Z713 7),Z4883,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,(R (R Z5606 u32 32) u96 96),Z1756,Z1756⟩,⟨(R u57 Z2522 57),Z7486,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,(R Z5108 u84 84),Z980,Z980⟩,⟨(R (R Z1976 u110 110) u118 118),Z5812,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2735⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4139 u32 32) u84 84) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R (R Z5241 u32 32) u96 96),Z1182,Z1182⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6829 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z2911⟩,⟨⟨Z547,(R (R (R Z4755 u32 32) u84 84) u96 96),Z547,Z547⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5401 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2407,Z7155,Z2407,Z2407⟩,Z3257⟩,⟨⟨Z771,(R (R Z4924 u32 32) u96 96),Z771,Z771⟩,⟨(R u100 Z1797 100),(R (R Z5622 u32 32) u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7547,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3506⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3800,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1060,(R Z5138 u84 84),Z1060,Z1060⟩,⟨(R u71 Z2016 71),Z5847,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2826⟩,⟨⟨Z386,(R Z4294 u90 90),Z386,Z386⟩,⟨(R (R Z1233 u84 84) u96 96),Z5304,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u108 Z2220 108),Z6887,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u108 Z585 108),(R Z4798 u90 90),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u1 Z1666 1),(R (R Z5511 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2439,(R Z7254 u28 28),Z2439,Z2439⟩,Z3335⟩,⟨⟨(R Z808 u96 96),Z4977,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1856 100),(R (R Z5638 u32 32) u96 96),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2634,(R Z7650 u28 28),Z2634,Z2634⟩,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R Z4983 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R Z5643 u32 32) u96 96),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2644,(R Z7692 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3808,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1073 u69 69),(R Z5147 u84 84),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2023 71),Z5854,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2833⟩,⟨⟨(R u1 Z404 1),(R (R Z4371 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1256 u27 27),(R Z5337 u90 90),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u108 Z2225 108),Z6892,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u108 Z590 108),(R (R Z4831 u32 32) u96 96),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u65 Z1695 65),(R (R Z5516 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2448,(R Z7294 u77 77),Z2448,Z2448⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z879,Z5022,Z879,Z879⟩,⟨Z1905,Z5752,Z1905,Z1905⟩,⟨Z2663,(R Z7753 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R Z295 u69 69),Z3854,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1114,(R Z5177 u84 84),Z1114,Z1114⟩,⟨(R u100 Z2069 100),Z6729,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2855⟩,⟨⟨Z467,(R (R Z4450 u32 32) u96 96),Z467,Z467⟩,⟨(R u91 Z1376 91),(R Z5366 u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6972 u28 28),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u30 Z666 30),Z4868,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u100 Z1741 100),Z5580,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u128 Z2490 128),(R Z7424 u28 28),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z942 u27 27),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5787,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R Z2691 u36 36)⟩,⟨⟨(R u71 Z328 71),(R Z3903 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z5201 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z6793,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2876⟩,⟨⟨Z515,(R (R Z4738 u32 32) u96 96),Z515,Z515⟩,⟨(R u30 Z1449 30),(R Z5388 u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7096,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z722 7),Z4899,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1779,(R (R Z5611 u32 32) u96 96),Z1779,Z1779⟩,⟨(R u121 Z2544 121),(R Z7502 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R (R (R Z5116 u32 32) u84 84) u96 96),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z5818,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u7 Z344 7),(R Z4173 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1201,(R (R Z5246 u32 32) u96 96),Z1201,Z1201⟩,⟨(R u108 Z2177 108),(R Z6842 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u128 Z2922 128)⟩,⟨⟨Z574,(R Z4766 u84 84),Z574,Z574⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5408 u90 90),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2413,(R (R Z7178 u28 28) u77 77),Z2413,Z2413⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R Z782 u32 32),(R Z4944 u90 90),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1845 100),(R (R Z5627 u32 32) u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2602,(R Z7588 u28 28),Z2602,Z2602⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R Z4987 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R (R Z5647 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2648,Z7732,Z2648,Z2648⟩⟩,⟨⟨Z269,Z3823,Z269,Z269⟩,⟨Z1077,(R Z5153 u84 84),Z1077,Z1077⟩,⟨Z2045,Z5861,Z2045,Z2045⟩,Z2840⟩,⟨⟨(R u65 Z427 65),(R (R Z4429 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,Z6896,Z2232,Z2232⟩,(R u57 Z3020 57)⟩,⟨⟨Z620,(R (R Z4835 u32 32) u96 96),Z620,Z620⟩,⟨(R u65 Z1703 65),(R (R Z5520 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2452,(R (R Z7354 u28 28) u77 77),Z2452,Z2452⟩,Z3372⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3690,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z909,Z5035,Z909,Z909⟩,⟨(R Z1919 u69 69),Z5761,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2667,(R Z7760 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z306 7),Z3861,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5182 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u100 Z2074 100),Z6745,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z2859⟩,⟨⟨Z479,(R (R Z4458 u32 32) u96 96),Z479,Z479⟩,⟨(R u91 Z1381 91),(R Z5374 u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6995 u28 28),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),Z4873,(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R u100 Z1749 100),(R (R Z5599 u32 32) u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u128 Z2500 128),(R Z7446 u28 28),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z961 91),(R (R Z5081 u84 84) u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1957,Z5794,Z1957,Z1957⟩,(R u100 Z2695 100)⟩,⟨⟨(R u71 Z332 71),(R (R Z3998 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z5231,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),Z6805,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2885⟩,⟨⟨(R u91 Z525 91),Z4744,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5392 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2345 u77 77) u110 110) u125 125),(R Z7108 u28 28),(R (R (R Z2345 u77 77) u110 110) u125 125),(R (R (R Z2345 u77 77) u110 110) u125 125)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u71 Z739 71),(R (R Z4905 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1789 u36 36),(R (R Z5615 u32 32) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2551 121),Z7521,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3489⟩⟩,⟨⟨⟨Z158,Z3780,Z158,Z158⟩,⟨Z1046,(R (R (R Z5120 u32 32) u84 84) u96 96),Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z5837,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2761⟩,⟨⟨(R u71 Z364 71),(R (R Z4203 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1207 u32 32),Z5288,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2206,(R Z6847 u28 28),Z2206,Z2206⟩,(R u57 Z2939 57)⟩,⟨⟨Z578,Z4774,Z578,Z578⟩,⟨(R u91 Z1591 91),(R Z5412 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2423,(R Z7205 u28 28),Z2423,Z2423⟩,Z3317⟩,⟨⟨Z795,(R Z4949 u90 90),Z795,Z795⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R Z5631 u32 32) u96 96),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7592 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z5008,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,(R (R Z5651 u32 32) u96 96),Z1894,Z1894⟩,⟨Z2655,(R Z7742 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z287,Z3827,Z287,Z287⟩,⟨Z1082,(R Z5161 u84 84),Z1082,Z1082⟩,⟨(R Z2055 u36 36),Z5868,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2847⟩,⟨⟨Z443,(R (R Z4437 u32 32) u96 96),Z443,Z443⟩,⟨(R u30 Z1305 30),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2241,(R Z6907 u28 28),Z2241,Z2241⟩,(R u57 Z3032 57)⟩,⟨⟨Z652,Z4854,Z652,Z652⟩,⟨Z1729,Z5548,Z1729,Z1729⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7398,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5051,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1923 u69 69),Z5777,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2673,(R Z7767 u28 28),Z2673,Z2673⟩⟩,⟨⟨(R u7 Z315 7),Z3868,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R Z5187 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z6761,Z2083,Z2083⟩,Z2864⟩,⟨⟨Z488,(R (R Z4466 u32 32) u96 96),Z488,Z488⟩,⟨(R u91 Z1388 91),(R Z5378 u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z7017,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,(R u128 (R u108 Z3103 108) 128)⟩,⟨⟨Z705,Z4880,Z705,Z705⟩,⟨(R u100 Z1753 100),(R (R Z5603 u32 32) u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2515 57),(R Z7451 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z974,(R (R Z5087 u84 84) u90 90),Z974,Z974⟩,⟨(R Z1973 u118 118),Z5806,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u100 Z2706 100)⟩,⟨⟨(R u7 Z336 7),(R (R Z4125 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R (R Z5238 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z6816,Z2136,Z2136⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u91 Z538 91),Z4750,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R Z1499 u77 77) u125 125),(R Z5396 u90 90),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨Z2402,(R Z7134 u28 28),Z2402,Z2402⟩,Z3254⟩,⟨⟨(R u71 Z751 71),(R Z4917 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1793 100),(R (R Z5619 u32 32) u96 96),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2576,(R Z7528 u28 28),Z2576,Z2576⟩,Z3501⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3787,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1054,(R (R (R Z5124 u32 32) u84 84) u96 96),Z1054,Z1054⟩,⟨(R u71 Z2010 71),Z5843,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u71 Z368 71),(R Z4270 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5293,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2213 u44 44),Z6884,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u108 Z582 108),(R Z4793 u90 90),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1603 u96 96),(R Z5416 u90 90),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2429,(R Z7238 u28 28),Z2429,Z2429⟩,Z3322⟩,⟨⟨(R Z805 u96 96),Z4969,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5635 u32 32) u96 96),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2620,Z7632,Z2620,Z2620⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,Z5016,Z864,Z864⟩,⟨Z1899,Z5723,Z1899,Z1899⟩,⟨Z2659,(R Z7747 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z291,Z3831,Z291,Z291⟩,⟨(R u30 Z1090 30),(R Z5170 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u100 Z2061 100),Z6713,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2851⟩,⟨⟨Z456,(R (R Z4443 u32 32) u96 96),Z456,Z456⟩,⟨(R u91 Z1372 91),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u108 Z2272 108),(R Z6936 u28 28),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨Z657,Z4862,Z657,Z657⟩,⟨(R Z1736 u36 36),Z5559,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u128 (R u108 Z2486 108) 128),(R Z7413 u28 28),(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,(R Z5066 u84 84),Z924,Z924⟩,⟨Z1931,Z5782,Z1931,Z1931⟩,⟨Z2681,Z7847,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z320 71),Z3882,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z5191 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2099 57),Z6782,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z2872⟩,⟨⟨(R Z492 u90 90),Z4607,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u91 Z1392 91),(R Z5382 u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2310,(R (R Z7058 u28 28) u77 77),Z2310,Z2310⟩,Z3211⟩,⟨⟨(R u7 Z714 7),Z4888,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,(R (R Z5607 u32 32) u96 96),Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z7490,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R Z5109 u84 84),Z982,Z982⟩,⟨Z1977,Z5814,Z1977,Z1977⟩,Z2738⟩,⟨⟨(R u7 Z340 7),(R Z4145 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1183,(R (R Z5242 u32 32) u96 96),Z1183,Z1183⟩,⟨(R (R Z2161 u46 46) u58 58),Z6837,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u128 Z2912 128)⟩,⟨⟨Z548,(R Z4758 u84 84),Z548,Z548⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5402 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2408,Z7158,Z2408,Z2408⟩,(R Z3263 u125 125)⟩,⟨⟨Z773,Z4927,Z773,Z773⟩,⟨(R u100 Z1799 100),(R (R Z5623 u32 32) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7566,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3517⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3801,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1064,(R Z5140 u84 84),Z1064,Z1064⟩,⟨(R u71 Z2018 71),Z5848,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2827⟩,⟨⟨Z387,(R Z4298 u90 90),Z387,Z387⟩,⟨(R (R Z1234 u84 84) u96 96),Z5309,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u108 Z2221 108),Z6888,(R u108 Z2221 108),(R u108 Z2221 108)⟩,(R u121 Z2956 121)⟩,⟨⟨Z586,(R (R Z4813 u32 32) u96 96),Z586,Z586⟩,⟨(R u1 Z1672 1),(R (R Z5512 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2440,(R Z7255 u28 28),Z2440,Z2440⟩,Z3337⟩,⟨⟨(R Z809 u96 96),Z4978,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5639 u32 32) u96 96),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2635,(R Z7651 u28 28),Z2635,Z2635⟩,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R (R Z4984 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1863 100),(R (R Z5644 u32 32) u96 96),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2645,(R Z7694 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3818,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1074 u69 69),(R Z5148 u84 84),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2024,Z5855,Z2024,Z2024⟩,Z2834⟩,⟨⟨(R u65 Z415 65),(R (R Z4425 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5339 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2226,Z6893,Z2226,Z2226⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u108 Z591 108),(R (R Z4832 u32 32) u96 96),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u65 Z1698 65),(R (R Z5517 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2449,(R (R Z7297 u28 28) u77 77),Z2449,Z2449⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z5028,Z882,Z882⟩,⟨Z1908,Z5753,Z1908,Z1908⟩,⟨Z2664,(R Z7754 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R Z296 u69 69),Z3858,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1123 u94 94),(R Z5178 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2070,Z6735,Z2070,Z2070⟩,Z2856⟩,⟨⟨Z470,(R (R Z4451 u32 32) u96 96),Z470,Z470⟩,⟨(R u91 Z1377 91),(R Z5371 u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u108 Z2278 108),Z6990,(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u30 Z669 30),Z4869,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1743,Z5583,Z1743,Z1743⟩,⟨(R u128 (R u108 Z2497 108) 128),(R Z7434 u28 28),(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z943 u27 27),(R (R Z5077 u84 84) u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5788,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R Z2692 u36 36)⟩,⟨⟨(R u71 Z329 71),(R (R Z3923 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R Z5204 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),Z6795,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2877⟩,⟨⟨(R Z518 u27 27),Z4741,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1458,(R Z5389 u90 90),Z1458,Z1458⟩,⟨Z2332,(R Z7097 u28 28),Z2332,Z2332⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4901,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1782,(R (R Z5612 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u121 Z2547 121),(R Z7512 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R (R (R Z5117 u32 32) u84 84) u96 96),Z1032,Z1032⟩,⟨(R u7 Z1990 7),Z5821,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2745 u61 61)⟩,⟨⟨(R u71 Z361 71),(R Z4179 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u32 32),Z5260,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6843 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z2923⟩,⟨⟨Z575,(R Z4767 u84 84),Z575,Z575⟩,⟨(R (R Z1578 u27 27) u32 32),(R Z5409 u90 90),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2415,Z7189,Z2415,Z2415⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R Z783 u32 32),(R Z4945 u90 90),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5628 u32 32) u96 96),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7589 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R (R Z4988 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R (R Z5648 u32 32) u96 96),Z1879,Z1879⟩,⟨Z2649,(R Z7736 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z270,Z3824,Z270,Z270⟩,⟨(R u30 Z1078 30),(R Z5155 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2050,Z5864,Z2050,Z2050⟩,Z2842⟩,⟨⟨(R u65 Z428 65),(R (R Z4430 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,Z6898,Z2233,Z2233⟩,(R u57 Z3021 57)⟩,⟨⟨Z621,(R (R Z4836 u32 32) u96 96),Z621,Z621⟩,⟨(R u65 Z1704 65),Z5532,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2453,(R (R Z7357 u28 28) u77 77),Z2453,Z2453⟩,Z3373⟩⟩,⟨⟨⟨Z35,Z3691,Z35,Z35⟩,⟨(R (R Z911 u84 84) u90 90),Z5038,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u69 69),Z5767,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2668,(R Z7761 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z309 7),Z3862,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5183 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u100 Z2075 100),Z6746,(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z2860⟩,⟨⟨Z481,(R (R Z4459 u32 32) u96 96),Z481,Z481⟩,⟨(R u91 Z1384 91),(R Z5375 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6996 u28 28),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z4874,(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨(R u100 Z1750 100),(R (R Z5600 u32 32) u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2507,(R Z7447 u28 28),Z2507,Z2507⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R (R Z5082 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1963,Z5796,Z1963,Z1963⟩,(R u100 Z2698 100)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4049 u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1167 71),Z5234,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6807,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2888⟩,⟨⟨(R u91 Z529 91),Z4745,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R (R Z1496 u77 77) u94 94) u125 125),(R Z5393 u90 90),(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R (R Z1496 u77 77) u94 94) u125 125)⟩,⟨(R (R (R Z2346 u77 77) u110 110) u125 125),(R Z7118 u28 28),(R (R (R Z2346 u77 77) u110 110) u125 125),(R (R (R Z2346 u77 77) u110 110) u125 125)⟩,(R u128 Z3245 128)⟩,⟨⟨(R u71 Z740 71),(R Z4907 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1790 u36 36),(R (R Z5616 u32 32) u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2556,(R Z7523 u28 28),Z2556,Z2556⟩,Z3491⟩⟩,⟨⟨⟨Z162,Z3782,Z162,Z162⟩,⟨Z1049,(R (R (R Z5121 u32 32) u84 84) u96 96),Z1049,Z1049⟩,⟨(R u7 Z1996 7),Z5840,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2764⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4261 u32 32) u90 90) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1212,Z5289,Z1212,Z1212⟩,⟨Z2207,Z6866,Z2207,Z2207⟩,(R u57 Z2940 57)⟩,⟨⟨(R u108 Z579 108),Z4778,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u91 Z1592 91),(R Z5413 u90 90),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2425,Z7210,Z2425,Z2425⟩,Z3318⟩,⟨⟨Z797,(R Z4950 u90 90),Z797,Z797⟩,⟨(R u100 Z1850 100),(R (R Z5632 u32 32) u96 96),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7594 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z5012,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,(R (R Z5652 u32 32) u96 96),Z1895,Z1895⟩,⟨Z2656,(R Z7743 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z288,Z3828,Z288,Z288⟩,⟨(R u30 Z1084 30),(R Z5162 u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2056 u36 36),Z5869,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2848⟩,⟨⟨Z452,(R (R Z4438 u32 32) u96 96),Z452,Z452⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5348 u32 32) u90 90) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2269 108),(R Z6920 u77 77),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z3045 121)⟩,⟨⟨Z653,Z4856,Z653,Z653⟩,⟨Z1731,Z5550,Z1731,Z1731⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7400,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z915 u90 90),Z5056,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,Z5778,Z1924,Z1924⟩,⟨Z2675,(R Z7768 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z316 7),Z3875,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R Z5188 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R (R Z6769 u28 28) u77 77),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2865⟩,⟨⟨(R Z489 u90 90),(R (R Z4467 u32 32) u96 96),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u91 Z1389 91),(R Z5379 u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z7034,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u128 (R u108 Z3114 108) 128)⟩,⟨⟨(R u7 Z707 7),Z4881,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1754 100),(R (R Z5604 u32 32) u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2516 57),(R Z7452 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3441⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,⟨Z976,(R (R (R Z5102 u32 32) u84 84) u96 96),Z976,Z976⟩,⟨(R (R Z1974 u110 110) u118 118),Z5809,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R Z2714 u84 84)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4137 u32 32) u84 84) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R (R Z5239 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2145,Z6817,Z2145,Z2145⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z541,(R Z4751 u84 84),Z541,Z541⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5397 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2404,(R Z7135 u28 28),Z2404,Z2404⟩,Z3255⟩,⟨⟨(R Z754 u77 77),(R Z4920 u84 84),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u100 Z1794 100),(R (R Z5620 u32 32) u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7529 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3503⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3789,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1056,(R (R (R Z5125 u32 32) u84 84) u96 96),Z1056,Z1056⟩,⟨(R u71 Z2012 71),Z5844,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u71 Z369 71),(R Z4282 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1231 u84 84),Z5300,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u108 Z2217 108),(R Z6885 u77 77),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z583,(R Z4794 u90 90),Z583,Z583⟩,⟨Z1659,(R Z5417 u90 90),Z1659,Z1659⟩,⟨Z2431,(R Z7249 u28 28),Z2431,Z2431⟩,Z3326⟩,⟨⟨Z806,Z4972,Z806,Z806⟩,⟨(R u100 Z1854 100),(R (R Z5636 u32 32) u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2623,(R Z7633 u28 28),Z2623,Z2623⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z5018,Z873,Z873⟩,⟨Z1900,Z5736,Z1900,Z1900⟩,⟨Z2660,(R Z7749 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z292,Z3833,Z292,Z292⟩,⟨Z1103,(R Z5172 u84 84),Z1103,Z1103⟩,⟨(R u100 Z2062 100),Z6718,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2852⟩,⟨⟨Z459,(R (R Z4445 u32 32) u96 96),Z459,Z459⟩,⟨(R u91 Z1373 91),(R Z5363 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6960,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u30 Z658 30),Z4863,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1738 u36 36),Z5563,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u108 Z2487 108),Z7418,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z938 u27 27),(R Z5067 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1937,Z5783,Z1937,Z1937⟩,⟨Z2684,Z7852,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z321 71),Z3883,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z5192 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2102 57),(R Z6783 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z2873⟩,⟨⟨Z493,Z4630,Z493,Z493⟩,⟨(R u91 Z1393 91),(R Z5383 u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7072 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3231⟩,⟨⟨(R u7 Z716 7),Z4889,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R (R Z5608 u32 32) u96 96),Z1758,Z1758⟩,⟨(R u121 Z2538 121),(R Z7491 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3447⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,(R Z5111 u84 84),Z983,Z983⟩,⟨(R u7 Z1981 7),Z5815,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u7 Z341 7),(R Z4149 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1189,(R (R Z5243 u32 32) u96 96),Z1189,Z1189⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6838,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u128 Z2913 128)⟩,⟨⟨Z551,(R Z4759 u84 84),Z551,Z551⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5405 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2409,Z7160,Z2409,Z2409⟩,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨Z776,Z4936,Z776,Z776⟩,⟨Z1805,(R (R Z5624 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2589,(R Z7568 u28 28),Z2589,Z2589⟩,Z3519⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3803,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1067,(R Z5143 u84 84),Z1067,Z1067⟩,⟨(R u71 Z2019 71),Z5849,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2828⟩,⟨⟨(R u1 Z389 1),(R Z4310 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z5310,Z1235,Z1235⟩,⟨(R u108 Z2222 108),Z6889,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u108 Z587 108),Z4821,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u65 Z1689 65),(R (R Z5513 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2441,(R Z7256 u28 28),Z2441,Z2441⟩,Z3341⟩,⟨⟨(R Z810 u96 96),(R (R Z4980 u32 32) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5640 u32 32) u96 96),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2640,Z7685,Z2640,Z2640⟩,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R Z4985 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5645 u32 32) u96 96),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2646,(R Z7695 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z247,Z3821,Z247,Z247⟩,⟨(R Z1075 u69 69),(R Z5149 u84 84),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2030,Z5859,Z2030,Z2030⟩,Z2836⟩,⟨⟨(R u65 Z421 65),(R (R Z4426 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2228,Z6894,Z2228,Z2228⟩,Z3018⟩,⟨⟨(R u108 Z592 108),(R (R Z4833 u32 32) u96 96),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u65 Z1700 65),(R (R Z5518 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2450,(R (R Z7322 u28 28) u77 77),Z2450,Z2450⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z887,Z5029,Z887,Z887⟩,⟨Z1911,Z5754,Z1911,Z1911⟩,⟨Z2665,(R Z7756 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),Z3859,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5180 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2072,Z6737,Z2072,Z2072⟩,Z2857⟩,⟨⟨Z473,(R (R Z4454 u32 32) u96 96),Z473,Z473⟩,⟨(R u91 Z1378 91),(R Z5372 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z6993 u28 28),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨Z689,Z4870,Z689,Z689⟩,⟨Z1744,Z5585,Z1744,Z1744⟩,⟨(R u108 Z2498 108),Z7442,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z954 91),(R (R Z5078 u84 84) u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1951,Z5790,Z1951,Z1951⟩,Z2693⟩,⟨⟨(R u71 Z330 71),(R Z3978 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R Z5207 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),(R Z6796 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2878⟩,⟨⟨(R Z519 u27 27),Z4742,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1461,(R Z5390 u90 90),Z1461,Z1461⟩,⟨(R (R Z2342 u110 110) u125 125),Z7104,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u7 Z725 7),Z4902,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1787 u36 36),(R (R Z5613 u32 32) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2548 121),Z7515,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1034,(R (R (R Z5118 u32 32) u84 84) u96 96),Z1034,Z1034⟩,⟨(R u7 Z1992 7),Z5827,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2757⟩,⟨⟨(R u71 Z362 71),(R Z4185 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1205,Z5277,Z1205,Z1205⟩,⟨Z2189,(R Z6845 u28 28),Z2189,Z2189⟩,(R u128 Z2924 128)⟩,⟨⟨(R u108 Z576 108),(R Z4768 u90 90),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1579 u27 27),(R Z5410 u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2417,(R Z7192 u28 28),Z2417,Z2417⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z785,(R Z4946 u90 90),Z785,Z785⟩,⟨(R u100 Z1847 100),(R (R Z5629 u32 32) u96 96),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7590 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z4989 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,(R (R Z5649 u32 32) u96 96),Z1885,Z1885⟩,⟨Z2651,(R Z7738 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z271,Z3825,Z271,Z271⟩,⟨Z1079,(R Z5156 u84 84),Z1079,Z1079⟩,⟨(R Z2052 u36 36),Z5865,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2843⟩,⟨⟨(R Z436 u77 77),(R (R Z4431 u32 32) u96 96),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u30 Z1293 30),(R (R (R Z5345 u32 32) u90 90) u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2234,Z6899,Z2234,Z2234⟩,(R u57 Z3029 57)⟩,⟨⟨Z623,(R (R Z4837 u32 32) u96 96),Z623,Z623⟩,⟨Z1706,Z5534,Z1706,Z1706⟩,⟨Z2454,(R (R Z7359 u28 28) u77 77),Z2454,Z2454⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3692,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5041,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1921 u69 69),Z5769,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2670,(R Z7762 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z312 7),Z3863,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1129,(R Z5184 u84 84),Z1129,Z1129⟩,⟨Z2076,(R Z6754 u28 28),Z2076,Z2076⟩,Z2862⟩,⟨⟨Z484,(R (R Z4462 u32 32) u96 96),Z484,Z484⟩,⟨(R u91 Z1386 91),(R Z5376 u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u108 Z2284 108),(R Z6998 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),Z4875,(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨(R u100 Z1751 100),(R (R Z5601 u32 32) u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2509 57),(R Z7448 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3750,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,(R (R Z5085 u84 84) u90 90),Z971,Z971⟩,⟨(R (R Z1971 u110 110) u118 118),Z5797,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u100 Z2700 100)⟩,⟨⟨Z334,(R (R Z4070 u32 32) u96 96),Z334,Z334⟩,⟨(R u71 Z1169 71),(R (R Z5236 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),(R Z6808 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2897⟩,⟨⟨(R u91 Z531 91),Z4746,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R (R Z1497 u77 77) u94 94) u125 125),(R Z5394 u90 90),(R (R (R Z1497 u77 77) u94 94) u125 125),(R (R (R Z1497 u77 77) u94 94) u125 125)⟩,⟨(R (R Z2347 u77 77) u125 125),Z7126,(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,(R (R Z5617 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2560,(R Z7524 u28 28),Z2560,Z2560⟩,Z3498⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3784,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1051,(R (R (R Z5122 u32 32) u84 84) u96 96),Z1051,Z1051⟩,⟨(R u7 Z1997 7),Z5841,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1224,Z5290,Z1224,Z1224⟩,⟨(R Z2210 u44 44),Z6882,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u57 Z2941 57)⟩,⟨⟨Z580,(R (R (R Z4786 u32 32) u90 90) u96 96),Z580,Z580⟩,⟨(R u91 Z1597 91),(R Z5414 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2426,(R Z7217 u28 28),Z2426,Z2426⟩,Z3319⟩,⟨⟨Z799,(R Z4951 u90 90),Z799,Z799⟩,⟨(R u100 Z1851 100),(R (R Z5633 u32 32) u96 96),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2613,(R Z7595 u28 28),Z2613,Z2613⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z5013,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z5711,Z1897,Z1897⟩,⟨Z2657,(R Z7745 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z289,Z3829,Z289,Z289⟩,⟨(R u30 Z1087 30),(R Z5163 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u100 Z2057 100),Z5871,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2849⟩,⟨⟨Z453,(R (R Z4439 u32 32) u96 96),Z453,Z453⟩,⟨(R u91 Z1369 91),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R Z6922 u28 28) u77 77),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R u121 Z3046 121)⟩,⟨⟨Z654,Z4857,Z654,Z654⟩,⟨(R Z1734 u36 36),Z5551,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7401 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5059 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1925,Z5779,Z1925,Z1925⟩,⟨Z2677,Z7840,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z317 7),Z3880,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5189 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z6779,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2866⟩,⟨⟨(R Z490 u90 90),Z4566,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u91 Z1390 91),(R Z5380 u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2291 108),(R Z7043 u28 28),(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R u128 (R u108 Z3116 108) 128)⟩,⟨⟨(R u7 Z710 7),Z4882,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,(R (R Z5605 u32 32) u96 96),Z1755,Z1755⟩,⟨(R u57 Z2518 57),Z7471,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3443⟩⟩,⟨⟨⟨Z88,Z3757,Z88,Z88⟩,⟨Z977,(R Z5105 u84 84),Z977,Z977⟩,⟨(R (R Z1975 u110 110) u118 118),Z5810,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2719⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4138 u32 32) u84 84) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R (R Z5240 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6819 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u128 Z2909 128)⟩,⟨⟨Z546,(R (R Z4752 u84 84) u90 90),Z546,Z546⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5399 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2405,(R Z7136 u28 28),Z2405,Z2405⟩,Z3256⟩,⟨⟨Z758,(R Z4921 u90 90),Z758,Z758⟩,⟨(R u100 Z1796 100),(R (R Z5621 u32 32) u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7530 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3505⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3799,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1058,(R (R (R Z5126 u32 32) u84 84) u96 96),Z1058,Z1058⟩,⟨(R u71 Z2013 71),Z5846,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2825⟩,⟨⟨(R u71 Z370 71),(R Z4286 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1232 u96 96),Z5302,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u108 Z2219 108),Z6886,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z584,(R Z4796 u90 90),Z584,Z584⟩,⟨(R u1 Z1663 1),(R (R Z5510 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2438,(R Z7252 u28 28),Z2438,Z2438⟩,Z3328⟩,⟨⟨(R Z807 u96 96),Z4976,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z5637 u32 32) u96 96),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2632,(R Z7645 u28 28),Z2632,Z2632⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z5020,Z875,Z875⟩,⟨Z1902,Z5742,Z1902,Z1902⟩,⟨Z2661,(R Z7751 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z293,Z3835,Z293,Z293⟩,⟨Z1105,(R Z5174 u84 84),Z1105,Z1105⟩,⟨(R u100 Z2067 100),Z6720,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2853⟩,⟨⟨Z461,(R (R Z4446 u32 32) u96 96),Z461,Z461⟩,⟨(R u91 Z1374 91),(R Z5364 u90 90),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u108 Z2275 108),(R Z6961 u28 28),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z3056 121)⟩,⟨⟨Z663,Z4865,Z663,Z663⟩,⟨(R u100 Z1739 100),Z5567,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u128 Z2488 128),Z7420,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z940,(R Z5071 u84 84),Z940,Z940⟩,⟨(R (R Z1945 u46 46) u54 54),Z5785,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z2687 u36 36)⟩,⟨⟨(R u71 Z322 71),Z3884,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),Z6790,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2874⟩,⟨⟨Z500,Z4635,Z500,Z500⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5385 u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7079,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z719 7),Z4891,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1763,(R (R Z5609 u32 32) u96 96),Z1763,Z1763⟩,⟨(R u121 Z2541 121),Z7499,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3761,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R Z5112 u84 84),Z986,Z986⟩,⟨(R u7 Z1984 7),Z5816,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u7 Z342 7),(R Z4150 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1195,(R (R Z5244 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u108 Z2166 108),(R Z6840 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z2914⟩,⟨⟨Z557,(R Z4760 u84 84),Z557,Z557⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5406 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2411,Z7170,Z2411,Z2411⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4939 u32 32) u90 90) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1808,(R (R Z5625 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2590,(R Z7578 u28 28),Z2590,Z2590⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3805,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1070 u69 69),(R Z5144 u84 84),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2021 71),Z5851,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2830⟩,⟨⟨(R u1 Z392 1),(R (R Z4369 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2223 108),Z6890,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u108 Z588 108),(R (R Z4829 u32 32) u96 96),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u65 Z1692 65),(R (R Z5514 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2443,Z7275,Z2443,Z2443⟩,Z3351⟩,⟨⟨Z811,(R (R Z4981 u32 32) u96 96),Z811,Z811⟩,⟨(R u100 Z1860 100),(R (R Z5641 u32 32) u96 96),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2642,(R Z7688 u28 28),Z2642,Z2642⟩,Z3611⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38629 ok38629)
