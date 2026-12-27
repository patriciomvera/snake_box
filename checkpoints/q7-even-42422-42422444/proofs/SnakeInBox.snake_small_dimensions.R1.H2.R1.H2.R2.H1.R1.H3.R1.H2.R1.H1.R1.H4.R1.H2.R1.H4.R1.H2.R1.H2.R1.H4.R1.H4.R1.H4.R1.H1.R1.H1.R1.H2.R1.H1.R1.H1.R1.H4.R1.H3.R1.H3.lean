import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s34681 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539325) (lf 972878685991010346) (lf 90117)) (node (lf 15369347237) (lf 7822284264148849655836) (lf 15369347237) (lf 15369347237)) (node (lf 129207314784459) (lf 8486529200181396406336) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781927) (lf 1130512370872401982) (lf 16577781927) (lf 16577781927))) (node (node (lf 106507) (lf 963880280480464968) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 954857684640153644) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 9150639015030982262860) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 765686706665242632) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 1008892084880637976) (lf 12013723795) (lf 12013723795)) (node (lf 4362575917) (lf 954863182198292534) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769369) (lf 128658162139236) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522841) (lf 828747003898052630) (lf 3522841) (lf 3522841))) (node (node (lf 2214846487) (lf 1053958868151468056) (lf 2214846487) (lf 2214846487)) (node (lf 125907840344261) (lf 13422362682) (lf 125907840344261) (lf 125907840344261)) (node (lf 105784551419033653416149022) (lf 1130507970409906202) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490125) (lf 7969741125347505913888) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597575) (lf 819740903416971292) (lf 909835981346619440) (lf 1597575)) (node (lf 3288653861) (lf 7896125283639350624284) (lf 3288653861) (lf 3288653861)) (node (lf 112713566560397) (lf 8412670170690432434248) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030211084363) (lf 138003205701720) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 112710479126669) (lf 963886877818667092) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466531) (lf 8633941012189639344172) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 9150611997831264501844) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905708208312) (lf 101164197462024) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 118209782145171) (lf 1035922479140667416) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565935550638) (lf 7822338321638029361206) (lf 105565935550638) (lf 105565935550638)) (node (lf 1117015867454570708) (lf 1130494775062216712) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309863) (lf 7969741119849947774998) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 1053965465221333016) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 1026940568519524410) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401457348696) (lf 1130522264463933472) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440987) (lf 828753601907441700) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122437) (lf 900814492802809900) (lf 999917876880851032) (lf 1122437)) (node (lf 129204361732267) (lf 8412679153700431380508) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893198023) (lf 125357748158536) (lf 13893198023) (lf 13893198023)) (node (lf 7315497005) (lf 7969669054559328321544) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302667) (lf 14362402902) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578646) (lf 9150503889449974857772) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804250415255) (lf 9150611998930776129622) (lf 135804250415255) (lf 135804250415255)) (node (lf 3187075) (lf 6124994649384040972300) (lf 3187075) (lf 3187075))) (node (node (lf 32437539397651) (lf 475160) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953567392) (lf 8486466144289054965814) (lf 12953567392) (lf 12953567392)) (node (lf 9224371956933029675210) (lf 1130494775330652172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522871) (lf 828750302701420570) (lf 3522871) (lf 3522871))) (node (node (lf 123708011454623) (lf 7895981168451274506268) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933166948361) (lf 7822320312737077985344) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778806339) (lf 1130511269750145062) (lf 6778806339) (lf 6778806339)) (node (lf 3457381) (lf 7453340379872779288612) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 981884783653765174) (lf 972888577569128522) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 8634112140179386712092) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1008919579920498832) (lf 8412697194487219961932) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2023603) (lf 6125057697579801018376) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 15436144742) (lf 3288604689) (lf 3288604689)) (node (lf 9076653868811560468630) (lf 9150566939844758159404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 9150621008329054142554) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 7969732107153134878732) (lf 3195149) (lf 3195149))) (node (node (lf 33537051025421) (lf 1035937872303685656) (lf 33537051025421) (lf 33537051025421)) (node (lf 14161633475) (lf 128655075131446) (lf 14161633475) (lf 14161633475)) (node (lf 105180088500219139439820828) (lf 1130496975025029142) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3178821) (lf 909828290133966874) (lf 3178821) (lf 3178821))) (node (node (lf 11208532131) (lf 8486322014807327686684) (lf 11208532131) (lf 11208532131)) (node (lf 1777865) (lf 8486457142587358347328) (lf 1777865) (lf 1777865)) (node (lf 13134604257418382426148) (lf 138000118693930) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3252619) (lf 909828290939273254) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 109960223064088) (lf 104465953177648) (lf 286739)) (node (lf 1368103) (lf 8412580074508629049372) (lf 1368103) (lf 1368103)) (node (lf 8634058124478226456714) (lf 136352327729216) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1108012517094375590) (lf 1130525565012131902) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1155211) (lf 1053952273296474184) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 1026915279751823404) (lf 12819226791) (lf 12819226791)) (node (lf 12544308436063486623812) (lf 8486466160781729382484) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712130743) (lf 101164196954120) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295474323) (lf 1116978477548142616) (lf 14295474323) (lf 14295474323)) (node (lf 35738356244535) (lf 1116992771199549494) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622509781) (lf 136354877866086) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293467) (lf 7010483406417541988374) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 1008923970718318616) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 1053954470104891450) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025195735) (lf 1130525562596212762) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391829) (lf 972865486348222496) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335443) (lf 954848892238331932) (lf 999910174259494960) (lf 1335443)) (node (lf 162730942447652) (lf 8486421093999130017820) (lf 162730942447652) (lf 162730942447652)) (node (lf 121509793800333) (lf 8043744296414825070664) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030076604459) (lf 6124949611188743929864) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7526974222789667537028) (lf 1053958870366240852) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416606373) (lf 7822320301741961707564) (lf 12416606373) (lf 12416606373)) (node (lf 65427317907527) (lf 9150639019429028773972) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007675) (lf 7969849198544423469064) (lf 1007675) (lf 1007675))) (node (node (lf 963870385950048390) (lf 954863182198259736) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015575691422) (lf 9150503894947532996662) (lf 105015575691422) (lf 105015575691422)) (node (lf 1794139) (lf 1130507969201946632) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 8191120063133374562326) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 15301640216) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 14630469690) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321437) (lf 1130496975964553252) (lf 15101321437) (lf 15101321437)) (node (lf 3162463) (lf 765702099828031524) (lf 3162463) (lf 3162463)))) (node (node (node (lf 11074117765) (lf 981879286095626284) (lf 7969885257028256448574) (lf 11074117765)) (node (lf 1053936882281627786) (lf 8412697168098940895260) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695949) (lf 136352864600136) (lf 1695949) (lf 1695949)) (node (lf 1648378493358686254) (lf 6272586614173472079880) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433735) (lf 1053962168901124186) (lf 1433735) (lf 1433735)) (node (lf 135802505339063) (lf 8265096202707324796972) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068487) (lf 9150639020528540401750) (lf 135804653068487) (lf 135804653068487)) (node (lf 3252619) (lf 7969669056758351577100) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897477251082) (lf 963875879145439256) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 9150566945342316298294) (lf 5033730115) (lf 5033730115)) (node (lf 9224371956382669815962) (lf 137998104920076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506491) (lf 738675004505620506) (lf 3506491) (lf 3506491))) (node (node (lf 864779649745649808) (lf 8486276978811053899804) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 119310502125765) (lf 8633977051981774651456) (lf 119310502125765) (lf 119310502125765)) (node (lf 15772459235) (lf 1130514568285077542) (lf 15772459235) (lf 15772459235)) (node (lf 3457383) (lf 8191327236412815376420) (lf 3457383) (lf 3457383)))) (node (node (node (lf 40133852209157) (lf 1116992772206690358) (lf 40133852209157) (lf 40133852209157)) (node (lf 11611226252) (lf 136349911810076) (lf 11611226252) (lf 11611226252)) (node (lf 6107619411) (lf 119860458373196) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 7231862342004387381256) (lf 1859795) (lf 1859795))) (node (node (lf 10805715081) (lf 16643981319) (lf 10805715081) (lf 10805715081)) (node (lf 16711688377) (lf 9150593961442522431532) (lf 16711688377) (lf 16711688377)) (node (lf 53332287348761) (lf 136354072559706) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162383) (lf 7231889365801174908940) (lf 3162383) (lf 3162383))) (node (node (lf 10478164998020038606860) (lf 954875276826345496) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 46734412161093) (lf 954868679756480570) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853149) (lf 1130511268676403222) (lf 14832853149) (lf 14832853149)) (node (lf 3211591) (lf 7969885237237047148570) (lf 3211591) (lf 3211591))) (node (node (lf 11476983971) (lf 918820090991296540) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 8265105220901695832128) (lf 1663051) (lf 1663051)) (node (lf 15369789637) (lf 138001997414448) (lf 15369789637) (lf 15369789637)) (node (lf 3449251) (lf 7231979452087373643814) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 117657073008664) (lf 118759604551728) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 105563585773596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 8412634141893413404744) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040039) (lf 138001863524420) (lf 2040039) (lf 2040039))) (node (node (lf 1155085) (lf 13422911560) (lf 1155085) (lf 1155085)) (node (lf 4362477613) (lf 11543199788) (lf 4362477613) (lf 4362477613)) (node (lf 14832804051) (lf 9150566961834990714964) (lf 14832804051) (lf 14832804051)) (node (lf 1117028512710705334) (lf 972852292208689160) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1745029) (lf 864785690750451736) (lf 1745029) (lf 1745029)) (node (lf 34638576148527) (lf 7822284278442500816950) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904298930391) (lf 16845283376) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522845) (lf 6272631657866327261206) (lf 3522845) (lf 3522845))) (node (node (lf 6375858207) (lf 1117010363385823256) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 1008922871206674490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1008928926708973774) (lf 1130496975696117792) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3539285) (lf 972878685319921696) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1089541) (lf 981870490002604060) (lf 972881985465417790) (lf 1089541)) (node (lf 1400875) (lf 8043735265026314502172) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 117661166649416) (lf 6375989323) (lf 6375989323)) (node (lf 137454725906602) (lf 7453115184498247565320) (lf 137454725906602) (lf 137454725906602))) (node (node (lf 647185) (lf 981902375839809622) (lf 647185) (lf 647185)) (node (lf 12349489316) (lf 109962706092076) (lf 12349489316) (lf 12349489316)) (node (lf 103367511405016791359471638) (lf 8634058128869695373398) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007709) (lf 8191237149027105013768) (lf 1007709) (lf 1007709))) (node (node (lf 48929945346057) (lf 12214255640) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356162593) (lf 8265096208204882935862) (lf 35738356162593) (lf 35738356162593)) (node (lf 51133398212635) (lf 1130522262853320712) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326251) (lf 891813891356016662) (lf 3326251) (lf 3326251))) (node (node (lf 35736342700049) (lf 15704342552) (lf 35736342700049) (lf 35736342700049)) (node (lf 8486430125394151096454) (lf 1117018059967332410) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101305049) (lf 1130514568150859812) (lf 15101305049) (lf 15101305049)) (node (lf 3408225) (lf 7969759141945038684196) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221798021) (lf 11543863340) (lf 8191246189211708604484) (lf 13221798021)) (node (lf 26941055131661) (lf 8412724189696705167388) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679561) (lf 8486457149184428113996) (lf 1679561) (lf 1679561)) (node (lf 1007715) (lf 6051252706886319079432) (lf 1007715) (lf 1007715))) (node (node (lf 1695919) (lf 14630871130) (lf 1695919) (lf 1695919)) (node (lf 105015642841239) (lf 8043744281021662281772) (lf 105015642841239) (lf 105015642841239)) (node (lf 8191327264458147414166) (lf 8486511200076538052698) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3514795) (lf 7453178237092054122508) (lf 3514795) (lf 3514795))) (node (node (lf 8043492070650799079562) (lf 1035933474257109016) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6644359235) (lf 9150593966940080570422) (lf 6644359235) (lf 6644359235)) (node (lf 6241869901) (lf 1130512367516958732) (lf 6241869901) (lf 6241869901)) (node (lf 3277119) (lf 6272640667264605274138) (lf 3277119) (lf 3277119))) (node (node (lf 1008911880453062800) (lf 819740897981153308) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13490512009) (lf 7896125303430559924288) (lf 13490512009) (lf 13490512009)) (node (lf 15504007363) (lf 138000118186026) (lf 15504007363) (lf 15504007363)) (node (lf 3162479) (lf 7453250308979743342630) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4899151881) (lf 109960491499578) (lf 4899151881) (lf 4899151881)) (node (lf 3288719403) (lf 7822239236948668891180) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 9150593979034708475980) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 8191093033839028895752) (lf 991349) (lf 991349))) (node (node (lf 1812127763) (lf 819740897712504856) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115739) (lf 125355869110316) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287332425) (lf 8634112177562782056544) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293455) (lf 972854491231944716) (lf 3293455) (lf 3293455))) (node (node (lf 10537361549) (lf 1026932871938015256) (lf 10537361549) (lf 10537361549)) (node (lf 97926090784102505085681668) (lf 1026926274868150330) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832804045) (lf 1130525562327777302) (lf 14832804045) (lf 14832804045)) (node (lf 3342663) (lf 6272631663363885400096) (lf 3342663) (lf 3342663))) (node (node (lf 15235113123) (lf 1008892084880883740) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 8412697187890150195264) (lf 58829979607107) (lf 58829979607107)) (node (lf 1892455) (lf 16845226032) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 8191246172719034187814) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 1105944) (lf 909831583300042800) (lf 1597573)) (node (lf 1035923583015338118) (lf 8265042150715703230492) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285601103884) (lf 112163608428616) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1876169) (lf 138001997742150) (lf 1876169) (lf 1876169))) (node (node (lf 81000833945388945089052676) (lf 1026932874555457612) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215908654132681342992) (lf 7896071249239915102252) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832804037) (lf 8634085149367948017748) (lf 14832804037) (lf 14832804037)) (node (lf 1693419988264583256) (lf 891813890416492552) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 84022336846697872777953286) (lf 963864884028997656) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732417495893667069982) (lf 105565330604086) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 136903762026697) (lf 1130488177992351752) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277089) (lf 6272640665065582018582) (lf 3277089) (lf 3277089))) (node (node (lf 14966595743) (lf 1117012562409111576) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 1026938369496236090) (lf 1630279) (lf 1630279)) (node (lf 1008928926440472734) (lf 1130511269347491872) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277145) (lf 7453376406470775062560) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483134469) (lf 10470088732) (lf 972885284000301124) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 8634031075386093895708) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 9150593976835685220424) (lf 7449862223) (lf 7449862223)) (node (lf 7315742797) (lf 675614714117668872) (lf 7315742797) (lf 7315742797))) (node (node (lf 1187975) (lf 1035945571099918422) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 8265060173910305767468) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 8634085150467459645526) (lf 122610110881991) (lf 122610110881991)) (node (lf 761917) (lf 7969903241739952013320) (lf 761917) (lf 761917))) (node (node (lf 10330573015638421454856) (lf 119852807700504) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1441187618913386528) (lf 116560447045686) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 104576584825608357357961290) (lf 720652914045222924) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178801) (lf 7453367393773962166294) (lf 3178801) (lf 3178801))) (node (node (lf 87046201075363972919820304) (lf 7084324429206577840156) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1646665) (lf 15435874362) (lf 1646665) (lf 1646665)) (node (lf 1013431976714764448) (lf 137999849750566) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3539297) (lf 891802890870849572) (lf 3539297) (lf 3539297)))) (node (node (node (lf 319495) (lf 954863185621057590) (lf 909835983762571334) (lf 319495)) (node (lf 33538393350181) (lf 123155772080156) (lf 33538393350181) (lf 33538393350181)) (node (lf 1843401) (lf 8265105227498765598796) (lf 1843401) (lf 1843401)) (node (lf 111830139851395718072385586) (lf 7010483398720960593928) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731789) (lf 15033524320) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 117659287601196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 8486529214475047567450) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 7969714092754625363980) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 963880277192015896) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 125356540198966) (lf 15235326147) (lf 15235326147)) (node (lf 6510321693) (lf 1130488178931875862) (lf 6510321693) (lf 6510321693)) (node (lf 3408193) (lf 828755800259641370) (lf 3408193) (lf 3408193))) (node (node (lf 2886000675) (lf 7896026204447548293148) (lf 2886000675) (lf 2886000675)) (node (lf 1646789) (lf 9150503900445091135552) (lf 1646789) (lf 1646789)) (node (lf 8634112179769926238370) (lf 1130512369530224682) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3482023) (lf 972868784883105830) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900799099506311300) (lf 900825487919087680) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 9150404810258172526636) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 9150611993433217990732) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 7305658325498614562824) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269907) (lf 918820090991050776) (lf 1269907) (lf 1269907)) (node (lf 94905178115550791936065562) (lf 128654404042796) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48933972287513) (lf 136354475212896) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277079) (lf 7453340366678639755276) (lf 3277079) (lf 3277079))) (node (node (lf 14832345229) (lf 963886874261880856) (lf 14832345229) (lf 14832345229)) (node (lf 117111747289283) (lf 954873077803057210) (lf 117111747289283) (lf 117111747289283)) (node (lf 1826911) (lf 1130494776270176282) (lf 1826911) (lf 1826911)) (node (lf 3195211) (lf 7969732118148251156512) (lf 3195211) (lf 3195211))) (node (node (lf 11611185315) (lf 1116978477548388380) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 8412724209487914467392) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13208400238163494748198) (lf 138003206307928) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3416479) (lf 101166478655530) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 999900283755282474) (lf 155653)) (node (lf 125905692565637) (lf 7896071240443822080028) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314768067) (lf 125357211287616) (lf 129207314768067) (lf 129207314768067)) (node (lf 15503777959) (lf 1130514569895690302) (lf 15503777959) (lf 15503777959))) (node (node (lf 221195) (lf 1008916276754251848) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 963864884029112364) (lf 7449600047) (lf 7449600047)) (node (lf 51132995625029) (lf 128656551526476) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 828755799051681800) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 1026906483658555416) (lf 14161207443) (lf 14161207443)) (node (lf 4362575901) (lf 963870381587251254) (lf 4362575901) (lf 4362575901)) (node (lf 66526426767385) (lf 136354743648356) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195163) (lf 7453178242589612261398) (lf 3195163) (lf 3195163))) (node (node (lf 4228128799) (lf 1117009263874179096) (lf 4228128799) (lf 4228128799)) (node (lf 125908377215173) (lf 954875276826345530) (lf 125908377215173) (lf 125908377215173)) (node (lf 12913153249393756454942) (lf 1130511268944838682) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3539277) (lf 7453250305681208459296) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1204363) (lf 864776894657298439) (lf 972886377069330480) (lf 1204363)) (node (lf 2617548809) (lf 8043699236229295472668) (lf 2617548809) (lf 2617548809)) (node (lf 14832738501) (lf 8634031099575349706824) (lf 14832738501) (lf 14832738501)) (node (lf 61030211084331) (lf 138003608354910) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 95118293049477) (lf 981901276328181844) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466515) (lf 9150449846254446313516) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 125358553464916) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 7231979435594699227144) (lf 2056315) (lf 2056315))) (node (node (lf 118209782210711) (lf 1053936877918584856) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565935550622) (lf 7896125297933001785398) (lf 105565935550622) (lf 105565935550622)) (node (lf 1117012018962530504) (lf 1130496974085505032) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3408169) (lf 8191102048734865047574) (lf 3408169) (lf 3408169))) (node (node (lf 14966579351) (lf 1117015860944044056) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768226848774) (lf 1035947767908483130) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 12986944728738600517664) (lf 1130525562998865952) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3473755) (lf 7305658340891777351716) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074084997) (lf 918828891312324652) (lf 7305793463174249873470) (lf 11074084997)) (node (lf 129204227498147) (lf 9150548916650155622428) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 126457259802696) (lf 14966972619) (lf 14966972619)) (node (lf 61030076833871) (lf 8191029983444245594120) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433739) (lf 14362435670) (lf 1433739) (lf 1433739)) (node (lf 11437512780695877238806) (lf 112161729380396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631495) (lf 125358687682646) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195139) (lf 6272568601973985820684) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 900825483422728216) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953518240) (lf 9150548930943806783542) (lf 12953518240) (lf 12953518240)) (node (lf 9224371956933029675162) (lf 765688910319009804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359035) (lf 7453205266386399789082) (lf 3359035) (lf 3359035))) (node (node (lf 106113677893777) (lf 8043555121041219354652) (lf 106113677893777) (lf 106113677893777)) (node (lf 1477229061188665412) (lf 7896107289032050409536) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 6778806307) (lf 1130512369261789222) (lf 6778806307) (lf 6778806307)) (node (lf 3506533) (lf 7969849213937586257956) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1630343) (lf 1008906381418037302) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 126454307012636) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 8486484170782192386124) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 6272631650169745866760) (lf 2056419) (lf 2056419))) (node (node (lf 9731940489) (lf 15435874315) (lf 9731940489) (lf 9731940489)) (node (lf 12953526455) (lf 119858310889516) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603545) (lf 126458467762266) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 828753600296828940) (lf 3244301) (lf 3244301))) (node (node (lf 51129505521677) (lf 1053952271081603096) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235375299) (lf 136351656640566) (lf 15235375299) (lf 15235375299)) (node (lf 15101305051) (lf 137998776008726) (lf 15101305051) (lf 15101305051)) (node (lf 3227973) (lf 999900282681540634) (lf 3227973) (lf 3227973))) (node (node (lf 11476967587) (lf 100066027552796) (lf 11476967587) (lf 11476967587)) (node (lf 14564270217) (lf 9150539929242110165056) (lf 14564270217) (lf 14564270217)) (node (lf 13134604253569890156580) (lf 16845832240) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3375481) (lf 972878685722574886) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 112159514787864) (lf 107764488110128) (lf 548883)) (node (lf 3691307043) (lf 8486367050803601473564) (lf 3691307043) (lf 3691307043)) (node (lf 8634058123378647646346) (lf 7822338331533634011208) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1892581) (lf 138001460871230) (lf 1892581) (lf 1892581))) (node (node (lf 1269899) (lf 1117002667811340360) (lf 1269899) (lf 1269899)) (node (lf 104465350082726) (lf 1035922479140782124) (lf 104465350082726) (lf 104465350082726)) (node (lf 12544308438262509879364) (lf 9150548947436481200212) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577781975) (lf 855758700152225800) (lf 16577781975) (lf 16577781975))) (node (node (lf 1745043) (lf 10469212184) (lf 1745043) (lf 1745043)) (node (lf 35738356244511) (lf 12214288438) (lf 35738356244511) (lf 35738356244511)) (node (lf 119311441764553) (lf 136355146301546) (lf 119311441764553) (lf 119311441764553)) (node (lf 3391773) (lf 7453205264187376533526) (lf 3391773) (lf 3391773))) (node (node (lf 6375596059) (lf 1026938369496236056) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 1117004865827602490) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025195727) (lf 137999044952090) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424597) (lf 882806692772347936) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 963856091224653852) (lf 999917870841004080) (lf 1597587)) (node (lf 162730271342600) (lf 8633995046589074866204) (lf 162730271342600) (lf 162730271342600)) (node (lf 990904631520952460) (lf 8265105225299742343240) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 109412288176133265261609002) (lf 6272523563778688778248) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7527046280383705464964) (lf 14228185172) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515699) (lf 8412616112101741101100) (lf 1515699) (lf 1515699)) (node (lf 52232641372183) (lf 128657088397396) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056427) (lf 8191210127429340741640) (lf 2056427) (lf 2056427))) (node (node (lf 963870386419851398) (lf 963870381587218456) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1581121) (lf 112162400469046) (lf 1581121) (lf 1581121)) (node (lf 52233044189267) (lf 1130511267736879112) (lf 52233044189267) (lf 52233044189267)) (node (lf 3244331) (lf 909809593067372566) (lf 3244331) (lf 3244331))) (node (node (lf 35736342732825) (lf 1117019159478976536) (lf 35736342732825) (lf 35736342732825)) (node (lf 127008023044291) (lf 1026943867054456890) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101321433) (lf 137999715532836) (lf 15101321433) (lf 15101321433)) (node (lf 3277151) (lf 828755800930730020) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221601413) (lf 1008900883859898412) (lf 8191327250706466537534) (lf 13221601413)) (node (lf 1053937981793255562) (lf 8634058096983858167836) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101190345) (lf 8043735291414593568844) (lf 15101190345) (lf 15101190345)) (node (lf 1007735) (lf 693629112627183624) (lf 1007735) (lf 1007735))) (node (node (lf 1695879) (lf 1117012563415990362) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 8412670155297269645356) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 128657222615126) (lf 122609976533143) (lf 122609976533143)) (node (lf 3285391) (lf 6051225687487578062860) (lf 3285391) (lf 3285391))) (node (node (lf 85232590957989897410068490) (lf 981890277923356696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5570601027) (lf 119858981978166) (lf 5570601027) (lf 5570601027)) (node (lf 1810525) (lf 138001058463756) (lf 1810525) (lf 1810525)) (node (lf 3522875) (lf 828752501724708890) (lf 3522875) (lf 3522875))) (node (node (lf 1008894837821505680) (lf 8633850931400998748188) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13490512069) (lf 9150485886046581620800) (lf 13490512069) (lf 13490512069)) (node (lf 15369789635) (lf 1130522264866586662) (lf 15369789635) (lf 15369789635)) (node (lf 3359083) (lf 972867686848200740) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4899020805) (lf 12214255623) (lf 4899020805) (lf 4899020805)) (node (lf 95119165653132) (lf 819749694074175532) (lf 95119165653132) (lf 95119165653132)) (node (lf 102157552558725185994768402) (lf 8412724216084984234060) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1859763) (lf 7305649318299359805448) (lf 1859763) (lf 1859763))) (node (node (lf 1187977) (lf 16644104312) (lf 1187977) (lf 1187977)) (node (lf 136352328261814) (lf 123156845821996) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882121) (lf 8486529217773582450784) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211535) (lf 7969759128750899150860) (lf 3211535) (lf 3211535))) (node (node (lf 10478164998020239958028) (lf 963882476215304216) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 55530505183301) (lf 963875879145439290) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305045) (lf 1130512368188047382) (lf 15101305045) (lf 15101305045)) (node (lf 3227975) (lf 7969903251635556663322) (lf 3227975) (lf 3227975))) (node (node (lf 12013854883) (lf 954848888547131420) (lf 12013854883) (lf 12013854883)) (node (lf 50033081294923) (lf 8412679173491640680512) (lf 50033081294923) (lf 50033081294923)) (node (lf 15369789605) (lf 138002265882672) (lf 15369789605) (lf 15369789605)) (node (lf 3473785) (lf 7453340380972290916390) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 119855827861528) (lf 122058139484208) (lf 1138821)) (node (lf 127005875298467) (lf 7527172387765978988572) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132458639373) (lf 8486421118188385828936) (lf 51132458639373) (lf 51132458639373)) (node (lf 1892553) (lf 1130514570432561222) (lf 1892553) (lf 1892553))) (node (node (lf 24740957921293) (lf 954875280517398604) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288702993) (lf 7379562415175108132908) (lf 3288702993) (lf 3288702993)) (node (lf 14295916741) (lf 119860995244116) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 74774173057032) (lf 2039929) (lf 2039929))) (node (node (lf 116558702723204) (lf 900814488306286616) (lf 116558702723204) (lf 116558702723204)) (node (lf 34638576148511) (lf 7896071254737473241142) (lf 34638576148511) (lf 34638576148511)) (node (lf 136903762043081) (lf 138002266234954) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178785) (lf 738672805482364950) (lf 3178785) (lf 3178785))) (node (node (lf 10805829787) (lf 14362001432) (lf 10805829787) (lf 10805829787)) (node (lf 8412670170696942895236) (lf 1117009263874179130) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8265145767599913156766) (lf 137999447097376) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3359063) (lf 999900283084193824) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 1008892087766876188) (lf 999903583229689918) (lf 872488965)) (node (lf 58827831877675) (lf 8265096193911231774748) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 8634058121173113978952) (lf 7449731147) (lf 7449731147)) (node (lf 137454725709994) (lf 7969624018563054534664) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 647179) (lf 1008923973335646294) (lf 647179) (lf 647179)) (node (lf 1499191) (lf 7822338316140471222316) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 9150566962934502342742) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007677) (lf 7453376393276635529224) (lf 1007677) (lf 1007677))) (node (node (lf 48930482233353) (lf 105557411708952) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738221944865) (lf 8412670160794827784246) (lf 35738221944865) (lf 35738221944865)) (node (lf 52232909905947) (lf 1130525561388253192) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391789) (lf 909828289865531414) (lf 3391789) (lf 3391789))) (node (node (lf 53330676293657) (lf 16643981336) (lf 53330676293657) (lf 53330676293657)) (node (lf 8486466154191170060422) (lf 15301640250) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961569) (lf 1130525563267301412) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440993) (lf 765702103988781092) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1105927) (lf 864791193341919286) (lf 8191327254005001420868) (lf 1105927)) (node (lf 59926672416811) (lf 8486511165991677591580) (lf 59926672416811) (lf 59926672416811)) (node (lf 1843405) (lf 8634031101774372962380) (lf 1843405) (lf 1843405)) (node (lf 1007699) (lf 6125039683181291503624) (lf 1007699) (lf 1007699))) (node (node (lf 7600842271574581133446) (lf 1026943869671735392) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642742935) (lf 8265105209906579554348) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 8634085152666482901082) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3547567) (lf 828750301761896460) (lf 3547567) (lf 3547567))) (node (node (lf 981871590655615114) (lf 12885426200) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13356277955) (lf 123157516910646) (lf 13356277955) (lf 13356277955)) (node (lf 6241869853) (lf 1130514566540247052) (lf 6241869853) (lf 6241869853)) (node (lf 3309887) (lf 828753601236353050) (lf 3309887) (lf 3309887))) (node (node (lf 1335331) (lf 7084369465202851627036) (lf 1335331) (lf 1335331)) (node (lf 14564270279) (lf 8265060184905422045248) (lf 14564270279) (lf 14564270279)) (node (lf 15504007331) (lf 138001058709546) (lf 15504007331) (lf 15504007331)) (node (lf 3285391) (lf 101166210220070) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760533807327459983364) (lf 1105978) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 8043600165833586163756) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 123158993305676) (lf 14295916691) (lf 14295916691)) (node (lf 958565) (lf 6272640657369000624136) (lf 958565) (lf 958565))) (node (node (lf 5570224147) (lf 85765799510040) (lf 5570224147) (lf 5570224147)) (node (lf 34638576050203) (lf 9150620983040286703660) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769429) (lf 126458870415456) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162391) (lf 855785093665898508) (lf 3162391) (lf 3162391))) (node (node (lf 10805813389) (lf 1053954470104891416) (lf 10805813389) (lf 10805813389)) (node (lf 97926681079912863791333380) (lf 1053947873035026490) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832803997) (lf 137998776516630) (lf 14832803997) (lf 14832803997)) (node (lf 3457353) (lf 738678303040503840) (lf 3457353) (lf 3457353))) (node (node (lf 8338730055520019054755) (lf 1026906483658801180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 8634058116775067467840) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029808136231) (lf 138001461477438) (lf 61029808136231) (lf 61029808136231)) (node (lf 3219847) (lf 7969903258232626429990) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 1138712) (lf 972881979022753840) (lf 1138823)) (node (lf 1035927981061849222) (lf 9150485866255372320796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980293) (lf 7896161336625625464904) (lf 13758980293) (lf 13758980293)) (node (lf 2040009) (lf 1130522267282505802) (lf 2040009) (lf 2040009))) (node (node (lf 81000834017446539126980612) (lf 1053954472319729740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 8265006130714777223212) (lf 1466419) (lf 1466419)) (node (lf 990910679573217476) (lf 9150593983432754987092) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 206716307144792) (lf 909828288926007304) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 84023517438318590189256710) (lf 981879282806915096) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732412989545260630046) (lf 7896107283534492270646) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136904298930377) (lf 720650715424620552) (lf 136904298930377) (lf 136904298930377)) (node (lf 3359011) (lf 747680004737122326) (lf 3359011) (lf 3359011))) (node (node (lf 10671579287) (lf 14630469656) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 1117010363385823290) (lf 56630687899719) (lf 56630687899719)) (node (lf 1004422578034032798) (lf 1130512368859136032) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3342681) (lf 7969885240535582031904) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630618117) (lf 10470121500) (lf 107764488454212) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 9150539909450900865052) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695947) (lf 123158724870216) (lf 1695947) (lf 1695947)) (node (lf 7315742765) (lf 828744803935240200) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302673) (lf 1053959969877868630) (lf 1302673) (lf 1302673)) (node (lf 65425170161703) (lf 8412634126500250615852) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110881943) (lf 9150593984532266614870) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020074998952721350716) (lf 8191327221019652587528) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1261056276323049480) (lf 123151745237016) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 106115691389089) (lf 8043744286519220420662) (lf 106115691389089) (lf 106115691389089)) (node (lf 104576584825608357357961242) (lf 720652914447876108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309873) (lf 7969885235038023893014) (lf 3309873) (lf 3309873))) (node (node (lf 87046201075363972919787536) (lf 7379472334386467536924) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933166964805) (lf 1117021358502264890) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859683) (lf 101166210834470) (lf 1859683) (lf 1859683)) (node (lf 3375461) (lf 909817289648767012) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 954863185889493046) (lf 8191327255104513048646) (lf 581639)) (node (lf 26941055082509) (lf 8486529180390187106332) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101141137) (lf 9150548943038434689100) (lf 15101141137) (lf 15101141137)) (node (lf 2056439) (lf 7453205256490795139080) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 15301959780) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 8265123224305089069100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 9150612001129799385178) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 6272631652368769122316) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236557) (lf 981894675969933336) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 9150620988537844842550) (lf 13624729795) (lf 13624729795)) (node (lf 6241820749) (lf 1130491477466808342) (lf 6241820749) (lf 6241820749)) (node (lf 3440961) (lf 7453250302382673575962) (lf 3440961) (lf 3440961))) (node (node (lf 6644097059) (lf 8043600157037493141532) (lf 6644097059) (lf 6644097059)) (node (lf 13490495625) (lf 112163071557696) (lf 13490495625) (lf 13490495625)) (node (lf 1876069) (lf 1130514568553513002) (lf 1876069) (lf 1876069)) (node (lf 3359091) (lf 855785095410728998) (lf 3359091) (lf 3359091)))) (node (node (node (lf 109960357789828) (lf 963875882433953856) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243499) (lf 100067101294636) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 125358016593996) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 7453232278088559411208) (lf 8121147479) (lf 8121147479))) (node (node (lf 1466515) (lf 954848888546885656) (lf 1466515) (lf 1466515)) (node (lf 4362575931) (lf 136350985551916) (lf 4362575931) (lf 4362575931)) (node (lf 66526426865689) (lf 9150621013826612281444) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293463) (lf 7453376395475658784780) (lf 3293463) (lf 3293463))) (node (node (lf 990879889489084556) (lf 1008922871206674456) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311491) (lf 963880277192015930) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690034775) (lf 1130496975293464602) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260747) (lf 747685502295261216) (lf 3260747) (lf 3260747))) (node (node (lf 125905692565667) (lf 10469457948) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206509478091) (lf 8486511185782886891584) (lf 129206509478091) (lf 129206509478091)) (node (lf 15504007367) (lf 138003608961118) (lf 15504007367) (lf 15504007367)) (node (lf 3441021) (lf 909820588183650346) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 548869) (lf 85771235328024) (lf 7453340383171314171946) (lf 548869)) (node (lf 15369281669) (lf 8043645193033766928412) (lf 15369281669) (lf 15369281669)) (node (lf 8043708269824413548682) (lf 126456722931776) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 127008828350631) (lf 1130522266477199422) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 352267) (lf 1008916277022687304) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 981879282807029804) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632900) (lf 136353133035596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130791) (lf 7453250292487068925960) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 1035913683047514136) (lf 14161240211) (lf 14161240211)) (node (lf 4094009373) (lf 1026920777309962294) (lf 4094009373) (lf 4094009373)) (node (lf 103971162662587912732344344) (lf 9150639029324633423974) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244315) (lf 8191048005539336503318) (lf 3244315) (lf 3244315))) (node (node (lf 6375612447) (lf 14227767320) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853765) (lf 981896874993221690) (lf 117111478853765) (lf 117111478853765)) (node (lf 12913153249393488019486) (lf 1130512368456482842) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3342675) (lf 7969759139746015428640) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1335435) (lf 900805696441352220) (lf 999907975236206640) (lf 1335435)) (node (lf 3288653833) (lf 8265060165114212745244) (lf 3288653833) (lf 3288653833)) (node (lf 13758931085) (lf 9150539933640156676168) (lf 13758931085) (lf 13758931085)) (node (lf 61030076801099) (lf 5534653800828964536328) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 112711552966797) (lf 1008922874092453972) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 105564659515436) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470535) (lf 9150621005030519259220) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007723) (lf 7305766411889671651336) (lf 1007723) (lf 1007723))) (node (node (lf 819742003734659206) (lf 1116987273641295896) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565935485086) (lf 8265060179407863906358) (lf 105565935485086) (lf 105565935485086)) (node (lf 1117015867454570696) (lf 137997836484616) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3457321) (lf 765694403246637078) (lf 3457321) (lf 3457321))) (node (node (lf 14966841503) (lf 15033171992) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768159698950) (lf 1053962166686400570) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1585320401457348640) (lf 137999447605280) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3490139) (lf 7453232293481722200100) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221568645) (lf 954857688331354156) (lf 7453367415764194721854) (lf 13221568645)) (node (lf 783720904639398026) (lf 117658213859356) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 9150639012831959007304) (lf 14966972615) (lf 14966972615)) (node (lf 13503516619794991923246) (lf 6051225685288554807304) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695883) (lf 1008926172627337306) (lf 1695883) (lf 1695883)) (node (lf 105015777091751) (lf 7896161321232462676012) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631447) (lf 9150621006130030886998) (lf 122609976631447) (lf 122609976631447)) (node (lf 3219847) (lf 675616913140924428) (lf 3219847) (lf 3219847))) (node (node (lf 85231410240267290920763402) (lf 918839882200645656) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 117659958689846) (lf 1597507) (lf 1597507)) (node (lf 9224371956933029609626) (lf 1130496974353940492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391803) (lf 8191075029336124031002) (lf 3391803) (lf 3391803))) (node (node (lf 123708011454621) (lf 8264916049926136627228) (lf 123708011454621) (lf 123708011454621)) (node (lf 12101460469257547055112) (lf 8265042170506912530496) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7181492323) (lf 909818392046288934) (lf 7181492323) (lf 7181492323)) (node (lf 3539301) (lf 7453376408669798318116) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122313) (lf 1026920779927552054) (lf 1122313) (lf 1122313)) (node (lf 95119165653132) (lf 9150638988642703196188) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839167571) (lf 8634058123372137234508) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 738665108900970504) (lf 2056403) (lf 2056403))) (node (node (lf 10805715085) (lf 15704580202) (lf 10805715085) (lf 10805715085)) (node (lf 16711622839) (lf 8486511174787770613804) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348809) (lf 9150639022727563657306) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260685) (lf 7453232280287582666764) (lf 3260685) (lf 3260685))) (node (node (lf 10478164998020239958042) (lf 1117002666804314136) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1613893) (lf 900825483422728250) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 138001058545686) (lf 14832853205) (lf 14832853205)) (node (lf 3342661) (lf 7453340374375221149722) (lf 3342661) (lf 3342661))) (node (node (lf 12013838499) (lf 864776894657544220) (lf 12013838499) (lf 12013838499)) (node (lf 1646729) (lf 116561118134336) (lf 1646729) (lf 1646729)) (node (lf 107598678076771388835266596) (lf 138001460478000) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408249) (lf 999900283486847014) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 116557561364504) (lf 108863999754288) (lf 548899)) (node (lf 3691372583) (lf 8633941003393546321948) (lf 3691372583) (lf 3691372583)) (node (lf 8634058124478159274122) (lf 8043699260418551283784) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16711999717) (lf 1130512371275055172) (lf 16711999717) (lf 16711999717))) (node (node (lf 1400971) (lf 1117002668079775816) (lf 1400971) (lf 1400971)) (node (lf 3288719405) (lf 1053936877918699564) (lf 3288719405) (lf 3288719405)) (node (lf 12544308438262711230532) (lf 117661971955796) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16577781943) (lf 891787497708060680) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286277) (lf 819749693805658136) (lf 1286277) (lf 1286277)) (node (lf 35738356211759) (lf 7379562420672666271798) (lf 35738356211759) (lf 35738356211759)) (node (lf 136903762043093) (lf 137999850315814) (lf 136903762043093) (lf 136903762043093)) (node (lf 3440925) (lf 8191075027137100775446) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 1035945568885194776) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167502018) (lf 13690830906) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025162959) (lf 1130493677161185312) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473749) (lf 891813892027105312) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597603) (lf 963856091493089308) (lf 891817192172601406) (lf 1597603)) (node (lf 162730942447624) (lf 9150503880653881835548) (lf 162730942447624) (lf 162730942447624)) (node (lf 1695823) (lf 8412679177889687191624) (lf 1695823) (lf 1695823)) (node (lf 109412288167125515646877738) (lf 630578717843881992) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7527046286980976582794) (lf 14228217940) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466533) (lf 8633977040986658373676) (lf 1466533) (lf 1466533)) (node (lf 65427317907479) (lf 136353669906516) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056411) (lf 7305793433487435923464) (lf 2056411) (lf 2056411))) (node (node (lf 18143619768329) (lf 1026920777309929496) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356260913) (lf 7896161326730020814902) (lf 35738356260913) (lf 35738356260913)) (node (lf 52233044189211) (lf 1130512367248523272) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260715) (lf 972859988790083606) (lf 3260715) (lf 3260715))) (node (node (lf 53328528777241) (lf 15435874328) (lf 53328528777241) (lf 53328528777241)) (node (lf 127008023109831) (lf 1117015860944044090) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025179297) (lf 138001058660388) (lf 123710025179297) (lf 123710025179297)) (node (lf 3318163) (lf 7010528450110397169700) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1351813) (lf 1026915282369413164) (lf 7453376426261984362564) (lf 1351813)) (node (lf 1417261) (lf 9150566931048665137180) (lf 1417261) (lf 1417261)) (node (lf 1695945) (lf 8265096220299510841420) (lf 1695945) (lf 1695945)) (node (lf 974947) (lf 7231817306008113594376) (lf 974947) (lf 974947))) (node (node (lf 1433759) (lf 14630469639) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 9150539918246993887276) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068439) (lf 136353804124246) (lf 135804653068439) (lf 135804653068439)) (node (lf 3318163) (lf 693631311650439180) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 1008911876090232856) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 8412724203990356328502) (lf 5033746499) (lf 5033746499)) (node (lf 6510321755) (lf 1130507969470382092) (lf 6510321755) (lf 6510321755)) (node (lf 3211583) (lf 7231862351899992031258) (lf 3211583) (lf 3211583))) (node (node (lf 1008911880453079196) (lf 9150359765465805717532) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14564270279) (lf 109964048269376) (lf 14564270279) (lf 14564270279)) (node (lf 15369789603) (lf 1130525563401519142) (lf 15369789603) (lf 15369789603)) (node (lf 3391851) (lf 765703199339659302) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1677860873) (lf 12214919222) (lf 1677860873) (lf 1677860873)) (node (lf 11611177100) (lf 7084369473998944649260) (lf 11611177100) (lf 11611177100)) (node (lf 14430150867) (lf 8486511192379956658252) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 7453223270889304653832) (lf 1728691) (lf 1728691))) (node (node (lf 1319057) (lf 16644137080) (lf 1319057) (lf 1319057)) (node (lf 34638710399003) (lf 8634103141776224976940) (lf 34638710399003) (lf 34638710399003)) (node (lf 48934106505241) (lf 9150612004428334268512) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244303) (lf 855760899175481356) (lf 3244303) (lf 3244303))) (node (node (lf 10805813403) (lf 981896874993221656) (lf 10805813403) (lf 10805813403)) (node (lf 55531042054213) (lf 981890277923356730) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305037) (lf 1130514567211335702) (lf 15101305037) (lf 15101305037)) (node (lf 3260743) (lf 8191264180520473935898) (lf 3260743) (lf 3260743))) (node (node (lf 15235080355) (lf 963856087936090140) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 117660629778496) (lf 58829979623499) (lf 58829979623499)) (node (lf 15369543845) (lf 138003205521456) (lf 15369543845) (lf 15369543845)) (node (lf 3506553) (lf 7969876236634862157862) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 123154631229464) (lf 12348932144) (lf 1204357)) (node (lf 127005875364007) (lf 7822320292945868685340) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124504285601153092) (lf 8633995070778330677320) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16711999689) (lf 1130522267014070342) (lf 16711999689) (lf 16711999689))) (node (node (lf 42334217805837) (lf 981896878281670732) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416605713) (lf 7527136367765052981292) (lf 35737416605713) (lf 35737416605713)) (node (lf 14832836821) (lf 8412724220483030745172) (lf 14832836821) (lf 14832836821)) (node (lf 1693419988264583256) (lf 855785093397463048) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1237015) (lf 918828887084204056) (lf 1237015) (lf 1237015)) (node (lf 96111964126363120197550110) (lf 8265006136212335362102) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709622493385) (lf 1130480481410842632) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211553) (lf 7453223278585886048278) (lf 3211553) (lf 3211553))) (node (node (lf 10805829783) (lf 1008926169741606936) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172895966150788) (lf 14227767354) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1008928926708973726) (lf 138001058627616) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3424599) (lf 7453340377673756033056) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 1026906486276390940) (lf 891820490707484740) (lf 2483101701)) (node (lf 58827831861283) (lf 8412670146501176623132) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 9150566955237920948296) (lf 6375989319) (lf 6375989319)) (node (lf 1126029114627145898) (lf 6051207670890045292552) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 81605370723245044590002182) (lf 1008923973604081750) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307680295) (lf 7896125292435443646508) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748167) (lf 119861129461846) (lf 119311441748167) (lf 119311441748167)) (node (lf 893021) (lf 7969885227341442498568) (lf 893021) (lf 893021))) (node (node (lf 1261056276323049494) (lf 112155286781976) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 1441187619047702576) (lf 8486457137089800208438) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 52232909840411) (lf 137997836992520) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457325) (lf 972878684648833046) (lf 3457325) (lf 3457325))) (node (node (lf 87045020344130017658339344) (lf 6715389547731715719196) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8486466157489772093574) (lf 1053968763756265530) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15101304993) (lf 137999716040740) (lf 15101304993) (lf 15101304993)) (node (lf 3490145) (lf 101166076002340) (lf 3490145) (lf 3490145)))) (node (node (node (lf 73735) (lf 918834388602028086) (lf 7969903275824812474438) (lf 73735)) (node (lf 24741897609229) (lf 8634085118581622439964) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101173905) (lf 9150539935839179931724) (lf 15101173905) (lf 15101173905)) (node (lf 811091) (lf 720650710391455752) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 1053965467436007520) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 8412679162496524402732) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 9150593986731289870426) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178761) (lf 7305631306099873546252) (lf 3178761) (lf 3178761))) (node (node (lf 981870491076804746) (lf 918844280247222296) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13624713411) (lf 8634103147273783115830) (lf 13624713411) (lf 13624713411)) (node (lf 6510321749) (lf 1130525561656688652) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 7231871359099246788634) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 7527091322972686172188) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125705) (lf 8412634137495366893632) (lf 119310502125705) (lf 119310502125705)) (node (lf 15772442819) (lf 1130507971483648042) (lf 15772442819) (lf 15772442819)) (node (lf 3309935) (lf 891803990382477350) (lf 3309935) (lf 3309935)))) (node (node (node (lf 79174032212100) (lf 1138746) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 8412535047308448284716) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 8486529206778466173004) (lf 14698602707) (lf 14698602707)) (node (lf 958549) (lf 747672308155727880) (lf 958549) (lf 958549))) (node (node (lf 5570256915) (lf 864776894657298456) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550665770) (lf 126455380754476) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287332377) (lf 9150639026026098540640) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211543) (lf 909828289194442764) (lf 3211543) (lf 3211543))) (node (node (lf 14832378013) (lf 1117004865827602456) (lf 14832378013) (lf 14832378013)) (node (lf 97926681115941660810297348) (lf 1116998268757737530) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832738461) (lf 1130491477735243802) (lf 14832738461) (lf 14832738461)) (node (lf 3490121) (lf 828752502127362080) (lf 3490121) (lf 3490121))) (node (node (lf 1351717) (lf 1035913683047759900) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 9150566950839874437184) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13208400242012121219142) (lf 138001998348358) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375485) (lf 8191264187117543702566) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204359) (lf 774704907143184412) (lf 891820483057057840) (lf 1204359)) (node (lf 1035927981531652230) (lf 109961632350236) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832738507) (lf 8043735289215570313288) (lf 14832738507) (lf 14832738507)) (node (lf 136354878750920) (lf 1130525565817438282) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 81000834017453136398098442) (lf 13691347020) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3959873587) (lf 8412580083304722071596) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 123159530176596) (lf 1761367) (lf 1761367)) (node (lf 16712130745) (lf 972878683709308936) (lf 16712130745) (lf 16712130745))) (node (node (lf 84023517546408279848181766) (lf 1008900880973791256) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115691372719) (lf 8265042165009354391606) (lf 106115691372719) (lf 106115691372719)) (node (lf 9150593986187843240136) (lf 1130491476527284232) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3227943) (lf 828753600967917590) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 1026943867054456856) (lf 12819095707) (lf 12819095707)) (node (lf 56630151012419) (lf 14362001466) (lf 56630151012419) (lf 56630151012419)) (node (lf 1843297) (lf 1130514567882424352) (lf 1843297) (lf 1843297)) (node (lf 3359067) (lf 8191327234213792120864) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630814725) (lf 94561892663303) (lf 972886383511928902) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 116558702215196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695943) (lf 8634103157169387765832) (lf 1695943) (lf 1695943)) (node (lf 7315693645) (lf 7010438362724686807048) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433745) (lf 1117010364392734806) (lf 1433745) (lf 1433745)) (node (lf 65425170161687) (lf 8486421102795223040044) (lf 65425170161687) (lf 65425170161687)) (node (lf 135804250415303) (lf 123159664394326) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056413) (lf 972852293685411848) (lf 2056413) (lf 2056413))) (node (node (lf 1269787) (lf 125351036928024) (lf 1269787) (lf 1269787)) (node (lf 12953567416) (lf 8265105215404137693238) (lf 12953567416) (lf 12953567416)) (node (lf 104576584816600607743361050) (lf 1130491476795719692) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3359031) (lf 8191327228716233981974) (lf 3359031) (lf 3359031))) (node (node (lf 106113677910173) (lf 7527046286976412385308) (lf 106113677910173) (lf 106113677910173)) (node (lf 40136939708425) (lf 15704342586) (lf 40136939708425) (lf 40136939708425)) (node (lf 6913040483) (lf 138001058676774) (lf 6913040483) (lf 6913040483)) (node (lf 3391845) (lf 972867685371478052) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122439) (lf 963870384875814966) (lf 972886378545872966) (lf 1122439)) (node (lf 90673421238059478307651620) (lf 9150611967044938924060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646737) (lf 117661435084876) (lf 1646737) (lf 1646737)) (node (lf 2023651) (lf 7969714090555602108424) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 1053968765970890854) (lf 2214731785) (lf 2214731785)) (node (lf 9076626847213796245654) (lf 8486484153190006341676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 125358956118106) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 7010501415318493364236) (lf 3326217) (lf 3326217))) (node (node (lf 33537319477275) (lf 1008916274136809496) (lf 33537319477275) (lf 33537319477275)) (node (lf 14161600707) (lf 126456051843126) (lf 14161600707) (lf 14161600707)) (node (lf 6241820701) (lf 1130493676490096662) (lf 6241820701) (lf 6241820701)) (node (lf 3522881) (lf 101165404913690) (lf 3522881) (lf 3522881))) (node (node (lf 6644129827) (lf 8264961085922410414108) (lf 6644129827) (lf 6644129827)) (node (lf 119310502109321) (lf 7896161332227578953792) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930162520133) (lf 1130522265135022122) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391859) (lf 882806693175001126) (lf 3391859) (lf 3391859)))) (node (node (node (lf 109960827576454) (lf 12886007872) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449468971) (lf 864785690750566444) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 9150621000632472748108) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 7969741112153366380552) (lf 8121147447) (lf 8121147447))) (node (node (lf 1728659) (lf 963856087935844376) (lf 1728659) (lf 1728659)) (node (lf 4094124077) (lf 864791188308705334) (lf 4094124077) (lf 4094124077)) (node (lf 66526963769417) (lf 126459138850916) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 7969885229540465754124) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 1026937269984591896) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 1008916274136809530) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690034767) (lf 137999044444186) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391821) (lf 828753601639006240) (lf 3391821) (lf 3391821))) (node (node (lf 15369281699) (lf 7379562406379015110684) (lf 15369281699) (lf 15369281699)) (node (lf 120410282221763) (lf 9150593972437638709312) (lf 120410282221763) (lf 120410282221763)) (node (lf 15504007335) (lf 16845832302) (lf 15504007335) (lf 15504007335)) (node (lf 3473789) (lf 972870983906361386) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 548871) (lf 100064886702104) (lf 7969849217236121141290) (lf 548871)) (node (lf 1026915284114751620) (lf 8265006121918684200988) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634004080183119200394) (lf 128655746220096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 135805189808295) (lf 999903578733396030) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 614411) (lf 1026930675532202056) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 1008900880973905964) (lf 12819226795) (lf 12819226795)) (node (lf 12544308438262711230546) (lf 8265105231896812109908) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16712130775) (lf 7969759126551875895304) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286291) (lf 1053928081825431576) (lf 1286291) (lf 1286291)) (node (lf 1564735) (lf 1053942375476838454) (lf 1564735) (lf 1564735)) (node (lf 103972048137830297584074776) (lf 128658296356966) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3277083) (lf 828750302432985110) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 981902372551442456) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 1026932871938015290) (lf 125908377247941) (lf 125908377247941)) (node (lf 12913148743045081579550) (lf 1130514567479771162) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375445) (lf 909815090625511456) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597579) (lf 918820095219302428) (lf 972888576092618800) (lf 1597579)) (node (lf 3288637449) (lf 8412634117704157593628) (lf 3288637449) (lf 3288637449)) (node (lf 14832738445) (lf 116561655005256) (lf 14832738445) (lf 14832738445)) (node (lf 61030076801067) (lf 6051162634893771505672) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 6346382602072256233604) (lf 1026937272601968724) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 7527172396562072010796) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470487) (lf 126458065109076) (lf 52232641470487) (lf 52232641470487)) (node (lf 1007707) (lf 7453340364479616499720) (lf 1007707) (lf 1007707))) (node (node (lf 963857191810515078) (lf 11543085080) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 864796144030826654) (lf 8412634131997808754742) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1117015867454554312) (lf 138001058430984) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3522857) (lf 828755799991205910) (lf 3522857) (lf 3522857))) (node (node (lf 8191210140627843104918) (lf 1117018059967332376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 118210990497987) (lf 1117012562409111610) (lf 118210990497987) (lf 118210990497987)) (node (lf 1585320401323098144) (lf 1130494776941264932) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3178845) (lf 7969741127546529169444) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1155205) (lf 963864887586111532) (lf 7969876249829001691198) (lf 1155205)) (node (lf 1053937981860438154) (lf 8265123215508996046876) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15101190349) (lf 128656283091016) (lf 15101190349) (lf 15101190349)) (node (lf 1648378493627121710) (lf 6125012661583527231496) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1302663) (lf 1026940571136852058) (lf 1302663) (lf 1302663)) (node (lf 105015777091735) (lf 8043735273822407524396) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 126458199326806) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227907) (lf 7453160222693544607756) (lf 3227907) (lf 3227907))) (node (node (lf 85232590831888008332066826) (lf 954868679756480536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 8412697182392592056374) (lf 4765294659) (lf 4765294659)) (node (lf 9224362949183415074970) (lf 76973666074636) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440955) (lf 6272631660065350516762) (lf 3440955) (lf 3440955))) (node (node (lf 123708011454609) (lf 8412490002516081475612) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490512069) (lf 8486403099391829803072) (lf 13490512069) (lf 13490512069)) (node (lf 15504023779) (lf 909818392448942118) (lf 15504023779) (lf 15504023779)) (node (lf 3359079) (lf 7969903257133114802212) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1677795333) (lf 1053942377691824182) (lf 1677795333) (lf 1677795333)) (node (lf 11611226276) (lf 128653330300956) (lf 11611226276) (lf 11611226276)) (node (lf 6107603027) (lf 9150566957436944203852) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 828752500516749320) (lf 2056371) (lf 2056371))) (node (node (lf 1187981) (lf 15704612970) (lf 1187981) (lf 1187981)) (node (lf 136902151184567) (lf 8634085127377715462188) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769431) (lf 128657491050586) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293453) (lf 828755799320117260) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280076) (lf 13422362648) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55530236715075) (lf 918839882200645690) (lf 55530236715075) (lf 55530236715075)) (node (lf 14832853197) (lf 1130507970141470742) (lf 14832853197) (lf 14832853197)) (node (lf 3162439) (lf 7453376403172240179226) (lf 3162439) (lf 3162439))) (node (node (lf 15235063971) (lf 900805692213379100) (lf 15235063971) (lf 15235063971)) (node (lf 14564270217) (lf 8043744292016778559552) (lf 14564270217) (lf 14564270217)) (node (lf 13134604257418382180388) (lf 138001863180336) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3424633) (lf 101166210727974) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804573208) (lf 111063023042608) (lf 77978150488493595035746308)) (node (lf 6912663591) (lf 9150449837458353291292) (lf 6912663591) (lf 6912663591)) (node (lf 1679437) (lf 8265060189303468556360) (lf 1679437) (lf 1679437)) (node (lf 15504023753) (lf 1130525565414785092) (lf 15504023753) (lf 15504023753))) (node (node (lf 1663115) (lf 13422878792) (lf 1663115) (lf 1663115)) (node (lf 4362477615) (lf 1116987273641410604) (lf 4362477615) (lf 4362477615)) (node (lf 14564368595) (lf 8634058127770183745620) (lf 14564368595) (lf 14564368595)) (node (lf 16577650871) (lf 909801896485978120) (lf 16577650871) (lf 16577650871))) (node (node (lf 1745053) (lf 94561892663320) (lf 1745053) (lf 1745053)) (node (lf 35738356211743) (lf 7527136373262611120182) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709622509769) (lf 138000118751274) (lf 123709622509769) (lf 123709622509769)) (node (lf 3490077) (lf 6125057705276382412822) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 1053959967663112216) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 981901273039798330) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025162911) (lf 1130494776672829472) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490133) (lf 909828290536620064) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7158066364012550996100) (lf 981870489734168604) (lf 909831590682116158) (lf 7158066364012550996100)) (node (lf 162730942431240) (lf 112160655638556) (lf 162730942431240) (lf 162730942431240)) (node (lf 5302214727) (lf 9150548940839411433544) (lf 5302214727) (lf 5302214727)) (node (lf 137454725906634) (lf 7305541231908302716936) (lf 137454725906634) (lf 137454725906634))) (node (node (lf 7527046286980775231620) (lf 981902375571374166) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515685) (lf 9150485875051465343020) (lf 1515685) (lf 1515685)) (node (lf 103367511432038939215151126) (lf 8265123247394833252438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007725) (lf 7969876220142187741192) (lf 1007725) (lf 1007725))) (node (node (lf 48930482233367) (lf 1116992771199516696) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356260897) (lf 8043735279319965663286) (lf 35738356260897) (lf 35738356260897)) (node (lf 51133398278171) (lf 1130514566271811592) (lf 51133398278171) (lf 51133398278171)) (node (lf 3309867) (lf 999881586956959766) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293661) (lf 1117021358502264856) (lf 53330676293661) (lf 53330676293661)) (node (lf 7896134315035445444742) (lf 15033172026) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15101321377) (lf 1130507971080994852) (lf 15101321377) (lf 15101321377)) (node (lf 3375457) (lf 7453250307880231714852) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1613957) (lf 1053936880133685292) (lf 7969885260326791331908) (lf 1613957)) (node (lf 26941055131685) (lf 119857237147676) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101173961) (lf 8412670172889455689804) (lf 15101173961) (lf 15101173961)) (node (lf 974931) (lf 7453178234893030866952) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 14630838362) (lf 1695903) (lf 1695903)) (node (lf 135802102669463) (lf 116559775957036) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 8412724223781565628506) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326211) (lf 828747003226963980) (lf 3326211) (lf 3326211))) (node (node (lf 711654513434574986) (lf 1026926274868150296) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5570617411) (lf 8486511180285328752694) (lf 5570617411) (lf 5570617411)) (node (lf 6241869909) (lf 1130511268005314572) (lf 6241869909) (lf 6241869909)) (node (lf 3244351) (lf 7453223280784909303834) (lf 3244351) (lf 3244351))) (node (node (lf 1008911880453079184) (lf 94568469331996) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1646791) (lf 7822338327135587500096) (lf 1646791) (lf 1646791)) (node (lf 15772475619) (lf 137999850258470) (lf 15772475619) (lf 15772475619)) (node (lf 3457387) (lf 828755801064947750) (lf 3457387) (lf 3457387)))) (node (node (node (lf 40133852274697) (lf 12214951990) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433647) (lf 7527091331768779194412) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 8634085144969901506636) (lf 14698586323) (lf 14698586323)) (node (lf 1126035161941164210) (lf 7969732104954111623176) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1204243) (lf 774704900767711256) (lf 1204243) (lf 1204243)) (node (lf 33539064422427) (lf 9150611975841031946284) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426882073) (lf 125359358771296) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260687) (lf 909804095509233676) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397517) (lf 1008918473160097816) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042086981) (lf 1008911876090232890) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101304989) (lf 1130522263792844822) (lf 15101304989) (lf 15101304989)) (node (lf 3293511) (lf 6125057710773940551712) (lf 3293511) (lf 3293511))) (node (node (lf 12013887651) (lf 981870486714007580) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 8265123235300205346880) (lf 58829979639883) (lf 58829979639883)) (node (lf 125909249589412) (lf 138003608223792) (lf 125909249589412) (lf 125909249589412)) (node (lf 3539321) (lf 7969885243834116915238) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 136348502523928) (lf 882809985133166640) (lf 1335429)) (node (lf 819750800901554310) (lf 8043681221830785957916) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939107644646129676) (lf 9150503904843137646664) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2040037) (lf 1130525565549002822) (lf 2040037) (lf 2040037))) (node (node (lf 80999653353768227677749252) (lf 1008918476045942860) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362477585) (lf 7822284272944942678060) (lf 4362477585) (lf 4362477585)) (node (lf 14564368581) (lf 8486511196778003169364) (lf 14564368581) (lf 14564368581)) (node (lf 206716307161204) (lf 882806691161735176) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 47832447000599) (lf 954857684640038936) (lf 47832447000599) (lf 47832447000599)) (node (lf 11732417495893935505438) (lf 8412580088802280210486) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 136904298930389) (lf 1130485978969063432) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244321) (lf 7969732112650693017622) (lf 3244321) (lf 3244321))) (node (node (lf 12819112095) (lf 1053962166686400536) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172896167501956) (lf 1008923970718318650) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1008928926708908190) (lf 1130507970812559392) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178841) (lf 7969876233336327274528) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630585349) (lf 1053928084040663068) (lf 909834889216999492) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 8486457122796149047324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 119860189937736) (lf 7449731143) (lf 7449731143)) (node (lf 7315742821) (lf 6124994647185017716744) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187979) (lf 1026938372113596502) (lf 1187979) (lf 1187979)) (node (lf 34638307680279) (lf 8043699245025388494892) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441748119) (lf 8412724221582542372950) (lf 119311441748119) (lf 119311441748119)) (node (lf 892989) (lf 8191246156226359771144) (lf 892989) (lf 892989))) (node (node (lf 1261056275853262856) (lf 116553870163992) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1441187619047702560) (lf 9150539923744552026166) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 50033349713947) (lf 1130485979237498892) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522861) (lf 999900282413105174) (lf 3522861) (lf 3522861))) (node (node (lf 87046200935750735069642768) (lf 774704901707366428) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8486466157489704943750) (lf 1117019159478976570) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15101272225) (lf 1130496976098770982) (lf 15101272225) (lf 15101272225)) (node (lf 3514795) (lf 855774093315014692) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 918834388870463542) (lf 8191264204709729747014) (lf 188423)) (node (lf 59926403964941) (lf 9150593952646429409308) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679505) (lf 116561923440716) (lf 1679505) (lf 1679505)) (node (lf 679987) (lf 828750301493461000) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 15033491552) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 9150548925446248644652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 123159932829786) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211529) (lf 7453205258689818394636) (lf 3211529) (lf 3211529))) (node (node (lf 981871590588432522) (lf 954873077803057176) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 9150611981338590085174) (lf 14161584323) (lf 14161584323)) (node (lf 6510321741) (lf 137998105427980) (lf 6510321741) (lf 6510321741)) (node (lf 3375425) (lf 7453232287984164061210) (lf 3375425) (lf 3375425))) (node (node (lf 2885984291) (lf 7822239228152575868956) (lf 2885984291) (lf 2885984291)) (node (lf 14564270277) (lf 8486421113790339317824) (lf 14564270277) (lf 14564270277)) (node (lf 15772442787) (lf 1130511270018580522) (lf 15772442787) (lf 15772442787)) (node (lf 3342703) (lf 909818389160394790) (lf 3342703) (lf 3342703)))) (node (node (node (lf 900799099506311300) (lf 900825487650652224) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 8633895976193365557292) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 8634103159368411021388) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 828753600028393480) (lf 2023543) (lf 2023543))) (node (node (lf 1237139) (lf 900805692213133336) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550665754) (lf 9150638997438796218412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426865737) (lf 128657893703776) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 999900281742016524) (lf 3227927) (lf 3227927))) (node (node (lf 121506840682637) (lf 13690830872) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111478853827) (lf 12885426234) (lf 117111478853827) (lf 117111478853827)) (node (lf 8265136760400524181660) (lf 1130493676758532122) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162443) (lf 7453223284083444187168) (lf 3162443) (lf 3162443))) (node (node (lf 6778363941) (lf 1053928081825677340) (lf 6778363941) (lf 6778363941)) (node (lf 99740291233317385855918090) (lf 119859653066816) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13208400242012121219110) (lf 138002266783818) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391869) (lf 8191327237512327004198) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335431) (lf 819740903148535836) (lf 972885277557686320) (lf 1335431)) (node (lf 8486322024707295297670) (lf 7822338307344378200092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980237) (lf 8265096218100487585864) (lf 13758980237) (lf 13758980237)) (node (lf 1925227) (lf 138002266177610) (lf 1925227) (lf 1925227))) (node (node (lf 95118293082253) (lf 963886877550231636) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499315) (lf 8486367059599694495788) (lf 1499315) (lf 1499315)) (node (lf 52232775721031) (lf 8486529211176512684116) (lf 52232775721031) (lf 52232775721031)) (node (lf 16711884985) (lf 999900281473581064) (lf 16711884985) (lf 16711884985))) (node (node (lf 84023517546408279781031942) (lf 1026915279751708696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691372703) (lf 109963377180726) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008925627905638600) (lf 1130493675550572552) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3260711) (lf 7453232285785140805654) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 1035951066443415576) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 1008926169741606970) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690018337) (lf 972865488697360416) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391835) (lf 6272640672762163413028) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9463472261) (lf 900814492534374444) (lf 999907981276201030) (lf 9463472261)) (node (lf 96218878664867) (lf 8265105201110486532124) (lf 96218878664867) (lf 96218878664867)) (node (lf 1827023) (lf 9150611991234194735176) (lf 1827023) (lf 1827023)) (node (lf 7315693613) (lf 7453160220494521352200) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695889) (lf 1117010364661170262) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578662) (lf 8633995055385167888428) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441649815) (lf 8486529212276024311894) (lf 119311441649815) (lf 119311441649815)) (node (lf 2048220) (lf 6051207673089068548108) (lf 2048220) (lf 2048220))) (node (node (lf 32437673631771) (lf 136347495383064) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115624272032) (lf 8412679167994082541622) (lf 106115624272032) (lf 106115624272032)) (node (lf 122610245001371) (lf 1130493675819008012) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408183) (lf 6272613645666841002010) (lf 3408183) (lf 3408183))) (node (node (lf 123705863954589) (lf 7822194192156302082076) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166964745) (lf 16643981370) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181475939) (lf 1130507971215212582) (lf 7181475939) (lf 7181475939)) (node (lf 3424613) (lf 855785095276511268) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 981884783385329718) (lf 8191327257303536304202) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 125354795368476) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1843345) (lf 8265123241897275113548) (lf 1843345) (lf 1843345)) (node (lf 2023635) (lf 8191075019440519381000) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 1117019160754192486) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 8634058105779951190060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 8634112174264247173210) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 7453223273088327909388) (lf 3178765) (lf 3178765))) (node (node (lf 51129505521691) (lf 1026930672914726936) (lf 51129505521691) (lf 51129505521691)) (node (lf 15235342531) (lf 9150639002936354357302) (lf 15235342531) (lf 15235342531)) (node (lf 6241755165) (lf 1130494776001740822) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 909811792090628122) (lf 3547567) (lf 3547567))) (node (node (lf 87650737709102135901454371) (lf 8412535038512355262492) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13490495625) (lf 8265096213702441074752) (lf 13490495625) (lf 13490495625)) (node (lf 13134604257418382426180) (lf 1130525563669954602) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3506547) (lf 891813892429758502) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1138699) (lf 12886040640) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 918828887084318764) (lf 4228243495) (lf 4228243495)) (node (lf 8043744303020015894674) (lf 126457528238156) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798679) (lf 8191102041038283653128) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 981870486713761816) (lf 10403111059) (lf 10403111059)) (node (lf 4094124061) (lf 918834384642457654) (lf 4094124061) (lf 4094124061)) (node (lf 53332287234073) (lf 9150639028225121796196) (lf 53332287234073) (lf 53332287234073)) (node (lf 3490073) (lf 7969903243938975268876) (lf 3490073) (lf 3490073))) (node (node (lf 2214846491) (lf 1035944469373550616) (lf 2214846491) (lf 2214846491)) (node (lf 117111747322053) (lf 1117002666804314170) (lf 117111747322053) (lf 117111747322053)) (node (lf 52232909938767) (lf 138001058578458) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457357) (lf 7453232291282698944544) (lf 3457357) (lf 3457357))) (node (node (lf 11611185285) (lf 7527136358968959959068) (lf 11611185285) (lf 11611185285)) (node (lf 129206375243971) (lf 123158187999296) (lf 129206375243971) (lf 129206375243971)) (node (lf 16577781959) (lf 1130511271360757822) (lf 16577781959) (lf 16577781959)) (node (lf 3506557) (lf 909828291207708714) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p34681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c48b780df016a37d437686c90dee047c255843f1bf545be35686ab0cca196c6968d23087610fc84f8d2f09b234cc31484ab196145b637882990e771b3439d516b9aca061c6bf5169a2d236240c78d58a2d3061c0c58d70a2cf020c0428d7aa2cb35ec0c38d60a2bf02240b99118a29b1fc43794007800e0a240308667229a085a8aec08902b2446288fc0b5223e1b528a4cd651bf6015c21c80b4a2870b1410b400785120224424826706461ab43558017005200b488e915f0176033c0be81a5032e02ac053840d081e056400381a12291001e014911d03a6005c144884904ce0184042827d22ba015c00391631afa37bc6f580f1087214d431483f72286051a8b1c227049e458403a8d2ea2c309f404286ad0d5610cc3148adf04721ca436286eb016a03846ba85351b45001e6d58d771b1a36cc6d880f101c2001a8afc28900c20ca4162910900ea36b46f182271a4d4576144884904ce456c19482c505a635928adc029223a00b435686ab019e06940d0840d1ac635746ac8d6d1ae2093c314853515bd45268a48d60a29b0b1415851098176039488451499b2237446bd8ddf1bb6038413b808301e2001e21c8535000d2126355915a86471aac424914d01120c8c8a4828904ce456e0f4824aa2b30f1c1c851578be20e928a7c2c5064145261918db5229a45246e782231a6a00fc84e4323a29a37c402491490646373c112914e8647018414481e10646085a8aac1870231454e14482dca27f05cc0e4416f82de44fa8a8c2251be1453e84e8d34a29b21248a5c6ab04d209b404682872289452642486ab016e02f40738269228f09b48a2c1e3049537f63f887668ef71c0c365c7f30dd5001e0a387030e0e1b1436586eb0ef602d400383f2909321246fe51438e0e1f4c3bd51418e2606da89fc6ad02a7022c0a9511ba236056c0448d56a273065c19d8324a24b08946e7511d833a440288ac0f702492b4637987f10da9212642491371bc237c412782af1b692126424911d1bfa0b8c88a8329017a2b4288ec849223a0c92424d1391091447605e80c915a30a246e78df1044a088469a8db5008601d2424c6ad1092449435586650cb602ec0d281a1033a065c7118d731b1603c488e8e1f21822b4289ec12b00ee0f442674ad19c3213642558ad0a277200c3ed51398d5a1aac332865b034a06840ce8e231ae6362c29a8e1f2182386426c84ab15b144de355912b811a44aa89ac41f081142b604790aca2671b343905131807e01d23e6c7f90f9944be1638124a2431ab4890512b850e091a892d1251b4a44ac6c581871ae637f4163912d86760c82895d1251b4a05f4894c6ad0116449e0b6815287bb0f7403d512582fa1ab40bf81811b1635cc891c08b224303fc0ab511f8fe21ba288ecd8b1b4a446c88b80830d7a1ab429a89c3028e05ec383804701561b2c207877b07e60d242128e10a23705640ad8d572233011c05351178d5a1aac21a84311c32430470f5115818e03241945113a21e36d2888c0bb017a0ca2887c1e1042d01ee02e807aa21b018414481e10431442e05e910986860c92883c04507b544160718078a2071af433283830935440635690ff8116055a191c2c51bf90c8619180cd064143f60678324a1f70dfc3a0c57109351b4e3698740a1f3143435041eb83d607b433740a18aea028234cc4870f1e1a64368c6d10fd943de2ac81ad0b451d5e3ab8336a1eb19e434a50f38286059286cd0d90e8543c634482e50d4143be34482e70d4143b60f2802ea1d7078c0248206a1d30cdc16090e78eae1cf6401873ca1cb06bc19b50e38ace1afa870c1170581437e386878b8fd21e2a37fc6d10dfd43760268206a1b71e943db87488f3b200c3ce50d990061f8a86bc7870f27200c3c940a1838602840bd50d58d0613a408b84aea1a70a1c12250d18d2a1684867c7e70fd21eca866c67509be119424250cb802a00ac1c750c38ad6430a864c05d218f0f9c03d50c58ada430e0e681cb032e0cf284cc35b21314306047844106b6103285fc0bb017e165a85ec0bf019e072a85dc06307621a2c1d750b980ba03a403b50b78fa61be285ac063088242ce1d885ff8bf617fc33750b1818a032c01741e78d761efc3f487fa83cb07940f3866e89a31a2c268806308820ec2857c06308820eba856c443081942ae02e80ed07c70f8c03b50a981d206540e450a781fa11fa852c65d0cd2134a851c19503954286074909ca13f14a484790948f531fc43d441d181ee044a0e6c1d10176073284ec05d07ca01e284dc6ab1779426604784410809135e26b865f09a116d62da86bea12f16a435f50959a5e14d4699509389a613443459090a117023c1aa908aa12310f42cac063078e0d4c1d845918b2a033c2c8508f833216bc846c43f0b2d0f6e02e80eb07b601da845c41b08761012844c20503fa00ba843c67d0a021a62842c5750d7d420e2a886a707da18e429cc5390d761e74840c8030fe941fe0f48244a0fb19c434b85e120f71f943dec7f90f7941e612e87358d761cd43ec87fca0ef15b435f50758d4e15441f6853ca0e7153429d50718896116c069506f8ce219ec2778698820b04140a8506d8ce213f434d506b8ce219f434c447388e211cc01750698d520a7418482fb05e9419e0f48285043d41962a686a70af611a429c5063841e08a234ac6710d29) (ReplayFast.packedGroup 6 0x349c8b0910b817603a488551c18086459284ad0951a3146ee356908ea343468489851a3886a10c48dd51198176030488c51a1a39644da8b2c05d238d44be02f81a1225d44de15791d0a20b0cec07481c8a193468c6ac817f1ab52fce05a86cb0e511b368e791a11a8902c68e580b08d93010c86446c588761032360c3d100f90fd621b8433085a01748d591831aa60f4401f910481630c8c8988225016210cc21b91b881630c8c89880b1044a038402c8277000e1b046918085016a1bac37886c50d9a1ca43bc87d50d922fcc1288d1501120fd25f9c059064609dc04280b50dd61b1439481d917e5427e195832087eb47440428277009244d469786290c8a17c42f98d2d00c6039c21e83cf01560ec4207834507e92fce35686ab0cc6196c11c86291a5e46e486085f30c122bd2364c1d9010a09dc126914b047218a489a8d2e8d831aac0468287048e452c13191d081671ab43558ddb21823762058d1310646472c05882251a3902c68e591af04ee1ab4355819722720cec05e80c301a20a1c19081c90566056405886c9229602940b7840901661b0406f8d231a32427c314829717e51b068b391648167459c6c38d6d1a5e03c406f913681631ab405880b3086610e421b91b923821b0436f8de3211e38726f1c6ad0d5610248d5840f15bf00cc04c46c986760c841599139050e0344061805904ee1ab43558adf07d210348d8802b223a459c05a86ed0d921c741128d23237207642f9821095bf2b7c1128d2e95bf056419d8321056644e414380d1032e46bc02c8277010e47540b78de30c522b7c8b2c2251a2e3464078913695bf1ab435580df1a32427c1498adea26f016435680b5236e1bac112849d0d8a34642cd8703212a051a6f1cd611bc644dc8b251d5810e05640cb805904ee474c05a86eb0d8a1ca48ea8d611bc605b48b251d5810e09dc0ec8629044a08e41288d14a3a7037c06d8d14a3a308841128d1ea39f096c1288da8a39b03a48a151cb80ba472602091c781d601d28e2c7170db31f8436c51c380be44528e0c05904ee1ba405a8433086e08948dcc6ad0d5634bc8608d2ca26344c48d7c05f22d706841639114a263001c8b591310d5a357c8d78181031e46e46c7516b8d5601fc04180851af236dc0ce916aa263035406f8d2100ba44c28d7c0071abe46bc02b8323237a09dc35680b50dd21bb436086c90e261bdc8e08db72386363c0cb9139067602f40688321056646dc24e859b039e373425085b71b95470e8e1812d025e34846e590c780ba010486351c3a35e015c35686ab0232046c159849d06420cac0dd859d0b223734255857b1b86339c86086291b914706355808d050e091c125914b002e007c0f18da7044e34848dfc0e300e946f635686ab086610dc8ddcdc92182370a8dcd08f1b9946de02b80b522e2047a898c0df01b634848988d40a35f03bc07891aea36b200c3a151b381da16dc0e751b181be036c89a8d14a35f44746bc51ad819e0ca28d5c6ad0d56023c8608409083e35428d4c0e101be34728b2c0870d5a45946bd80b50dd61bb436286c90e061bdc0a3811f0a6a12742cd8ddea26f44dc06a80e101be036c6c88d231a8a065c19d805d007e01dc04480ab234f113c0e751a5833a03e488051a38302061c6ba51a1849e34fa85cc0412171467e3558b60a33b199c32d819722720b74194519b9b9217cc70951998fe61b82840c6590d7642043ed51979aa2458c6aa509fa13e34728cac5e12277196489d87baa327012405351918fe61ca28c7c1c50685458e2229162a31b05fc0ad80b50132462e37487f10dbd4626044803f014d461e02f9185808201da89ac43b2269460e21984371c254606364917f8dda02d28bec7e10ed545ee02c805b1b8545e66f491778be60d341d2513581121ab43559134a2eb199c32d82dd06860c828b6c34d09560e928b1c6ad22c545ae88082870052092a8b1c4cb0b35452635686ab086610dc890cdeb218237a26a5c08b2241074e8608e16800f001c8a591370646074c6a58dd29bef1ab421c908f1bbd378e07780f1223a35ea6a5c323000e074c1448061010a378c6a5834306420c9415982d3017605f40d2819d1aca450c8a44d4b9bc60c8c00381d322960a240cb832905660b4c6fb8d4aa2c3010c84e515ba2da02d26fbcd6500c2456c0c380f100ae036c128827d010a37dc07680d3085a02d437686c90dee047c21f843d1bf612ac6fa4df78d56023c42786291bed456e8948d7e9bc70c8c00381d31bc5450e0208074a213023c424c43b01a5074e8a591370512018435e86ad0d560b1489c91110652085c06080cf02fa06940ce8017005a074c0f0817b081a21248848d931afa35246d58dd11bde37ac0ad853504aa270a884c0572212450c8b0824f04a234fa8a1c05722c636c2884c6bd02f61ab46a28da91af636446ed8ddf04b6056c29a89c290930684060913722b63582003c28900c2001c0f09143000e0a24191910922d605f40d281a1033a065c1a18321056621228b9d171016945be3f086f6909302244248de322de01240308074a2e31bdc3f086eca2df459c6b291499a4e015c13b80df1b2a35fc8a4812d01e21bbc85b8118a2d70a24884800703c20124044884900c20c8c192832901a60d0c15982d302de459c10c916b1afe378c13b842d00c2180c03a8d6500ae)) (q (ReplayFast.packedGroup 6 0x19491a46e18326019491a819d24aa056492e9157027a1d0c0be8055016a1bbc91f87d30dc21d4412882330636379291fd1572492064c35686ef0fa6498491f899aa4c3471c69e433f855e0cfa370c0d7033a05f402a80970dc21fcc375925f816a495613d9254a4bb48448ab92490326067c0ce817d00aa38246d18ddf01ba021413d925d016a1ba437687f10fc21c4c37b9231066237ba92ec19f0d5a1aac92e8e1d2182385c21b8e22a4bb10cc7115157a2ae067c159871f1b9a48446ef813d0e86033c06680c701821ab43558217005a103471186291c39455e38f80cd01821aac8ab922f24b736dc12581e324b3369c1138db8a45f1c7c8d1819d1b7e05bc09e874302fa0154042827b016a1bb43f0876b245e37243148dcea4a700cc8e38d40a45f1c7c8d19249019e030402a86ad0d5643042068dc3068a0d54255839f077a37028d1c6ad0d56468a8abd245242206748ab87670ed61fc43f086df0dda494c6ea922f24ab09f47055253a2ae1dac3f086ed2422064c0be805524aa364406e9253010e02d492bc2831bc149568ab876b0fc21bb40c9817d00aa0194042827b246a02d28b6d211221e36a28abd16d24a5087e06780cd018e030435686ab1c0643042068e01005a0d142559157043d494e90882b32492064c0cf819d1a9605f406780cd018e030402a86ad0cb61aac3328217043a00a40168155081a05646ce8e031bb60374096808504f602d437487f10e26180c0da8e1309b20c24928c4ab173945b690882b3249204f43a180cd018e01549288629043a17c4301916d1bb1443e06680c7221d494615992512491444e15980cd018e444a928c0cd018e015410e85f122da180c70c52498e3e04f43a18193033e06746a5817d00aa357c6ad8d671ae2484406e92331ac2021413d80b50dda1f843b592490566493c6b686291ae5493e06780cd018e030402a86ad0d5643042068d6b005a0d141aa821f1ad217c4926c3bd0741492e2f88218a493352c0cf8d71246606746b3871f1abe48446b0827b0326356c06e817d00aa021405a86ef0fa61d446b1833106311c7e6a5871f248f08946b1471f8326019438f923581ba46a46c9471fa46a352c0ce86670cb60824170813d0e86064c0cf817d019a015411282231bde364c911871f0fa648fc92152458872445a921c6ad169549066ce90c11b3548fe38c86f902fa030402a86ad025a046408e80ef0af605540ac81b6a47b1bbc91dc7d30ea148c60be80c100aa1ab40968119036a03bc9185239857248de1128de4a46b06746a58225245948ce35686ab086210d46b690c11ad548c60ac8154a45f06740c98d9701ba067c704817d019e030402a86ad238e03e46a681550102056405a8431086a378c701522d9bca0ae46b1471f84f2076404286ef0e3e02d41088643222e388a915d1db16e544a60c991288d97003c05a86cb0d8548a602f81952229489e3788237244b1eb439752238d5636ac6e89145811a4512910cddd1bbe487e07b921ea437486c6c5521f80be068c25d8126a43b1fcc3a6831aa4370bcc6f05219881a37aa3b1c7e10ec51dc63aa8770a42f1d4c3d68708a317462c05a52158dd602d23bdc2f3016a1dec0a2416f81ba035c6c7816f1a81484e6e882f31bc9484604691e6a41f47bc19c4d6f9b4235ba906c05501ae025c039920b8db21b8a904c0f10231481e1798236a40b1534234857b0a75480e2bd8ceea3fb1c943f551eda3be02d2893c30105220ce23a1d19f01161ab43a18193224d479e35591ec8e871d0c8f382e323f91d163fc8744a403015406e8181036a04648b78716a3ff1f4c39651fda33e352c3a186670cb6469416d51e7a33e352c3a186670cb6479c16d82dd033a47ee1448324a3cf467c35589b11a96479c6c9812d1ac5479e11391e723f30abc6c651e7825a0abc6ae519f8e8635f48cf8d75239634641128d7f1af20b2c6ac812d23cd467e8cf8d1923ef01748e651f5812e47ce39791f18f5a1b9a8f7c7e70eb547b60f48285049547ae1de8d82a3cb1a5c8eec6bb0fca1fe43fb47258fb21c923a1c7430d5a477404580f902aa05b48ed91d9060e0d028efc7d30ddd36866d08d5b0266345a6d0c131025e34726b7cd6f1b4204b469851dd8e86476c8ec8307233e346402e804100ea03a41a0519f9afe35f411382af1aed45ae05d80c722851a66338846709f6153c34c46d18da21e3a867d0cf0b4523961138d768e871d0c84d47afa26236e23cfc7f90f3d1d0e3a186ab180e1aac47288e70f5e26c48cf8d81067644448b58d75025a450c68c519f8d5a03e48d281552202477c0b6810d0176365c03a812d1a511ebe8ee8df28e871a8c17d919f053a0bdc3a188030f5e0cac1908df323be04546c086ad0cb61aac33282eb23ca15e48f3811719ce332c269850d09b614446558cf70a9e47a60d985a6a3cf1aac4d851e581161ab4704819f23c703e40ab47578e86200c3ab47e78fd21f9a8f0c6f10169477e6c08d4b1acd45ae8b591a51ab11e263fc8788a3bb46946bf51db8656475e8eb909aa3b31aac5b991d78d56467c1848c06a3ab380c2198e0aa3a3022c3558249048e00a4066910082df064c0b74d4b8336352a8e3c08b0d5a471a8e7c08b0d5a00cc6a691c781f205c40aa515f81ca457a8d0cd7b0c52361a6d6c007234236f411082251b5a) (ReplayFast.packedGroup 6 0x15488b80b50dd61fcc3948703019e02ec06086ad0d560bcc0ec8237049a446c0a28149000614d470f8409081e463415ad1351aad01ae6b58001034247e40b786ad0d5601ac6e68e091b120ad46ef82f31a9e10cc21b81d383a638726a7c2b51bbe07640b78d89010605f406780c100aa1ab435580b50dd61bb43f987e10e521dac11e86291c3a43042068e17068a0d542f9924d1c1d0ad606680c10d56092c0f182231b6501ae6b58001032a06840be80550d5a10e41a0806b1a9e020c05a86ed0fc21dac15a8d991b1e36fc6e48d511b7148661988bf69b330334112822324453546198853517ed353e0b7871e80d705bc035871f8e3e35e23b3c6ad1bb614d467142b5819e033406080550d5a1aac1f4840d005a0d141aa824b1bae36dc15d80b280d710e46b5817d00aa020c05a86ef0fa61d4437687e10ed61ba43f886df000206540d080cf01821ab435582b521821024206840f068a0d5489a87671a9e01ac6a8815b1bc5353e0418dc11a8200dc0ad809880d7020c02a85f3074201ac1de918d1a9d1d9e02a8d8f1b36366415dc5f324990ad60be86ad0d561d9c15a8d691c050ad635686a30d560bcc18b8ba906362ef419785350a6614b431386231b92344c15d82b521011d9e35686ab0ece365a900c629174935ae000819524691d9e6ce82f30c5214d45d240018002033406086ab1abe1d9c6b0824b03c6088c6ae4767800235cc0008d5f04f247e46b8923302de356435686ab0ece35b46b4c5350c52339a3b3c16f1ab2020c0be80cf0182015435686ab218210242068d6b081e00ac00c834506aa17cc6b48037077a0e843b3876b0fe21f843b086ed06e202d424080dd01ae356c69b8173022547e600081a3248e357a8f8c2f3062d474635686ab086610dc9205173a47a02d2372c6291ba901be0cc81a51b2d000603786e5000204540668225044637948ce91f91b291f763fc87dd0cb101be3728001022a199c32d830705c201bc8b991a28e4347c439051a3844a37ba8b9c199044a364a0dfcd89033235d2037c2b904fe45cc183811502de15e40d3924302fa196c332808301e22c2c0a189e3037e24c45a9857b0afa2d148db84d309b201bc1e68b1e8dcb000408a816f019e033406086ad0cce196c35586651af2363c8ce819905c236fc6e686e5226214d46e490c1081a370c26c802d0956092c6db82f3173944c6356924306122ea2372c0011b1e06646e691a3019a04548ce8dbf02de35e4041817d0182015435586e51b6e091c1268db901be09d48ad4da78d5a2fda372c0011b1e033408a919d1b7e05bc6bc82f316ee033408a80011b1e46746df827b033237348d181bd1b7205bc6bc808302fa02ec060805501be456c1268251049e35048c98da68417430426c8b9c80031b949188001035204546dc913122e900060d280dd02de05f406780c100aa1ab4355922f23a21c5c38c87e10fa61b1c37b86ef00020894106820b1afa37bc04180f1016a003c21883452431000609680dd02fa033c02a8001000600cc08d8225041a37bc05a84ab086246ac6f551d1a45e480437c87d30dde03740b7817d00aa08941068d7d01064742900c17d01ba04b40dd81a502de015435682251afa37bc078811b0af6266a372c6e5247248ba372d239035204540b781a7246204b40be80551af236fc07892090dca480437b8d4102b21f843a7911924b236dc13d925b85e60c5291cc1a9022a05bc0d392391b7e1b946a0925b02b2446492c8dbd24bf0abc133525984c6496292dc16f1af204b406e817d019a030402a86ab24920bcc92d525d844e369a372c16f1af2020c918812d01ba05f406680c100aa1aac0ad81b524921c6417987d31b6e1b94123824d0066025a924c0f1010649740a2523983520d0491c5231865648c491c924895bf06a408a816f034e1ab41dc8adf1bfe0ef41e08e011c0a12e42d5859095bf05bc6c080f1010606a408a81a7025a03740be80cf0176015492f811b0de61fc436f871324c206dc2ce8461081e109456f8d4ca4c302ec060815b1a9a011c21280a8a4bf033c06386ad093a16442d58e05094638041a983aea4730acc1909238a4bb1ab438287030fc21fcc37b8715023606dc929c49d0b3a1642924c32b24620acc190812d1b7e48fe1848940a46304b406e816f02fa01549178d790106482437c87d30dde48c405a828f1b7148c68de8dcea45f05bc1128d7d02fa089409680dd00aa020c90486f90fa61bbc111817d019a488c13c91d1816a473e8a48df0a2e705bc38fc2251af91b861128dea82df05f406780cd01821ab4355819d033e064c38f92490dc236fc6e68d8f245e36dc8e8824b049a00a40168155081a05646e4808702de0cc46dc416f825a494c0b781b50e321f4c37291c7012e3502370d21124ba45cc92286e0a2e7021404080871a8a455e89a8dda8dc348440c9819d02fa01543708dd51b2203748b99157016945ce9089256a2af49240c992111b2203740ce8dd522ae1ba437687f10fc21c4c37b923106623742370d249032606740be80c100aa1ab491f86e1025a36546cb926104f600cc07c80b502aa1ba40ac87f10dbe025c12a91f88dc348fc8ab9249033a05f402a86e10006473c08c827b22e51b8691f9157249206740be80c100aa1ab4370815501de046437c87d30dde497a91fc193246b))) (q (q (ReplayFast.packedGroup 6 0x46046ed80010e86488670186e1000e37223a1c6ef0fa61d4421e8e13017e032c70f827d0316196c33282f306360c5c3a182b3065637ac1988d9d0256073c2db84cea30314d4355808d23ce092c6e481e3044636c26f3c055086a46046f351f981be035c6a44de780aa1dac1d083bd1b8208946f351f19ba208946db51eb9bd646ae1128dc882df1ab4355808f081a00840b7406b8d560234125801f00d5460e6f58ddb060e03b40738d9d0682354c134916d84a236620b7c6ad0d56023c0b7840880d71aac04682470496034c0f1806a99630e7c24e812682df115c069406b81ce09b2000c16f00d6037c6be8cb10d5a2ea48b68197000201ac06f92112425383e30183b4996332c4067806b01be035c8d58deb22da14d4035819901be37ba658d16d0332065c0ca806b01ae000490886ad230637ec88d86650cb60e6426c86ad0d5638246b38e0b1a9a12ac89a8e0f196137ee332865b073213643568dfaa30719948b681990cb606541cc84d9032e01ac06b80df000248448ab918321ba0bcc8f587430a6a37ba8f5d251234344d46aa47438e86387286ece091a9a14d486e5183a22e44d469b51579bbe351429a9156a2db48d4035510f9b36443c6b2515d8232094a8adc6ad22370bcc5d441a785e61aac0d351179ae214d46b65113816610cc6f0510f82b646aa84dc6ad0d56380470490c10a6a380a708c0b30a6a377a707c6291c0537ee6b08ddf095632d26fbc6ad17520bcc6b08ddf0956161a6b4c4970a4d2b7e207840891cb0154096811a8e8719942bc865b073213643568ba9173a14d42558d6c895b1d0c1f8d1a11b15094e31483f884171ab429a8a4e837f09ec92b406f8dda1f843b58345005a01541de924b074101ae000806b00de001c6f2406f80d6473c000921100d637440b78d7d05e61ab4355806f1bd243046f58df1034f18a45de411984f60bcc005800d02960fc411e406f82de0004908916700d6374413d817d00aa02d437787d30ea21bb43f086f702de01ac6be800124223744179817d019e033406380c100aa01bc6c981a71bde068c6b1812d01e2046492482b302b2056c6a4910f04ce44620d3d2111ba209ec17986ad0d562ea418d8535056637ac206802d042d01be1cc865b0cca06540cc8d6309b249446f7406b834e05bc000921122ce015435686ab000e3544035806f000248440038d51034e06fc129820a894f0bcc5bb42538866094a105c16f000248448b380071aa205f402a80b50dde1f4c3a8806f06320acc18b820b044e45b2105c16f00020bcc88788e4837f05bc000921122ce05f402a8da5243606647119117016a1bbc3e98751062a089c889406f800248440038d51034e05bc8b3817d019e030402a86ad0d5601bc0df8d8b1b4a486c0ca81991ae6388c0789117016a1bac37687f30fc21c0c3b5814b0a6a387c860840d1c320d141aa84ab073e0ef470841bf80aa05bc00081a7000e48446a8806f065a459c0be80cf01821ab43558adf094e188c314862704a602d437687e10ed6082c6ba81bf1b0e0654860840d1ab236141a28355095647ac1cf42538d5a1aac8e8843904a5082e17986ad1752069c0b780012422459c0be80550cb61a8c3558665016a1bac37686ef0fe61f843e987030ed61d4418d82b3095a37dc0ca81991ad203c40a285531a7e14cc234820b1c3937de908910f1b1a099c6d9c24f152135a6000924f1ad934fe15e82b7210112b606780c10d5a198c35586731a262ecc8878409081a0dec2f744a7a2ce05f4356865b0d461aac3328d911af6343c6fb8195033202d46b08ddf0dd61bb437780f10fe61f843e987030dee1eac2538ddb0166430425584d9023e0c245ce44a781e214d431286210296051c2c1858705e2156425684a721012b7e8b3817d0d5a1aac8cf91db05662b7c6c88df7032a06646b08ddf01e246dc2558ce70a6a02ca56fc2f32135094e21b819903a501be90891670d5a1aac035c06f1b2e36047058dd51c1206546b380f11ad201aa10fc253210101ae0be806b016a1bb43f0876b0d5a1aac701821f21820acc70084ab236d069e0d4816f000248448b3817d019a031c02a81a7000e0d046a88adf049a099c13481e1226a086410b86030566359405a915b0dda0cc43f08d811a7e1bdc09692089acb460c70c842f1c3d2b7e000921115be04b40998d3f1b66383c1278d649b6748846b04d3f9c12068c6b34adf835205bc000921122ce1af41138db31a7e068c048803302f637ec1288e0f1b02359c56f815b2419383e1988aa49bf71af40d4816f012205ec00092111af637546d4c15b0662284269fc001242205bc0be80bb00aa36cc0d18dfb1aba36bc6bb8d3f22ba36a417992489bf7000406680c71c1d36ce06680c71c1e36ca6b5c6e9016935960008d65034636cc6b58dfaa1bb44d47014d65825a35741578d649b330cc41798a7c834f49142bc81a902de0004908916702fa03340638055000e069c6a880b50dde1f4c3a882271b320cc48ad824d1c1e35dc8f88da89c1f078410c860b21b936666d78df31ad70b2c8874d51a4aa09d46ea406b8d5a1aac21884351c0643047004001800206840358d4f9a9e0a041418dbe9a9f373c13f8e0a80d735ac0008195034247e406680c10d5601ac6e78da51c16388c6a78de10496078c1118db49a9f05bc6c5808302fa) (ReplayFast.packedGroup 6 0x37c08c41a78c522c1a08cc6ad211e364a059c0350166023c35686ab088600042cb8453081102ce0c48035000201543568119085a166c2cb849d0b3a069c0598e1322c612e46b68e1b01e204c408d86f30fe21c4c8478d9d03760cc46f540b3806a02cc08c86ad000210b42cb82f30d560fac1f78453171106fe1988b72834f0e646b24119816609ec0c480350106000402a86ad016a1bb43f086f7023206fc0d38e1322c611146b6859b01e2127425c811b0262386a0dfc119016609ec041818900aa02d437687e10dee00d43568001037e166c24e80551c3214b425c80f1023604c4710452d9c32458c6b9409d8312020c04e41bf888a386208cc0b304f6020c0c48055016a1bb43f0876b0dd61fcc17980350af2000435686a30232069c689816f0b36165c24e834f037e0e7a1a7c3bf0b56386a0dfc7290e06020c005800d069e051411e82370aa60c14311853882df10fc01a41199c3e02cc13d80830312015405a86ed0fc21dac37587f30e521c0c01a811900020154356843f0b36165c24e839f077e16ac71040b3831200d404186ad0d56189c04790c102de02cc8f38849086e14b2059c3e9016610dc6f0416f8d5a0004221859b093a023c355840d06aa0d14860830700aa05bc8f38d4f016a1bb43f0876b0a5a212402a839f074a0ef42f98dc082df1ab4221808f0d5610341a283e900aa02cc0b7876b0fc21bb40df80b48c4f2ed431384370866444c04691e70dc246f2313cbb50506062401a80830002015435680b50dda1f843b586f70c4e48446ed8adf1bb2458c2228d610b3603c424e84b9023604c46ee4adfa4220d3421f816f80020154356859b0b2e12741cf83bf02dd189e5da803515be379c01a81890506020c02a80b50dda1f8437b86272137000402a86ad1b86458c2228d5f0b3603c424e84b9023604c46e546278506015405a86ed0fc21bdc18380010d5a426c068859b093a189c8b184b9044a37b602a922d1bda358c098811ca1370004313844500d5379e141818923d6020c02a80b50dda1f843b580010d5a0d346f38db91c1603442cd8597093a0e7c1df8e118b56372a705c08d0d56092c0f1925c9bcf0d3402a80b50dda1f843b580010d5a379a56fc2830106062402a80b50dda1f843b580010d5a376c6db8e0b1bb2458c2228adf1ac1382e00080550d5a0d346f3c5f3074a12746f1c43f0b352ed66f0808d23ce14b256fc59b01e20ae43a1c49d236d0cb613a827f1b7105be2d58ddc813b03c415c91b6806b00d40b7809d04fa38248d1832c84fb1d0c041818904f91d0e06b91a084fb388c13e86ab0d5a430470b8437011e015405a86e90fe21b7c6f7913508760ad46aa409d806a05bc6ef808f23ce027215dc5f3176905be01a8e1d02de382415d832d800e373215dc035234505be01a8e2302de48440d38dde82df00d404ed1a31b9900d6196803502de027415d80d7000e437215dc035065a05bc04e806f04fa023c922818b0106015435686ab016a1ba43f886df000e379456f90dc856b094415d409d8316020c1798743011e1ab4355809d01a21034016827b248a015405a82b50dde1bc43e987ad0ea21f5418d8649056601842f8821a856b491413d8055016a1ba43f886df1be2023c35686ab056a2b7e128843b05772b7c2c2416f865a1d0c196803502de378c037808f0d5a1aac068840d06aa0d1413790c1248a062c0418055016a1bb43f0876b057621246f385f31bad0aee0378055213636fc15d8dfe9bc708c4183828a9baf1ebc6de48499b86189e1128de882df0cb404ec001087605ba01ac035013a48440038dd4813b00d48f8809d050e48dc6df409da3e20cb435686ab011e189a037c3231c1500d6196808f248a062c04180550d5a1aac01a80d104de1024206840f005a00641a2835500de48447088dd71ba200dc1de80df22ae02d404886e904d21fc436f876101360dcc36685db040d01be196808f0d5a1aac01a80d1081a00b413780c900de092404e8743a26a47e204ec24d0cb61aac356832d2182023c206802b081249140c580830002015433280b50dde1f4c3a8852d226a027418d82b308a62ebc2bd8b9d024a136204ec08300aa02d437487f10dbe1aac04786ad0812103c0a1809d1bc635042f991808a5b45446e7406f9bc214b406b9156806b0cb404792450316020c02a86ad0d561d0c01a8061242238440df80b5211610ec6eb806f08191d0e04780010d56035406b91570496007c4244035860e353c35586ad065a023c922818b0106015405a86e90fe21b7c01a852d0c4f092c01686c48b0b00cc04d452da48a020c0c583071a9e015405a86e90fe21b7c32d86ab0d5a0cb486086630c12023c7088db70be62ee40a19157087600cc56f8098806b023c04186ad0d563784123824b049a00b40f1840b1b6a103c20f80350136355a196c5350e860cb4701828923d50cb629a91831bb61d0c13780bd0192387c689852d0a6649140c580830002015435186ab05e62ef431186271bd6037c05a86ef0fa61d443d5831b062e0acc1958331065a367469f91170256073c24e859d0b0946ae24e812aa3071d0c29a8deb0186479c8d55181816a1bc43d687d50c911d0e29a800123021d0c9108ddb05e621d4439918301a51d0e29a8e1f2302376c13e92450316020c02a8743016a037c6f547438a6a)) (q (ReplayFast.packedGroup 6 0x198c32d86ab1a4234a46978d3505e618a45d2909522c6182415d8d2c82af376c6f084331b6e016435686ed0dde1f843e9876b0f560f540ab8dde87ab00046918ddb1bc210cc6bd86ad0a6a0c8c2c18587133613a46ee83d5230d10266ef843d0647198c32d8dd90c120c8c3b34157a2c6166c6ec849d069a0c8c1d2406b807e46fa002c237001207640a58dc90a6a3732000c06b234a01ac324800105120ca416280051afd01ae002806b0dca3602035c00500021ab43558409218219240309211095a055c0c1806b0886165c3788d4b0b5e35d20abc6ab0d5a4304047800500021b140ab8d848d8b1aac356808f00021b140ab8005000201543568d7d1ab2459c6c580df086e02d437687e10ed610ec313834506aa360c1de839f093a12ac2cd8d888d8b001400080551a9635f48b38d8b01be10dc05a86ed0fc21dac21d862700560d141aa8d83077a32c20abc15700561b12204c64924221b94204434f869e35ca3a1cdeb1ba218a46f846498dca192238fc2b9023d1bc600280010d5a196c332818d030601ac6ad859b0b2e16b426a46e58d5a022c00091e28c93001438f44ada4aa35446e84409800a12b21a7c6291ac10c8e6f085f31b6d0ad61f6889c84a737f436a406b831a06446b88d4b1b1100363af875d06710016002800d0d5a01b44cd400d801a01ac1918007239e08948de406b800a1ab4035911b04a509f61988b6c84a7003492286ad0d5647540378e09218210dc20441d384a22a120a3d1311b4d01ae00680050d5a1aac92291cf00d610dc2198147211e10241a091d12182380c1988da6828f1ab435581d280d7378404691e722490036035800d000e375a006c06b000a020c02a86ad0d56188c1a792111aa202d437587f30e061ca43bc827d056a456c0378e012182380c372862904a60fdc005800d081e051c11c8159049a09446a680e701590ad613e862301060154035834f2422354405a86eb0fe61de437487f10dbe001435686ab0c9201bc5838e03011e44d421d82b51a991926424827c8a7312742cd427d8c46020c02a806b069e48446a880b50dde1f4c3d586ed0fc21bdc0028dd51ba609f46b38dd90a7201841e78e0e8a73001424e8bb50b0e2e2213ec539069e48446ea8623010601540358d51016a1bbc3e987ab0dd61fcc3bc8061000a000435686492262369c1a0908f1bee09f48d585868c93484404186ad05660b2c6fd8d610b3603c43a14539869e48446878dd51bc2188c041805500d6354405a86ef0fa61eac37587f30ef2001435686a30d5610fc21d827d1bb6161c1a683f3095212945d48ce70b0618e417882ed0c4a344a1a7c34f0c46020c02a8d4f016a1bc43d687d50dde1f4c3d586ed0fc21bdc0028adf1b9e370c84d8063087a19246e6434f80d62b74002865b0cc60e643048623010601546a780b50dde1f4c3d586ed0fc21dac03586ad15be373c6db8ba3069e14e46e64ba381a2382a56fc22500d52b7642482251b7d188e0c4817f0c462b7a035c00500021ab43558dc11be22b746f48ded087a01ac6e88629079e30cc038899680d70a1c0354add800e36e46f886ad0cc6196c35583990be6182466f8ba30446372c1188629046637ac56e913504d1372e6e8828724453706002808300aa37940c48df1050602d437586ed0dde1bc43f987e10fa61eb438187290ef21bdc3d587d51b8237a46f68dcb242245746e84dcb887a018c6f28df1050606240028db91bce37bc324c587093a19241e785f1076937060028dcb242237026f6c6ad0d5644826ebc2251bad379e00086ad0b36132c24e84b91bd9372e1cc865b0cc618243568db9006a37c26e0c6ad24262ea26b3cd6722b610f47004d67887a37626b2c0b502de1baa689c55721012ed624e80551bb2132c25c8d611bba03c4098811a97131ab43558e171bbe388c86082f32402387213ec0050106388c6ef827d1c3a2c1e1a6825295bf06240c58e08909300148ad46e58d5a1aac04686e511911bce15c8b4a88131ab421680010b2e001409e86bd0d5635940478409226a422c84785ab089e05ec706910f1c2a0f0450b420b82b6082a29cc58719c6127c1cd8dcb07c230da1f5c76902df1fcc3bc4119811e1022059c071133500d62f98ce2800b00d41f58035000204640028289064a0ca416291bb0685001608c9211000a02cc35686ab1c0237948608d5123aa1bca08cc0050d5a00d4000816f0b2e166c24e813d15be212429c908f0b562c1c8b190c922ea1ebc08c8225229104660418055016a1bb43f086f7044a04646b180f111c92c1e32d866509aa46bc6fa4849800a02cc35686ab1c02212486091d495bf02cc03748499a9e1bce00280350d5a00040b7859b093a02cc04180551c02458c25c8d671c0a03c40c381310dc302d48b8811a800b00d4356800102de166c24e85970166020c02a86f300de001c21b8de50dc2188c13b83bf02fe04cc05a86e90dda1fc43f086d50ed601cc002839e8de705bc059803501060154356806f086e0d3c29c876b0fc21bb405a817f0232423c1128d8e8c471ab431146e18b563812311d08f1b2d0d3e21b83990d5a00042cd849d0b2e01543118345069a189c8cd834f0745189e35686ab081b023c2064623886e1ab4000859b093a165c02a839f074a0efc2f98e108a7309dc1408db8816700d405983eb81ba) (q (ReplayFast.packedGroup 6 0x401a8d2f1b9237ac3bc82211b6101ae6d88deb1bb6099c1798db2806b0cf4195807700021ab40d8828b006a34846e6805d0a6a233403582ba806b0a2c195805905762e2401a82e30de606540319114857710cc105808d065a062404186ab095a032405e80cd05761de413686c504910aee00090951a66474c05a86ef0fa61d443d583190b0e0acc24e812b0de50a2e10580011a6a09f63bc827c8417023400086ab1a4a03a43bc820b046f005c01f826d0491082e000909d1a4906c603b8001034e06c40ab8d211b6e074c002915a836301dc333865b017606540de82e1107a1bcc3bc82672311055e03b81a7036210cc333865b02ae082c1708b890de5082e03b843302ae0394044828b0d5a1aac02f80d308120aec1798629000a2e920abc05900ee069c19681890106000441e81d31a8a348c19180db01d210f40ab80b4836300043568d351bc2486c71187790a6a099c6da824f1509069e6198dd080ef0cb4333865b068201dc0d38dc91bd6367402c833101c208dc70e81a305c20f8c6b641a780ee033406083410d5606c42bc81a3034e091c25682630416363c6c982211b19082e333865b05c2051c29885370d46082c19891d904fa1894310832f1a1a357c58c8d3f05da2dda197c22116320ae46ae427d9b9e08846da420b8cce196c17081470a6e36e4688922d16320cbc8ed90831616051c0a189e3014a2caa0d3c6670cb60b841a0832d0d56082c13e8d8f1b2236946ad82b9034d09f60a3818901060cc407091d907de0d3c02b80b50dde1f4c3a8827d0c5236dc1f1c2b9163109f60c48dcf1bc20ae492d420b8d561d0c909922a83630d0413e820b1b72364c8e78def00b206c204ec6ad0d562db45b985350c52388a03bc341065a062404180010d5a02746978dc91bd6387c6ce80590662038403b808d046e38741f18091087e165c42487190fa61bbc1fa80b487c7367435e8d5302f629ca11bc0011a5e01746ce818901061af43569245016a2fdc5bb86e902861fc45088713008205ec0dc80e30b3e0f8c70d409d868208dc366820b104602740008adf1a390276046832d0312020c00086ad0662038404e8dcf1a4246f421f859710921c643e986ef016a015c8bd91631abd02760708331011a062404186ad00b214b421980b50dd21fc4389809d087e21242cb409d8312020c0708059086602d437687e10ed60004356843f0b36127404e8d1722c645dc696452d80b20384198808d0312020c00086ad1a6a10fc2cb859b093a212438b87190fc21f4c37b86ef016a10bc29680f10e3d21262ce80e3007e01740dc815917e602a2411c579065a062404186bd0d5a05ec25680d10b2e166c2ce849d1046363c6d291d11a7a016406d80b5013a1bb46ad87e122c61dac8bb8d9a90470624041833101c22b746a0815b1046212256ec18901060164424815b1aae10cc04e80b51a6e1bb48cb87e1069a17cc3b583a490931ab43558bb484170d041058adf00021ab468e90952431082e25680c9017a1af40bd9143000234741058d328d9b0d041968db91b26473c6f88059036237bc36680590312020c3568d4901b202d437687e10ed612b4068859b093a02746b1916322f112b604686ab228e091a0d8c32d0312020c356853517ee266c0d981b10b0602d48ef87aa846f0d04145884904fa06fc02e82370112038c37242378682212435e826902f62b74256827d06820cb4356843f0b2e167411b4add9b2236a46a24a7382b628420dfc0010d5634d46918d1d0c520bcc0df48498d561d0c9098bbc907b20f40e98c32907b09a4333865b05c200043568d231ba236dc6ef8d610a6a0ae44248a72895b363c8b68d4080ef376c1798deb068236741988b76800b00fc61982f30d5a423c1968189010614d46e68059000a1fcc375874d107a02d42568077052a1de41338a9080ef017417980ed0d562dcc1f68b67234e01da256d0ab00ba03b4356908f065a062432d86650656496c159913d095920f6356908f085e385c1e890b8800b020c3818729160e00120e9c2f3065a062404186ad0d5609a40e98add04a2036c542883d151a14d41f78dcd016a076491341d380021ab484a81d31a2930ce17986ad211e00046928def0a6a1de41338dab150a09548af8d4897e7113c03c46cd80022b7c692423780b2062404186bd0d5609a40bd8cb105e6076466f8c330d9a34f412880db151a08dc1f78bf28d9b343c1798c330d7a1aac1988d9916e61b341f6804316ce0f6c2154d0f800234748b68d1499bf00048e58d249963062404186ad0d5637446a28d9102b6036c1988bb583722834502871907de47b25d1c6ef016909f61a0827d15be1af4134817b17460bcc5da8c330a6a368c8b68d5498671ab45b68a850662094469e4bb58d5a364c6a48def02b614d44f74ba38d5a37446a28d911bbe056c1988535140909f600086ad1a46349468e909505e609f25c4c03f21412c1e126915e95bf00fc02e91be95bb09a43568d491aaa14d454288498d9a1de602190a08ecf05640a246f380021ab46908d17212a1bca105c20b1a291bc6000909522b6348a0d3c2f3034d0c8e1918dde8dcb10fc06940358cb6198c30480010d5a348469a8d2d212a00d2362c01700e91b068c5809a8c93018c36044ad8a6a445c15c8dcc87e3017c8a143d587e2467a15dc0010d5a) (ReplayFast.packedGroup 6 0xc5e1fa83170a630d3c7e8452d8baa00ba1f7c2af1f5d0c5e1fa814b0a5a017c18b805903b20fbc7278f4301ee04940948f6103463db4198818301be021413a84a702b214c43f987290472093c1578f4e8a631bac38a80b5036a10d40998f67097e3daa253d25f22310fbe0ec808504ea0bcc11e87290fe61d34112818904ea0fbc72d4317810a09d402f8f571efe0624179833101ee049405d83170fe61c0c394823d095a00243b343178e9a0c5a11bc0e5011208dc0ac84a68a5b48a40a544a7815241dc0e5440980be065409243f587b6052a1f1c0db04a2056c00143db81ee017c8b5812480070214179823d0e5e1eb437382370006025a11bc08503120bcc11b8144873b00fc02f91be841747d411d414b8296082c7f590191eca4014139808303b20af47ca80e115be3be4128815b04721cbc3d686e7012e00c4197c03b06470f6c82242bd84420ade3bc8fc08417082c7af8fd71ff63cac041818905e609fc0ec82b907c5082e56f820b056e08848e08fae856f09d404281d9056e3c0c763818905e6036c128823d0e5e1eb43738709057a3c2c0ad80970006051215ec77904423c5215bc1d9010a09d40c682b9043e0adc7688f4304a20cc411c87290fe61d3418c42b7857206340ec808504ea0bcc11e87290fe61d3492d8221066209f67bb82af1f1d087e10f82212142010c7a7421f857206340ec808504ea0bcc1f1420b84ea01747e88f571e3e3b94042818905e603c4128823b0e5e1eb4384814502b647347bf414b82960c8a0eec5b70399052e13e820b1fae3f4473d8f571e3e09d404282f300aa037c0c480f10516027415e82b7094e052c0a285290aa60e747bf812d066205740ee8ff5043e1cac39487e10fe61bdc38a88e524a606ea10fc08504ea0fd20eec0f1010a37146e38533065e08f411d81dd043d0e760ac852901be0154042827501ca12b439587290fc21fcc37b86eb073a02d47fa842d0332102429c811a873b1ca43f9874d0dd61cac3f086f7073912b60428089047a08ec0eb824d23263e92197c72b0e521f843f986f70dd60cbc08d44a785e6021413a87070fa61cb41fac23d03ae0abc7d2428b81e2062406f805505e6021413a828b029605140ac83f51fea129c0968f7f01ca1022253c18900aa0bcc042827524121be437b87d30fc21cb43a7823b0522496a204c13105763fca1fac3f5023e1bec0e9831a87eb15fc8b9831a8517015404287050e0e1f843e986f70e5a482411d812d049a457c7bf420b84160a2a1f7c331062d0a2e145827f010606241f7834f1ff50aee0cc85ad039509f6191827d0a520aec1058fd71fa239ec7ab8f1f1dca09d404282f301be0624078803304a208ec39587290e5e1f843f987ad0dee1bac3a686e7012e05640ad8f7f073a423c7fa43b78b5e07321cec0df00aa09d405a857f062e046c1958131039a16dc7f942bb85760c8c0418189073a3f5c7e88ee504ea0bcc12883d504750e760c4808300b209fc1fa8e8f1ff63cac77782f303b203c406b8033047a1cac39487e10fe61b1c37b871d0dd6003c08f8211016a0d141ce849d0be210b48108063076d0fd613f818901060d3c1f7c2f303b20f8e11e83d5a43a1ca21a7c2251d090cbe2bf80b486473fac80c82ed844a3a9a13ec27d05773d5c145ce4f044a3d7a13ec2bb010606241458189010609fc13e8ffb1e560bcc0ec80f1029608de11b823c84fb09fc13e832b044a06240418e851c7e0bcc92d80f1242e052a13ec27d044a3a141798afc84fb09fc0c48083044a0a447428e3f05e603c413e42bb85763d5c15c8f028577020c0c4820b05173f5c7e88f1f1dca09d417980f104a209f60a5823b046f47fc383420b85723cac1128e3e83a71eb43a941bfa01e069e1128e9a813b3f8415c8f32800b001404e81a700ed06c604080db04b600e404b409d800a44a40028001036202749088341000a069c0008d251a3a0cc40008d231a4a471c68a826904a22a920d8c1a71a510276002809d034f03e48b59100813b000469091371a4901de0008d2680df01748a14005800a48441ea8077000a01bc0008d2901d2027203bc06f00ee03a4002809d80c2450a03bc06f000a4844356908f0de101be0028061000201bc69480eb230a00041f28d2880df0d04002921100de37ac6ce8ddb0662129a03ac1e1040d01be002834100de01848e4406fa42200040df8d2480d70ea426a4005800a35e46be80011a3203ac11091611aed0016002806b1b7e37940008d290ef208846d7406b800a380c0418d9702fe47546f28d9701c236fc02c8273016a1bac3f9872900de0004694805d01d60f9403a80791baa004c035407584e60004694805d03b218a411c824f04a236bc6a68043237d01ae075805d0d560f948b0823700f100d602e804300f100163568077211e01dc00080051a5e01d40008d2f0ef201aa002c03500ee00040d881a7000a0274699807581d2017404686ab0ef208dc03a409d88660cb40c486ad0cce196c29a8147119e0b840ca91cd010602740abc0e5227d027635688cd095a474c05e80b5039e1bbc2ce87d30f56160a002c077034e00d40d886ad0cce196c35586f102ae377c179862903a602745d291db041600120abc077006a199c32d853522b6051c6db81570417065417041a78416069a0d8c0011a6a09f46f8403580ee))))) (q (q (q (ReplayFast.packedGroup 6 0x45020dac17f0e5a1c6484f81b483731c4c0dc41bf85ae088413e8225044247dc0df47c99c621d368e08ede8e070acc8db44ad855e3bd21f7c4c70f810f561578e6c86b306848e1432f832e072216fc1e70bc90b5e16f8f7f05ae09c40708adf1dca09440ad832e86af039c21280aa869f0d4c1c9432f863647047d2431b8072075c18cc09723e608e216fd1f705af39ec11384ac847b03b40e5423b8d761d7419b40b586b20d5c3374003800a02d4159823b00060b5a105c22307c5000e11d80031ffe08841f74003800608ec13982df000a02d415981d9047a1cb491d820b06323d92105c23b000a02d415981d904e60b7c11e822504424894373872d2476000c105832f1f1e0c6c817420b84163a9a197c34f01b609441ea8f951f82056c021832f012d0f563818331055e3dda1a7ced71df20c6e1988702847b08e411e82511da1000e11d800305db08841128faf0ef23a1215ec0ed08c10ade1768126843f119c1b48484800708ec16f8005016a0acc10f8003044208947a787791c9d000e0ec8273047a1cb491d8221044a000c15b8ea68007089411081d90e060cac1488297000606fe73682af037d000e85490a102b2010c0018ede843f08ec16f8005016a0acc15e8f651e06087c11b42bd83b209cc11e872d2476089418d82bd1d4d0c6e13982f303120c6a11ec23d04720bcc1288ef885bf08ec00280b505be0acc16bd0191ebe06247fd82f304f6076416b42df95be08ec1a7823b15be001416f80b486333d0c198818306310bb634782d885bf0bb415981d904e6089472782f303120b5e1ea823c85170b5c33082de8477001405a82b31eae3fac7e88fd705e609ec0c4828b1dca09441ea823a85173d5c7f581891fa209ec1798fd7000a02d41598adf1cf60a2c7bf8331062a1d348c8823d03ae12b67d282af1fc10a2e7ab828b1e3e06540c482f302e6039413d81c9095a0cac396923b0629000e13d80028d83020436047c781b246323e0c0632165134626884d28f7f0d6c85a47b7810a481a3dac08124191ebe2ba90c48f5b15cc8614585810216123d5c0012129001e00387ae80e70154039462d8d4a18b2315c6a50c55178e33985e28bcb19cc2f241458106051204dc081013508e604282388743016c1d040978102025a1cfc05b073d0e9602d83a48747016c1d1421180b2084208fc057023d046e02b811a823b015c08e43f3810e0fca1fbc08707ed02660408098891319d4244448d8cea1232245c6750915121e33a8486847b021411e43f9810e0fe234bc6710d2d0bd635482f48a7b1a9c29e453b8d4e14ea3d3c6a720e50be635482f885ef1aa417b469b8ce21a6a242c675090908ee042823a8bcf19cc2f345df8ce6177a2f0c6730bc11e563f487948f4b1fa43df471b8ff21c6a3bec7f90ef91cce3fc87328e171fe438546c78fc21b1a3cdc7f11ad51dde3f887d08ebf1fc43bb475d8ebe1d723a5c75f0e951cde3af87368e4f1d7c39347118ebe1c42380c75f0e011e663db87b48f1f1edc3d247858f6e1e3a3c0c7b70f011dd63db87748e1f1edc387477f8fb21f3a3b9c7d90f911dae3ec877e8ecf1f643b947658fb21f02367c8030d9d077e40181de8eab200c3e5475390061f1a235c75508d51d463aa87d68e9f1d543cd47438eaa1d92397c7ad0fa91ca63e987aa8e3f1f4c3cc47198fa61c62361c7f30d851aee40086ba8e3b1ffc35d471b8fee1aea38ac7f50d751c263fe86ba8e0f1fec35d46598fbe1962367c7db0cb115863d3856088d71e1423541df8e36077a007c6cf001d1b1e363800e8d871b0c007470385e6062413d83148df703c402b91548df31a9c90246f7832e4412379c68721f11bc604690d2880b023c20240af811202ba055c0890155085e0308216880f023c203440b811e102a318c6ab0c61086e030821a8433018410c421d80c20872125c08d049509160468244848f023412346ef811a41fa124c08d0491150e35685428c6b1aac31a45458d5a15122a3c6ad0a8d150635685408763018c1d8412580be0492095c05f025501f602e807c8153022405440a78112029a056c089015904a602f8128824f017c09346338d5618ca317c6ab0c5d01e602e8078820b022c0824151811605420a7c08b029d055604581548a931ab42a443b380c60eca1dac06307690ebe03183ae8ddb00048dc46eb86b642ba374c06120cd1b360008d348d8b00046994621800234c22d6c0011a5d161e0008d2c8aff000469545398002349229bc0011a4514ce0008d20894f000468f43f5800234721cec0011a2d0c8e0008d148297000468c4149800234a205ac14b016a3fac80c8f65200a09cc04181d924523e5407081491df209440ad82390e5e1eb43738097006200cc01d83231d4d052680c839d05d902d60a583f5016a05247af8e8f1fae3fec777827f03b2035c07b900f08123e1c0ad800304aa0f8e1578fba862f04cc0db4149a45205247ab8237844a393a0a4c149069e0764112820b84ea396c1f18e308293020c13a8fd11cf63dfc77282f301be056c0198251041502d61fa814b062e3d7c7478fd71ff6020c0c482f300aa09fc0ec823d0e521cbc3f987ad0dd61c54384900f046e3e1c06e80b501ee0374041805f024a04a40d184a72052056421a8149204215f425f81b70266409a11bc05f032a049400a80ef046d) (ReplayFast.packedGroup 6 0x1bdc0618025042e02dc009808d1f3e3ea411287831cc51bde0618025042e023437b8ddb011a376237bc0b70ded1e0e30c80788c4b36a46ea8d7f05d223b43c180c3004a085c12680b70026023404582070c4a20d44328dc1213a372c46381431b49189612680250026081c3124dc1811a022c7a38dc906763702312c63f011a023c31980c3004a085c17e80b70026022c0fb8f471f5e3e7c7d988670c4a17843e2873704ba089484e8e629b9715946d74da9818603046d48dca90cf152c17e86a90ce2219c464867d0aca158c2b38d91113619045c44da981120cec6d482f31bae0abc6e84ddb9ce6089c7e64dd9844608847404dd784aa093c7764dd59b8e1afa6e9c0c50182023c0458d970b3215126d4cdd3055e36a26e9c089011609541278ecc9ba33b741288fb69b9f16fc2f04dcd8466239a6e5c32906813726044808d1db6056c7b84dc78186030404783290009232646488368f07022404587831b8b15bc0e2817a8f07030c06280c10036023c0458783101615d4050833b000a1afa686c5551a19215e33e86988f07215c32082fd0d5219c40878dc31a1a205443184fb0f061c1a686c67109e61c7438387851a19370e338880d10b622948ee908690af156c2ab810f1149202e17e86a90ce2202c42b8897210e1f9c6cd87070aaa043c4494d9b811e023431d863f1b3537067d68f1105723e7a6dfc4f51b73119c2434da7811e022c2b28da69b6f193c2434db58d0643826d9c46509c6121a6d8c55d0d06045c27184af21ae121a6d7c0230026044a6d5c5bf04660fb43164da9811202340458ecb1e8e09447a44da788de151a6d2ce4904463d426d1c7090eca177a6cec20104d50bd635482fd05e9366e44d81a7113123260a188c89b331d1439f46d38da61fba6c9c08f011a18ec31f8d9310cd365e047808b08ea151a6c9c1a710c9364645484f311a9363617d8d8c9b1f216c27988629b1b19f414e830921d1360e36884869b031a1c3504d7f804603040924d139a261c1a6becd27090935de3de871b0ca217826bac28503d2086217ac63b04661c548da82f49ae707bc0f8866e9ae3078410c4d6d8be60e8a6b5c0f10dc1359e0ce814e9ac716dc28f4d6183c609126afd07b0d2d357618083369aaf017c6ab4d5b8b7e17926acc05104f11d3e283874f0db9355e03184d69aab14d41f94145830e03c40a24d538f321c726a8c08d050e034a6a6c289042d1b8602b86e09a9701440174d498ba23516346866e872f11041cb4d4193d60c0c5b44d3f8b7a178269ec46509ba121a3a9c7530f7534de2de91949a6b15ac35f4d338ad6126a698c4750a8534be07c814e9a5b11bc87d4d2b88de126a1cbc35b07610e361c68019072d02ae07380aa8843012c2108355071d34a633585ee9a4f1e1438e4d258a9a168a691c4010ff52db631b8b6c9a431e243de85df0caa121268fc68f09b1347634782da9a330e1c2f74d178b9218ba68ac70f0e39344e3c584869a230a1c1924d0f8f621ecc3c48d0d8fce121c327869499bf17342e5802e996313cc2434c338352169a5f9c46f0a8129ce2a78a72976b47bc19b47838fce41aa12fc7830e6e097a5d2c6bb0c961a525c4d1dd0d292db6043808515092c1e18181af02cd2b763f38694950b16fc3164a7388ce14f2050c5750142034c044817a91cb159c2a348cd86a60f241d74849809602a241ed1990ed11b960cc80ed0dc9208e8a686de862b173c31741d384ea0cc48f081d30629200e06d841100761b02400c80120460f0480e4801877a0efc80f47ff833603fc0a747fd833604923fdc4750ac616242a047f981f2064c3fbc16d029d082e1a984cb04151fd60d285988a5b175c29647f38bb219ba3f8c5730d7d1fa61af835d0cdd1f860cb83248ef7021413d877a82ef109c0bb80a8813b027481747df887a0ec23edc46d09351f661e683b48faf0a7c15847d580be068406947d380e61f4690580988f9316bc0e7474d8346049237bc013213914c602380a687c703340e443d581a2118218dc5710d7d0c6608980fb05610bb62e7863485af142c23690fa80630d1c1cf4003800600c480742d5824e00ac1d74031800600c47ff4279816a0e4a11bc55b0d7506fe16a82d10cdd069e2e486348063000c7b082d703b209cc0d38251000606fc0ad86f7006200ec74d9107206d069e0018ef505ae000c56f81a6841711141d741b5a0c210e482f40038a62000c7eb8f5f1ff63bbc13c81b51f0e056c06c83e304aa0c6a0dad1f7041500c601980d70631000e298800305ae0bb401891cb046d00c6112803123963a12018c1b50e9a038413980311c6209440ad831b07a900c601891648e9b076413986f71c621d3413981d90dee04bc8638efe836b076413982210f9206d43e9874d007646bc8838f388e9b46bc76341b584e6076411080e10fa206d43a647c98dee1f223e9d1af1c7d1f460708e31036b09440ad81b504711bde070815b04a20c62176c2d704e614c400182ed1eb63b447a1825101b608dc3bc86f71e9e056418d42ed85ae06fc1768f828f9f1a7c17542d79eae0b5c7e8453195be14c47eb820b84163a3a3e5c43d075d1c4e21e84608a632b7c38985308e5702f405d83248e272b7c3898221044a0f5237dc0e702f2109c05441b58e5606d48b782b30df51cb60f282068e270b5c7ab427d8f36)) (q (ReplayFast.packedGroup 6 0x4214089486f80be017472182b91d5520264418809036621da433c5690d7d2196031805f00ba3cc474c812d1f19218e11282231f6921861008d290561216e030805f053e0b72428d0e7066d038e1a383bb073d00fe01f80e287bb01141ee484fa1620ec2426c27701b645fa3a8c18701e2047a398c4770e5f0d8c33746458a7e4262149c1711a5d06360c6811e81c7038c03c4239810e18a40ec829304721cc43a8864485270a4c39786448f472ed434d477f8efe1e8a425c12705c1211e3f287bd0bbd211623688438d1e19ba40ec63d103920de020807a905b0db4414c5bf0bbd20761b585de9037100421547818f021f0a40ac68f099d204631f830103ee0a44130480b809602ba176c08f011a0bb237bce771fba0ef47ef45a59f9e3f843148fe68a93226c001407f8ce213f42ac8b88800721d4437800300fe2144432883b0c4a21942a481430dee1a842d28dcd011a022c7ac46f78046004c28b81128a9318942a445a5811e023432e86348a93202c46885630126023c04585450a8e230c456857908c636c440d42578aba36ca001c00300ff01fc476409d84b63b9a001c625018a02dc12b8003013a1bdc2d28d810a261524230480d83ee179a2d2c62504ae000c04e86f70d52371c42388b511420bf42d288110aaa19d4044808b101a201423381a9116215a40bd481189ea20422d2d0850b4920362aa86751a251bde06280c1011202346d386f3108e164c77b900304a2404a04ec00304ae18946d78da70de620b406280c1011622c42c9881c8007031405b808f011615e400185450ace1bda001c2570c4a008c009809d10522054406808f011602340018023002614d408980c1016e022c37988b5105a213c4084829818202dc046808b105236bc3798847116a20b440881cb0466050c0d68f3e9053008c009881591621bcc089409d902a37542ba8625101a027443742b58c7236aa04ecd7f018603040478329013a239c15a88d0902b023c04686328a27144c6c0425784ae20a42bc8815011e022c2b48544905320a443745498aea1522414c49d0c4a35fc06280c301820ca42cc808d01163d8c81982f31036045c7944257893a189406280c10116095c2c988151ec623440a1883a90430d34365481d82863d8a40ac8d90af62342406c0c3004a085a12bc49d0c4a369c40a82570d42152406280b70def186c230454987c2023c04480270026185c1c9842a84af189424e88150d42136c6d3886f0d060a743548089004e004c046854b0ace186c1c78257110a212c41988a5112e0da404a867508ca1bdc774823311a9095e2b3854b1b4e1aa42a4881d108a210c17f8675109a095a2a4c5670a96189424e88151b4e1aa40478089011a0bf42d2880d0a9219a431a8821105222a404a82331dcd20362b385a505fa152c6d386a91042224a2a4c08b011e15242bc85670b4a0bf42a586250d42369c3548089011a20dc4148095101a19cc6a188a70466069c454480d89b620140d6880c906f159c2d2854b104319d412b4815818a0304047808b0cbe16642a448059aa6168a12bcd271a79024e2888d8080ff21bc6bf8dc70c4a214403f8093100a369c41d82571a6a231212bc6710186022404680250116154c0a1829d05fa1aa47ac8ecf1e02095c35d874b05ee0ae410b8f529017369c46848079d9e09547a5480590a201fc3128daf0127043c43288a510c60a7433e86710d52023c046881509f6024c2a585750ad2225c46284670dee235411983ed1ffd1bde047808d034e18d446985bb06de196632c80a18f0a1212049c865114a2054431867d1ba61a64462407f90a201fc04980a11b4e0bf433886a9011e02340878831100a153484387e50e3618ec31f8837034e20d2050c0930ce2023c045883b0142152c2aa854d101a228c8438d970a8a151c3f188a10af2118c3c990d48143167417e86a90142201c27986f6900f023c0468dc30c7618fc45481a7114d1bde0d48da90f32169a050c59d05fa1aa406280c30182006c04580a1101619046868dc28b4b19046cd40938b3a0bf433886a91b2620840878d8f10b6155438e87850f32201c2aa808901160bd40d4817b0ad2024a17ac5550b4d024e6df886080ff1894433807f10b6369c430814302b2167406080b70116213c403407f9afe189442888670ab201fc338885105fa1aa431f871b0fca421c40d407f8cfa15642ce82fd0ce21aa4047808900fe023404588dd0e3a1c6c3cc87e5210e1a5426d84fd09ce024c37b81a7114e221c45b8da708da231c87d8143113202547674093853a156411982f51eb23c9c7738fff06260c44049815b1ad610c42d246f789b60564044808b1b2222ec4448da708da232487d86f71d9d23760478089011a190431d8d9b11b6069c4548571070e10aa433c55910a20bf433886a90c4a371c279886711ba19f434a87e50e3618fc46d48dd9b263432433c4f30ab2056443780c3004a085c047808d034e0bf433886a9011641ac3f2871b0c76182c35f88dd10ce083c7a94da985fa19c435487ed0e3a41ac6c9484f839606b47a046258c4a226c428484d811e023431e8639109a069c42748958abe154c44a4d9d811202346ce4da58a2a126a44dc089011a09a2312c62510e92196044808b1b8901ae345806a8f0710cc8c0472f8e5e478237bc095113518966d48625055e) (q (ReplayFast.packedGroup 6 0x387c26b4eed835e06ac4ce4ee98d161822084c08f08e6126c1aa8109005d36966d28a089dcf13f4280895e9dcb1fe42dc4edf861238c276ec011111d3b6e86d82f89daf033c092477b8cf61dea658c4f319621a6a768c477005d3b3e9078694950b18dc5424ecd8cfa1a5a765c64d0d2932c63f2878919613a1635285c50cf21f747424ec78d0e133a75bc48b1d631e143e14eab8cd219742674ea7833603fc0a84e8f89c22e22742c7e50d2d39ee38d8e738fca1a6a736c1af02d5398668a816a9b0f13d46c34e5f89ce13f460d4e4f88f219ba68fc4790242347a724cd210fc9390e8f786969c7f0db48664e3b835e38c65da906a8407080c2f74def8326034a6dfc3cf07c2135a6d8c7e50d2936960d6894e904b00444124d93835e05926c5c1e9050a092a617c4f109e613746174d8789e213744ac4d8589ce25e23bdc4e7171106260c4877a909b0204426431781ba0c5a6bdc2ff1bdd35e62a78dbe905b18dc416481b8ace206a6b6c4371ad9356e2328db08f6f09ec3db47b580661ed269ec56b1b49238e0cf8dd6915f065409347fd8c6e356a381c5551a79161607f87fc82ef03940bb432981ae1612139c0830d561ab40438d87218236140428d7b242235e46c586630cb6238a00fc6ad02aa00ac3558153019e10340ce8004803b007c35580c904960074063910122ce017c02e839d029603c4031858700421ab4065840d0b5a10bc6c980610a6609cc45786c50b3612740c38005233a46a438183289c4719c484346fb808e1bea377c2850ddd238e2f9860911c5233622284b9119938863f386969c3f20549144e1d8a16126a70dc51508de34ca70cc1f70c7e34fa70bc1f70c7e08ac69f87238f7a1c8a70ac1e10435384e33682dc815b039c0564e11834a165a6a0cd4105f60bfc5004e0f948a0bfc5ce4e0d8f12121a705c54f0aba156c51148fb91f623dc27b89089c131a3c34683b29c0b310c1b58c7e98fb32941b78c7c9c0701040e84e01937a271c1b789be9bf7078c1034df780e226ca6fac46f0a8537c60cf8d2e9bdf154c8794ded8cde02d46f5c5d3005d371e1a987ca90ef21dc1128dc682af06540ab43ff8baa0ffc3174de98ade1afa398c29f0e61379e27184e909de326a6f2c07d00f602fc00c83ae9bc318f42ef4ddf8cf216f442386969bbb18f483e4ddb8a9e119c2424dd38fca153c2338dd29aa7354c2d34dd98a52164a6ebc53f02a11b860c080e10dc1375621386be9ba71e242424dd188fe19ba6e6c2210671372e0c784ab023537268cc80969b8f088c7dc4dc580ee35aa457c5790196031c031805f00ba008400e86650cb61ab41ce86272202136425587ab115d370e3f5869a9b37366c35f4dc1846641a26cbc6d10d35234e2bd88c08b6316c474c83c1206916c61df83bb1d2d00462d8801d0022234c2b78d969b7319ec34a4dab803a004408948d38b621af41dc80cb0172234c2304da9835e169a6cdc0c7017205d40e54d978ad6044a6c8cfe3044a40422d8c05d0b6201dc35f4d438c421afa2d8cd430b61363e06580c90042189c89c80049a8715e406580c700be0174010801d0d7e189c8809169115b001405885388b630ee445685b11b1e36441de83bf1a86365c2d490529a87350c6c74d919b1e22b42d88d910b52350a6c8c0010772018c82d83c120a2364435f4d978042004424c856d071d363e45685b11b1e425c06580c700c6017c332865b0d5a13542cd4d9380ba14e26c7c3b900c6017475d8eb707763ac46c78d91804200442118499071d16c645685ab0b62363e02e86c50d7d35fe2a78db89ad716c435f4d4380021afa694c7e50f12123246ac6950d9e1f8a456c3b9115a032c05c88d508c1349e2df86370bc1234e2b888d291cf19a432e84d491bb149c46cc4950d7d235618d88d3803a004443a48c984423a423e3c0830f8d230e2de85de917722ec11182271fb122ee7d388b9844a3ef245bc49d0b3122d66b283f291670d341f948b18aca1afa456c0cb018e017435685970d8922a61078f1c901b18fc40648a786da3a5a452c4650909228e34482e510b5225e2518f0e90ef3e8c1138fd490df08841118e9085cf0b9c43788770196031c031805f0b32225c2cb48999e2e39bc0968f7891033c840968f8090f7018402f805d1cc204c4787486f8196031c343859885cf21dc43d82e710de01847fb8225205521ee43b82e710f621bc02f80611e460894797487b85ce128c43b886f00c2018c7f88225204921be031805f00ba3aec72184a31d6d0b9e02f887700c6135c440805d116622644518ebb05ce21ec40780c7017201740d981cf1cbd0b9e02f805d1c860b9c407885d025e21bc19d8e5e914721dc440889900be018c26b88a305ce217410786111171228e02f887700c6135c459887b1146203c06380b900be06cc0e78f0c9147017c43b806309ae21ec45980c70172073c40781b302623e7244cc05f00c6135c030805d1fee39fc7918131101d220643b805d11323a7c43b889900be018c26b9041207e3cdc1df84a30c362202450c8b9041e217244cc0cb018e018c02f85990b2e1a1c44bc47509a9224e74e812f1c7521de1f088770196031c2cb86ad019602e4871846090ef21dc02e86c507c2032c05c831b08c1221e0968f9291071ebc35f487787c2017436280cb01720074008846110eb) (ReplayFast.packedGroup 6 0xc2417d8e30821310840258edd0ae6125c08448d391ae234c46751438d1e11e4153866ea08b404481bd045206d45065e68bdb06d22f9240ac8150d1e44fe33682d89cbf397c5e58be309e22ff272fce5f09ee13cc5e25011989232b42788cf89ba730246028be517ee374c87a4d87a06240441988f909837361c60d513d933615ec4c951399fa6218c744513781f603f433751318aea10aa894d0850d7e15a4202512582021352890c05f018e0c94145511b88fa150a7c3c58f02461362663c67b0cf2331a5eec2010bdd2aa64cd84f9186d137e5ee8aa909f2137c4a44bdd97ba2f0427689469edb3db47c34aa99286138c5e1497989ee25e2489caa909ee13ec4894aa99552140c48b4c23984613dc27d89629847308c2818980a22f445c27b911989f6259a88bcc2712f3140c4c24959a22e256427b850312f1256688b8c2709f6256288bc4e109d6309a88ad11509c213ec48c5115958a13bc48b506788ce153c833510f936613e46245105a21e44548825113a22644544b384df1325445627c84e31861444e6138c8d09da2612887cc8b130613b4612510592ca137c4c850f9959a2b5c2718924a1e713543a684ce9f9716fc40e483f802220fa316c23107d218b2193c0bd01760c9a7e3cfb11f8e18a47e550e987da316a873d0270d29438608b8f34a1bb116460c50db83ea41d286bc3651bbd11561b78454a0cf419c38a50d395da098283ac2eb0561166e05f859a98cf319c2a7855118a9319e648855b18cd11561b68c16888f115422380d2996f26742778cb68eff1dfc83a50cd89ce433234ccca319ba1a644d44db39b6641ba866c50113151dee338877a9daf41fc76b50198d4a154480c50c98d1619bc6f5c5d11bd5431627789a4a18713ec4d24f658cfa3d9285cc051072200b41034ded8d1637b26d9c7e50f1236ca7b2c5bf0c6e3d926e1cdc30bc142a631b90a8895f11a425750b58e661d62859c4770ba23e92857ceb11bb542ae3af86de9b871d946e14dcf83ee373c34d50a98d2a373e83d8dce931313ec27089889b07360c34a44af8d06045c2bd84ae8a770dbc85444af895e14ea854c36d181d2e8e5d187290b01428666b854f1939427e2aa854d1925426e1b68c56a12b013403a5061821e324a82fc555158d18ae2df862a9fd71a940f3882895db1cdc3e244af9fd612ba55dcabb15d91e56234857b0f2a1be277bc6731ded3dde1b78f769837417c60d84e912ad30ae8308c2b09c62572849c0cf08c1421e1489062a10711dc8444f23841e3c8a840c30103663d3e7a786baa0ff110c08c507388ee19ba833c79d0a7520160d98804a0c3137c27c8988a0bf139427f8978a0a711a42bd90d4a0a31a946854e8f8886101a3b5c67b1d1d121623383ed09e20da424284150ed61e323d3c4670f4d3fee00b802d071d35162e38d4495cf1a947fd4ab995ce18e431d8ab895cf31bc3208ae6a08b13cc27b84fb12b9323e35386a5191d40fe86084cea06f327427e8c26a06732746cbc501130912266cb8488a05f48a4849502b8aaa153c66a4e5f9cbe2f7a814c2910669397e27e8bc0985f40ac6178e5f205140ae819902f205540d62a68c90a067321c64d84eb183d40be27084f7185540ae61c84df197540a664584e51849409e33e867916b9409628084e709fa256280fd01f09de140c615501f92ba13ac4c4501d8cfa19ec5894ed7a182046476b84d8974b1fbc5d250198e2a1e7483a501386aa101a802d0050c7218ec561500595f219046414f5789fe3d5a801d0030c7218ec560500395ee19046404fff83860d027fdc6a719cd3fd638d875906713fce2aa854d191d1e862ac855714551e563d0879521a93fc61aa840a9d8f11b47634feb8f2a1e826c9c5591b253b1e2868ec69faf1a342e9866e949b293466a855314ad29362a6855914993f56038813a9fa319a432f8fd0940b28142a68a069fa3084c3044fcd8ce22e227e0c49b1f770d946af4fb7a0f61a527d9c3551f5f013c1c84fad8cf231fa7d4c3650ff93e96345866e9f4718dc31d89c69eb718dc7ad4f9f9f3e28b42ab8a569f3f157c2ac8c7098d731ac2ab8559144d3e567ca8bd30abe281a7cac5570ab227fa635cc6b0abe29427c9cf9318e6157c52c4f938aae15645174f879926154462b4ac7958e15345644d5f8c6e357c4144f838c7e1c6a7bbc829014302843e14f7188760462669c54f0aaa334a6bec63d06de35f27b0c43b1ec13db62a7855b18d13dae3d2875a9ecf0dbc6904f6583ee41f27b0c45302313d7e53d8ad9022e249a7adc63b15393c5678a87c28beb0e6c27586950fd61dcc2fa4f598b7a19e483e4f578366354a7a8c68d05b93d3e3ae91269e9711d440a4d7d8cea35f27a4c09102d53d1e3c8870102753d0e34583a9099d1e060d59126882f105c3c085e49e8319e434b4f3f809202ba397c3610e5d2aee31b8aba98ef025420b4aed95da18fc31e8abe95db2bb43208c76957718ec31c8aba9e7317bc30c838e94673ce479f8a1f0aae28ca79fc5590abe313279cc55b0aaa15745124f33809202a2798ca3b0abe3152797cbcf0abe2802795c1af04753ca631c863718d53c9e07380a89e3f18e431b8a269e2b1e142464f0d86c61762785c1af1d9d3c0e21d84069e0318f46ef4ef988ce3a1277bc6a50b7e18dc77ac1e70bc13bbe275895e9c3f)))) (q (q (ReplayFast.packedGroup 6 0x6b4508522fa45e29640d589a4a45f06cc0d7890aa45b015c02c82c2a4571004472522781ee04a2911c1a10255162e2c5843b0a8134962bd8d248da31b446dc52218aba12327a3cf4709194876336866109a52b26564891d09e6245a88acacd15d213d44924ac98a0213ec56450f9a22a43e290dc43b0c5d48662018540a42f11e426a521385c61f5a871c6ad21c539ee338855f060639ea81fd0ad207d1b96372843d099d05460b881508fa707ac10d434d886a038a123c42f069a0e7a122c3c108221f4a0f8c247048a07c431743178b3e061418b513381fe238a78bc5c90c6137d62b28df48ec704b478b43738ec60dca79bd13304213a7e2ab871a910f3cdc4438e9ea41f1a3c46045a18aae1682906c1430df1482e2a68559105d48260798486a40f0a7415f473f8fba1cfc16141e783ce3782902c63f1b854806030805f0cd6197416e51ff8aba3f328fcce770be63a623a9c7530bf147d62328d82a3e30a7418482bea3df1a3442d4d938606364a8f6c0a5226118ae31b862a905318dc414421f8ac6087a0a6c569029934ae2b28d2aa3d703dc4574d9ba18200126c7cd8f1b35479e6c786be8f07021c3c141d38306074a7c1c6731f0535de3398d76a3c7154438350cb809e432c08951df8356437a8edc5150b71476637d826c976b2ed434b50df8aa6119c24390df1af547560d785590b45474e31886ef0c114746044808f0855473e09084d52272134a8e6c12105b947261ab9162a37f0b2433751bd8cd6197416d51bb834a0c920e1c43b08c1027e04f81c3040209b23bdc5570ef546e66888197033a05ea8d4c40b000945de8bb8c08a33f3f6c1118e94a0e717348cf50118d1e41ca7d5c17b020e3eaa6d6c29f1a91070e08781c308a646a20e1c1c31b5a40446f486ab0d5a04347b88f3980f646426d6c1c3235237a435586ad000204347b88c2300f63ce400285ad03c61b343148dad1d0146a682281c2989b140462651a58466097210fc5891a61070e10f8453234a087c0e18de90d5a3dc479c80050e5600d48c64f399bd2198c2f78f391bd1469610f91518d5637a27fec6a90d4a2ef27d8c6a70d522ea210fc10f043d393e3458e4e9f57022c017409d9ff202747d54f39a20e4642778d151193a156c639421f843e149c41b8d429dd7023c8d44ee18d561afa6e9cdd31ffa3bc412a8fbc9ba7374c127825b1dd5374e77082511f6105360a6911a908711d4421433f808a01ea10fc56f0ae641142ba833f0ade15cc2b4854b090a182c0e1869b0fca1e243388569067e2b9c2ba85730a96374c802821f05f639ea19fc33f03fa15bc2ba85c9237618c423080bd04890cfe2b981c30c163ce419f85730ade411219fc56f0aea15a4573833ea12702ec84951498336049a779d0091de6096c7df511d852208ba19fc5730a96374c80284850ce239ec18081c585f62a420e1c09f038615bc0e2833e8387043c0e1433f8d7e198c88e833f0bdd070e04f81c323721afc10086ab067e149c3bc86210a720c8c8a482510a6e078e0f18248867f05ec8d2833ea37305d48dc51bb8876345a8dcc1c323570abc1a150ff80e23aba1eac0bd07a943a60ce90fe971332cc8748cc88387027c1368b890d7e198c2f7911d0386149c03e86210646129c8a4825b0a71447600e817b0116447407c91a5009e00148d4c355005d2e260ba8b88a34f0d548d1c43b08092e2604f83431e720b8c2b485750a9609b43059045090a19c45c451a18816172c1aa85ee9e7315d42e48d170bde0d540868f38890b32b42428cf8a33f005c0168f38a337013c1c75197a30a1afa8cac4f3126d12166858c49190a1214674519384ce0d0477cc28704952e268028ae7204e1a543f28789043e3be417e8b88a32300148c6cdad0a71087e5ca8ba91702087c5c6511d805a00a435690ff223a033c8c5c627000946261b08404813f043c04f518785ba0b640d08126a10719a42f75029a2e636468b1908281570c0481440a39b223a7204fc0a3013e04340555185855e01da2cdc0bb0b3502ae22980aaa3070a2410c5179872e3a3c2675139888a0ec204fc09f2272022476e9024a2cf459c57d5177977e0c245b1409f813e17bc2e6913901123b748abc10d22ad45d63388e7aa2e70a7c42151718806345a15bc2b7051544e682280a3007e44e42ba86bf0a4e18828a0c52709ad44e600c80aa9ba745046e940a3a272028c04491710b9a041c76e802ea2e3027c5ee516d9d1e151a89cc09f0b962f72850c2fd06022dda812c1072111407e34683570cdd406e32082609eaf2ddc1198c069ccf155c7ab4863a272399c4318fa0a00f409480f4fc3a0363f0c1279006a13f427c850516b85ba45a6081866ea2cf342c1198bbe813f027c02551638d1e393a77cca9115f62be45678ae315ea29ec14e86711df1455e083802ea2430a84151802e86af0a948ab40c980c20324890404b80960d5a8aec0cf0761456e26084b70cdd3a163388e84a293244c8084ad995d62b8c2bd8ad8a273452489c5157854e00ba8aac43f08c1027e100809e884310fc2cc4239850208e204fc09f021e1082084c5570b4d027e0878109009602941c7802d04ce027c1258de9050e001204fc04b014a0e3c016809f04ce0f5412551518aaa155c62b44858c721212084c5c91a2e18c41218108a293089c1108e76a28f) (ReplayFast.packedGroup 6 0x102a6f6c30903562ed2673c68311a313848fa477586de3782391c65120f912260269212878b0a7c1588d1d03fe0484017411583561e8a000ccd72576337433c8ce30cfa2d2c33d8cb50cee0a7c4cd800124262fdc1e28a4f03560c0c15881150596122434d87ed0dfe04ec0388722891319e4671867b196a19dc2444115853e045492f83070f46122628184fb186e324c1d48e80822b0a7c46888cf022a048409a84db0a0613ec61b8c93075211b469981110c12198c6f641358d3604d437f87ec878b193c0878c9309f612241b7836d18d2113c61b421583ee18fc14885e11b861f143ae8727224e04cc11740018cee19ec65a867d169619e467192bb19ba0a7c4cd92bd03ea193400083c50c12184c1cc8c370a0601c410a836d25724ada10ac2150bc50f164cd8cdd0b9e339c31b83c50e47184c61b43c599ba07d42818dc2842b1f0c3ba83c4800319dc467867b196a19f45a5867919c623444cd8cdd03ea082410a80010cd2173c6738d270f8a1c9c1158071186e18147c39070800333740fa8209000219f45a5867919c6084c14f88d10cf632d4467864d108a458c649802f09f607fc9028ae280031aac0008722a57b07d42e883ab20221824355800104121c8e6738d270e4608aa95dc6790c16338a95cc46d19254ade1b2836d1926142469952b588b230da959d2130e554ac6171833c881b0d5420652618aba344a6f3c50f09ad26266f3898909f614046434d858876107c08c4c97a4c2325a4c4cde71976379c27a8c8a89bb26244d1898309ba26424c4cd85131225ea6c2c4f31b094aae4b4896f09e625d2730c0cd043134e669c8d3b1cc1445603092aa9127224c88a52af88da4952956c3011f0549b62008634a06b49b42ae8559193540ae81590351935419e07380a69eab1a9c33a90669e9b19ac32e82d89c9b39347aa82231e99054607c81508eef03843bb43fb87f60c52955c1e11a954aa61a983aea54f07ac10c477784ee45fa39cc7770e714a962e485ee8c0f1814303866ea5470f3c3e54fd1854a3f447eb52a1886e17cc1d0529f81ba04cc03951699ae6092a11cc4330471040608091688307060c13a879aa53b021413d917e9a9702d46a5529b8346049a809c41b20254a6628184fd12f54a5e1589295809a044a5c3c971144e31846278bd523be2e1a948c63f25214a4e52f8ca31766437c66e52918c7a2b0a64ac4fb0a0232525aecc0517720c245ae528f96b2300c1848bb2a51b12f425a866ea5172a94944ca7b06122a4291fc931247e254a88acf911cae04c478345f98b7a17e2762d11504aa093c76251159d7e09447894ac995924452943c3571a394a1609192838d1e134a63ecc7d19f54a0621c879aa4ff002c1cf47c780761f1a93ec21905c149ee59c8b9506122f9293ccb9d168a0c245f649e7979a0c0c17d89e6a0331aa45c0416382c620427d5c63d154d26ee180830313753bfe2ae855f18a138b631c9018918b0fb404a8efe912b06bc6bd4889908218ec444483388da3e92418c46509c2121a413d06b21b241a200dc01b0112009c00980250a9638b444a8fab106215442a6882708a620ca44ac5590aa6225422988c4a3a315c41c391d0a4ef0e0c70e5275811202341354e2d9b4e006c04480270046004c0128e2c9feb369c060801b016e02240138023002600940e78e2d822615a47d54e2b8d5a158c35f4821812a1062365c42f10410c9606180c1064905062ac82ff0d5206bc7fa413f827e05043654e279c5649d4713824f1c5949d612882551cc949ce047808d0c693a06236850909a906de0ad81b69cc7125c1c94e2b9c56398c12d8e80a4e31984158526f8d4a18e42af871a94a7294c4f8855513d5294e2ac855d17212396015847b11ca294c2a04fb79f6e20a2936ca3b0aaa295a4f7d26d173e15644f7526d8aa615344f84bef949e156466b4a05940a15642a98beea4d7155c2af89f0834f023404781a684070e2c1014aed860a156438d40e98c7e098457685e4806b03a401a52699bfa1e5a129c253048d499e235800ea4cb44ec2ef526381ce10944244feb8c6e3faa5dac67d1769325e64b850112fd498627984fb133d44f689e89a4a4bf1a34170525d81f2238a92dd0690462099a892d12521e545ae16c82dd034245ac4228126a4b323946f88540a34b0bf48d24d219a4236c292bc2a1056149562b88387093547268e4802ea4a711d48c45207841e481a458c6ad1161494633d857b21a12afe2088255157d493e8c58355000949362b585092497013c24d52498b9e18c288dc0f9223538762368e1ca48f33144d584e3194944fe32f913ea48b1a0410791f0a48710f41da46578cae12c2920c0ed0b7148f633a855d0e353c861128f209127224c099812d1e6948e691c8133025a3cb291cd2411c7148c60d49107092e48e49188d6f1a691d8e91e81330ec549060978e90a47b39bc0978e34a463441c91891911a6948ee0198096823703c408d52318ad606a424b85b9211648c4048853f02f6242a91cc56b0352125c2dc834301ee0b8c3a65237803e052a6b3c1591acd48d62518504a4670f1c6e352318ad606a424b85b902b605648838df102961afa846c03300e5404e21d901285ef0a7417b4a53833e053a482ca53120a06cc5054285834642320f4c1e9050a085a8a4c0ff229148be9178bff12a6)) (q (ReplayFast.packedGroup 6 0x31c05c81cf1dba032442ac50f0f92355a064c0c70172073c3fa8edd265e0324994885d10b224a434a87e50f1220c42ad844f10a920ae6c688728feb031c05c87f5021e07223facedd265e21f406580c700be017444988650a16145408788d703663c1c3fa88bd0956166444347f580be235c0d98f0700ba224c26d886500c24b6c065933126660a2c42d83070cee1a543fa87ef110e1d742558337060620aa999d3290d2a1fb43cc885d103e12ac87b5331822e0ae441583031c614cbe30d8edca65b146c17348a589c22292995c2271cf94ca633d867d10b94c9e2ac8fcca64b0bf417f89cca6470a1c8e2532194d60c144e852078aba20c2369c309240e1b4c7a0500f8c52403a6f7c08b1bdd456639b9158a393110492986ea91cf1a3c26a88e70cca19b44c451a58ce619d465050118cf646924c4d011239113764c484dca63f107435f4d1385fe344a98ec6ad0cde28b623e847b005d0d861b08dac9443287c5168a211c161daa6e4cdc90ed145be8b784d2885310a4424531b8d522efa98cc5d7048618c28f2c67123c931d6250811a9827304c628836d18e94a1e94389faa62f15ec6185241a4824292798c55f0ab62852596cf310aba156c516492b860a2a02494c929165a24bc270892a965b138c27d8b42925324a459684ef166d4c5665684f519f146fe1ab91be9dab0214138917e987312748038c3909d225926c9c0dd01ae3b521f5c8b307d6091a68acd930ab23452869c3010c7e0a440fb90d29e2b156c1b78f150ee94c4e9898c790c822bba989c63f0c7a2b02988c227067120762de881ca1bf4afc3044feba4aa19a468c41f38486175c0f94fd5835a13d486f4d99a60636649224f558ce63faa689c46702861aa47aa8d130b3e3dca3abc3090eae4c0a6bdc4ff1fa91ee60d685011af61c443dc85a6a61f13cc6bf530d86ae00bc2eb88448f6718f43d952858b1e4a12985ca3d09ee2872920d13911cd45be2dc819524811c5e8b78716a61342648c484d4a2a7030c1ab9152a603020c29a8431174545be8b7811aa50f4c0450851538d1e454c943530788da34ca920d241039216e22cac5fb0b293b962848ee49e57156479553058d5245d2981c30905ed4c0618489e2a5bb19ac96e44d188ea1342626c4fb18991b064ce86371341036e06d86c0a49b18dc6414541836606ac4f844d189a2150291dc1af176909fe13f827b1f9d34c674a8fbf044e4022404c01110111ffe4fe81b31431134623a8d310ffe13428f3c4bb0ffe34c2772c21f0b123b928e2c6610cce19b48b44f259e4a151a8d2c67d1689460633d8cb4836f05fc0db50138aca404a7b3c63d1ecd239601b91c487fb0ff447251598c7646922fcc6790bf11f260cc87c88b17158c2c54b078ab22c1a459c42f116543ae13190eaa11b035c846434d893e0d325f9c56517e503960b980e4a24711b49264f778336448a6c8c29f1b211cc634787308ed719d43b546598cea19626c7c6371eed2e963388ba48beb19ec2fa44178c7a105a2d9cd8f0b66479a0e9c0e103a508e602c823890871ab44214f878d1e3e1a882c9592209417e2ce905e9faf0a947eb50ed809a43b20dbc0d9036d046e0c3811a9d97094491d48c99cfa2324737419d833a3542709c65f1c2506460c891809c930a2410e4d258b7a13846924d9f86a64562690c55706de13cc69047b38ce21c1c7e687a50c9a20722d0c4fd0b421ec43d987bd0fce3b2c40e4d1b9c921a6a1f3cd1b07ce367a97fc30925e14bf608b8134a5f71c548da82f6a19f1a049034db9a19e36e2974c5731c39349697488a482bb1be40ae8d24845b083c11652f98cf613cc2aa90d0908f3f3434a8651108d4bde21f80bb0b314bd604f861ca5e7084c0f952f1853a36d2977c0f7024d3d9e2ad8f66a4c319d493052ed87521a2c23684cea02734ac8098bf2a1c313bc87052eba05e34ca974ceb10bbd36ce2ae8db2a5cf1ab4237804d0e59049615b81248e6b0c1404a855f0e6a0982610c6730cea308292cc5cf0ba6092a788c52108b2148a643c619013d206e200925908fa044c0278047103530ae64684fb1325306e60d8c2b183e25ec2768c869cc7013c7314ec59e223b1476152e5a0261fea817d02f0b714b8e2e38fa4a5c3135407b90f2a5bf083c08b82c2a5bb0b6c16e8289254d4b6e7be8f1d025a39da96cc2e50fad4b5e17492d58562198435052d38cca4b4624886bea59f050c17b5029853e40a2966c6a9053a1f72965c2e90a254b2602b805502714b1e2738db8a58b312461d84e7186149b622c8edca0cf04b40978e3293cb172493692a5103601241319066936f27944dc82fb136d279618082fd13c94b0e182830315354b0618282ff151d1036221840c9e4b053c0aa819f0a813c460488ec51e22096c79252bf8fd20eba95ec0170052044a1f1c0bd07c54aee08681071bd509e60278278a4d310d42cf849f073e49a428252b986122f328e2c3c1062e471494f4d5588623552365c0870d954ade38386510bbd3b4607e8ed0a40b163421e84d69ef718f431c8d0097bb337c5ee4f7385fe34546bd4f27808e3c9a072c0e51edf011c0544e55a45e07347c84e5389e63f32728ce511ca639541118f7a9ca7089c1108e529ca33dcc72882251edd47d60148015040d010e021807aa1a7434c2f051638d520bfc7e6507186c6) (q (ReplayFast.packedGroup 6 0x19f45c08c41184e0a744b384fb0ade19c480c8ee1188e16fc34a880b0fca30643ee846721c630da6f5c10f163e36ac33e9019170231046138bcd05f637ac8228c3b20d63b7c2aa87e503523f343a28f830c7a0bdc5588c19027a02942ba817a9bd715bc17d90191dc2311c31b83790a9e156c61b8c190d5a42126f0cd2325c936e65c082ff14392f0634b867d163d2de65bc82fb178136ae6c88b0d1b224ae45b24d9197020c2458f482f905e0c526a8c2331aa1360e6b982489a73025469c4d6d8fd21f026abc1f71eb11dfe0a184690efd35461f6846902863b6c29e485989ce21623bfc77f05692f261198bc8895f050c2574d4b88da22a2606c5530abe3032509c5511425343e0ca812a99bf02fc06781c8987f04b41118f74985b30fc4af84ef185930a661a895b09de30a2612d2391f11214618481b310a24bc25eed15d23852b46334866d21bd28b633d91e493770254869498983ee386414887c50e4e418a008c0111bdd239e00888e692bb004498e48eb80222622470c0112619235e00890ec91a700448df48cf8022454a0cec0110339232e0088bdc878b00441e248c180223b42455c0111bd522a600890c8914b004495d48a380224422450c0111a95227e008901e911f004466f46e580221b92445c0111dd5221e0088d9090fb0044812487b802240a2436c0112241111e008844686af00441ab48698022354242fc0112111034e00880d2805f00440174473802211ca42dc30303560ce242cc57b1b7120fe4dd89fd060a2a4a41cc29d227520be3758608904b18fc7d5481f8aba156c509481983ea349a40bc55d0aaa2862409c2c72445203e2df92cc8143156c1b788550c9a193c0508de090173d9c6d8416d89f605b2404c3e906291bf631f8637155917762e791d28b3313ec93042e785ce349a296d2cd0bba376a22ac0a504d50de633e91e485cf45643e2416d9ece39ca024c0af10160124952411f89de259a080cc2508aa30fa065c011145a486401740c780c219ba05cc1af12b90186008852c80bf0dbc5e0405d86f21d02029c03904aa075c04b91f30f6d00860089156803b0404093401180a6047c1748011111e047c45186fd023e0b9c404851b265a047c28980cb018e234c2cc811f0a261854407801d0196031c05c806100be017401088a125b6072c2b4816d22521512404c11f0a26185403088a11fc51bf676e88090dfa2062404c11f114621b237ec117023e1854470806100be22a2173d26d09b6047c17385791aae1bf446b80c70172017c02e8819112613d427481cb021e227a37ec11f05d2014a2d9c34706e1164e2b58522862313bc97e42978c96194c6c1420d8c7a21ca08fcedd1032164c2d9845911ae0a5c96387ed0f321f943c484e7093a083437e83110a42047c42f88590ad2229208fc117023d0c462a588d70ae61594188882e8dfb4b1c3f687990fc61e4c273857b08d243dc86a92f9103e15cc42c45938b66127414b820d08b2235c06580c700be205c43484e9022e1bf446585930af63cf424a85208dfb15942b48daa8b6723ac14b820d0a96116446b8819118221b4280867d1c461f943f687890f3216cc2bc8d570a1622ac98788cf0ad20c4441c45b38a02152c8684311835a169a14bc05305c6216c90788eb00be014c171806124020074709917323de083422c88d709ce031c05c88e121ea1f943c48703115615cc24a849903960a5a15cc46525990a5e02f805d112634ac40b880f1026482c2739250851f3f2475d82231fed083600e86be83630a741068311057d061e2af91e4823f017c02e8e7f1c8103260ba834280a70044447861300a5018e2b18ee080a70324029869f00c60f8430e40638192014c34f84db1032004443e801d0c32222c34d87ef0eba047c41f8063224d047e06480530c32018402e82010b66394440c887d003a018e0d588091bd22092029c0c9055e014c02e80631cde221c748406380c60894718406380a601847d388871fb1014e40c8d0f00a638c4112822710f5014e687806100be01740298e391c6e088471a40539e42031c68780b9039205cc0b681591d8a206443e806100ba014c0318e751c8e38a443d8297051e020c0c381b10dbe1e6c2d78ad080c73c8406380b9039205b4064806300ba39141108e8d1c96128c08f82b3057244b4745411f81e2061c02e80631d1a004408f86fd0ee235b47494e459e42031c68780c9017207240b68ec51dba21f4031805d1cd6399472284a3052e0a3c041818701e2186c17582b3236e10d42d78e709e430324157881900c2017c02e8f1b9ca248e4099812f0ec63c1e1108e369d8b206443e80c70172018402e88d7039e06cc6878e509cff018402f8f211e5938c640c80611c6204c47de82231fb138c6030805f1e2636361118f1a9a43389c6e981311d89343e15780c895a3018c030805d1cfe10d473c48bd835638c2452d207103d14be2979266910f018402e8227044239f2439c6a723c52196052826c90bb2b4408d48558c7a3482368c4e10da2157445241e78c7a16f40f3482b85f64c0a3fac5211f21032640c87f51156017c02e80c911261fd4997882b24da1482415c05d019221f476e805f1126143c46b81b30aaa136c4158d0f0b4d20ae99788ea81934cbc4758855019206a443e882b022e230242ac0c70172073c42a8edc8193) (ReplayFast.packedGroup 6 0x25ba515ca55149615445154a558aa6157c632437f86ca0dfc83189d518d619f46af87a18f4229542af8c6ea40f0ddc6065201a0224792831c6710e0e47943d2864d0cf619f42ef8b3e9dbf418c98183091dbe057c4e092f111dd47ce1d4868b236d47be2388c0ca3c71de41a14a89a3c627cc1828a88a3c70bf417f89c6a19b43344f9830316e1433617d82ff141132de8668cb6933b26742ac89029d3f31ec2af8a5e8a1f143c74f50c599562e545f28dc1159d404e085847110bd3d262e58c0c9e8716248094f2d8a164bb277fc6950fca1c2c7a4826c98c343142af8c609d3f11d42c48f4282cf04f40b34a219c1628842af8c4b8aa6312a73fc54d1449314e74f8eff1e5928e66298a390ab628aa629c55d0abe314a510c6b10d72382c73f8a20925b2cfc277892ca25b240c2af8970a11337a4792c2eb1be50f2626983c909b12b6e56d8b32968342247924a35a25a28d2572c67916812486490850115c93b7665184fb135128d676e8a349d3f3bfc51b4a9d99de14044d4498d931a2a745044a8b9d3e272417f8a8a9d3f0c1417e89f4953f2a7c4e4830114152a7e1818305153d2cd65a784f31669325664a8e9ea3a70c1454851cf8056006408951bf8d160ea428591b788da4b828aecb2b17b645661848b8ca2af156c587515398f6156c6514f579eae2a92598d153164a156c59851538aae1554590465986de1962892c66d2249452e5a984f3167129b6158810d10d9071685081c5154929ae536830105f629aa536cafd05fa29b24eac9d50ab2157c592513ba27628f42ad8a2ea27715742af8c569e5f3cbc2ae855b13fd44b62ae855b144d2d5618089ce94ef18dc57c41918872064253acb5514ea18dc53b4b558c7618fc5aa51298c763402890c2b123ea4a524eac9d50aae277252ac7a114a944661b78bdaa2134424590855f13ad44262ae855b13a943b60d79126968319ec33e8b40a1bf162429e4cd18aa2155c6684f759eea099a60ac04300ed2a9e60a8aa70c722ab260ac63b0c82305286aca1d0abe306261ed019187628745768ab08dfb1bf4555863b1879434e1be90d1854230322c7c58f0a793cce0738f32a19337ac1d592e0a18b29242a88a26953b0c1454e4c618aa631826f1cde30b71354614e8d50a1130bec1808a88a0630c849479030a0c708cc413505f8a0613dc4be4adb8a9e2d1a563d05f158e153c56d502f9aea099a814d1370225409623c8f889ce30df4738458b8ff6162c2034f3d8b963cf280fc0f705c139c62e3838b1ce13fde53185530abe318a7dec46d0a124a127d5c6ab0b92450a7d2cd750c613e2634791ce933f24140d581af133d3dd679982689e97217c2e5887a9e7b17346064f318b964902644c4570892034a4c6c3010606271a270c4e1191213bc4bf44e189f613844c64f2d8ab628a2792ca9d05fa2dc2790c50109ce2632775c5590b4d3a7e4ce84f312f9384e31e8e9e936f26dc70982ff060a29f2772c02d0032081a76ec55f189d3b6e57a82fd1771110e6fa84431d8907c60f886329da30c7c9584ec588de159475dcf2501f2151a749d09525de0b72745ca5f15e2025463d4e7f8aa228c273ac31d1c6139ce356846f0cdd38b60a18e2c9ce311cc44f4e65860649ba718c44d1c61392e14392589c8f07fc722c04704d938c622e80d29c5342543eb4b7b89de140c5bd4c0d82223032711c19f0a8d384e18189b6973f153c2aa8b9e9bdf49bc4398a309bd7448c1c893069b73140c6184c2b985613842778984997b36e465e8501132536e627390c497830b645e082dc9b6303e40aa48598a9a2162619c6a91c25238635588e091cf4a5c95e812111cd307e2c48f4a8e6b190439a4c0d821600ba5e0c31f024d2b763528d00942f03dc16e4a15863e034a509c1af10b122f6181923c902f23047d24469902e11a450a481f981a284c50b4749903e3cc46054747814a312231ac6ad20ed14f6236856b0a7916361b285718a124c1a29ec50925d511a640b8559183d047e1828f82814b2c7c33e8747014a40645c08c41143a36e445e811f187615648f2863d0c6e306462382f78ae23b8208fc56b08d2136c17b8307023e30c42369307205e163492786be85ef136c2b58db9143a2e0408f82f7186111a62b58db9143a2e0433e863508d237ac9838ee5186e154c5e08add0e1911a66208c310a7a36e450e8469170118d65c08db9143a31042848c3108d214f64588c3688d319f43388553028611a46d8829d0e8a1e7c96682f90a7a16ec2df823107d218d462342f79bd64c1c77282f7186e1d242a9870f178305949188168917b2874620867d0ce2309c2ae88bd208a1a548b187e50c7a1e2460c90e3186e14b6233852c917b309c6209119143a309c33e8db10aba1e246bf8c37091a1ab41b7907718311d1e0528dab0e8e2c7c4f3867120322e046208a1d179a22f46198c3b258a3cac0d7846d0c7a18dc3ab8c19188e04f40a1922b186d22f650e867d2032114c60c863d030d1d1e58f88bd014a279c5c08c27143a2f3482284e1186237ac98187470fce2f026f5c13d0286087c61b4c33943a2f3471d8c3a917b029458f89e71b5628745e688bd12cd02960878deb1bde2c7c33e90191702310461390451876155434a87e50fda384c3cc8ab118660d040508c19210a02948a54e1385fa3e0a6f7c10f163e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19f418491f104420cd215cd26b03ee29fa0afc0f5001e18dc33e86a50d2a1f943de8d27136e0be447982b902be114c49c415f8cfa1a543f287bd10520d9469386a50c6e26dc17c88f3057215c43a2867122ea49bc229894502be2d9a17cc1f713710ae60fb8a9a81eb003c31b867d0d4a1a4c17582b920d642a43f281f50e8a0ac492d866705420a8c07a826d1ede02240239077005e0ff44f78379060627ea15cc00f0c6e19f4352869305d61a543f287e30fda1ef439e86ff1a4e20a40fa8365056219b4333829b05420a8c136808915be011c01783191a6a073407a80a907fa1d04502832123ca29ac15c893305ae02944818d7b035a4a1a15cc69308a2149207ac0bd238a099a007c6370cfa1a94349863520d642a43f181f520ea199c14d893d001e41dc15c810f0a5d003e349867d0c6a42a40fa90750cce1984336893d1b0641ac3f2829b0546043c3de800f093a03d4297882d08a21d1a07ac67d1f6e41ac3f286710d4a16fc3ee834b0fc618dc07a82b990160be4315837881eb41ac3f287cd16da19f47db90a9007a16fc31b86a516060de407a81f71501003e33e8fb720d61f9433886a50b7e1f741a587e30e7a48b43e68b6d0e8a42a401e86370d260bac290812905723cd4800837901e6075c17c8a55001e245c294846b1b82045c49b493d8d2619f485481f520ea199c136885582f21afa31ac67d0d2a21543f287bd1a4e043c31a893983ee2a5c4058a948c6b043c349840f17ca20b431a874690ab1a4c175867d021e16fc31b86950fca1ef43e68d27105207d41b290750b82199c14d8de904da2b7c0b98939129a251442a894692730c8433e86950fc61cf4481927b10162f6a481c2bf058230fc74a43dd87ba01da479c55922e922d6113885a8f5337e46f447839a6a199403b8d3d106d195e88490e313ad190e2e08b0e8c6b11445ed462b85f60c0453f452fa0d61f943a290c4846b0de47a18c6081eb41ac3f1873d0fca1d1433e8671053a20ac4138235259a48b407a852e8beb4c9c4a645838cc244941d3886c8ac31a2c2368509219114ae18182fb13a112ce181830113690c4656a8dc11731047e7ad86a51532280c5f58a8315da047c9378be90aa62f4428a8d2d17cd0c3e68c91d11e790c3673f8a2282bf0a7454a8bd10466057c1884295814a2b9434a87e509661d1414a830d123e370449e430d93ee2eca14acae50d2a1f943f1873d0fda1bfc3f7875d096619c4181926f0d4a1f343a287bd1a4e18dc1b3871b0aa63b7c14a89390c6a24d214acb6d060606ac08a833925920c3c18688b52515093e18181ab022a0ce4964830f061a0a541278a850f0618aa259ca1115ca1a543f289c9014a1a543f28745096623bc6e088f289673e8c34a87e30f261cf43f287bd090212cc40e890289672d542e286a50b3a1d14338871b1dbe27b41cd81170bea195c25984b10c860c3c29585830f5215824e4c745139237044fa48b5852a093c542862b086622d2478c8f113a5240e4818a4114124bfc4f9487d8216044443e49bf937e3bb46d28bf88dcb0344372424581ae0912357c6650d5d38362e38f3090a30bec42840a58d2602926ccc2fb1b31028627980a08da719e43694ded81ae3b2a0c1c64b0305163e7de858e96df1aac83b43fd8ace0ff23e4c0ed0f912b1633891a4827f020c09f4485a0561212538c673256d29b63548f729037159c40d46cb80b61b2a4fbc2fb1bd9221e2aa8e528e470a7c94b46e5818a1b92122c03b04891abe334888683071abc39140e181c2060a270c4e1248d232e2ad8d8e90fb3674465462d90fa29b22e0c4550c5a47b21b3c3670b82177a4dfca09120606cc52848f193ba06cc4784917958a29c48708916925726fc17f892a937f27ac17e89be9397272c18282fd13ed2a3617f89b493972a3417f89ca96d319f48544b0396062a5c17e8b6896070c0417d8a80926724cc18182fb11e52a865508a8309de2bf647a830512212b1e9618a0695072a641828a0294fb2bf417f89d2926723d417f893294d7281c17f8b6e85732c0c34a87e30e7a1f9453589b70d7216fc0878a8305720bf45b48e0d16d50ae63388ac715320ae453e4a83936e2c0c08786950fc61cf43f28a6b0d720c0417d8ac7150638362328e0c9293140c4a44aa186020c0c47784ef138127fe55089ff060a2a52550c301060626f2506d20b15420c14506520b86020c0c4e5501d86060bec47984ef13d92c0e33d867d203a0bec5814b73991e2dcc17f8a0c95a3197c5684c8f86060bec4fb4297a2ea0a5c64743ab8d1619ac1d5886c9a5f26c45338b61180e37b45de44439d8a101c0678d2f0885436633780b50926466a831d28f0c7e4a2a7f9d2071a79252627589489b6b11b4891810b1151334e595855f13c5120e19c8483066931be508855f17b5006e05b80c1039e006a241cc6f247d0be633885bf1abe120c367415f82be0be21d5c3ab0c113266651855d14bd31be0d5928697df2fbc2a6855314b11036860840d09b12cbe86c82f89237154c48d4a498aa647924edc54d0ab229224ebc9d70aba153c4ed49d7965e154c4eb4c65966615545a64b9f86f22d32563ca9715022b1497f891694ab2b1c52a8cd304662e7a52aca5504662e3c2a68b9094ab3fcc64c45999f9a193c33e8931167216644f14657822e195c6da4a4b8ab2) (ReplayFast.packedGroup 6 0x1f9435288bd13090ca611a895280371a4c2598329046a19f434b87e50f7a006c2b8815f86ca20a44d4401b82be08d4160867d001e1a4c00d834b06060ff44c584eb18590ff635284db0d2618dc6af91e506ca154c6958c2909d6261a00dc235003626a20afc329046a19f44a7815f046a003c4a48943003716fc31b83290cfa1a4c00d43298d2612cc11a82c10cfa1a9400784db12a60ff423683290b060c0c2c683790c6e3b9c360458d8a963f044ce4583920213f447b43298cfa1a5c3f286a50ce20b5c194890b060647949378a4a87fb1a9426d8cb70c6e357c1b28d2b07fa0c0c8f285590aa626521fec90109ce23f214ac2eb10c108d611a800f09f6140c613800f052a096411a83fd09f60b044f5867d0d2e1f94338830324de113c62b4295846a0a5400742358d2608d4259c2011b3a21f48699074846b003c28180a50cfa12cc34b87e50f7a0ff43388235060649bc2c1857105ae0d944148c7a8b07003c2778cc307fa19f4349852f8c6e16fc00dc01b20fa0a6c86d42358cfa12cc34b87e50f7a003c12c83fd09de0b0435284db0a5e27b42b882d706ca3c7c41482348a5f19f434b87e50f7a0ff4160852f0966003c160901c8967003c28184b308d62f32259c00f0a06029433e82c1001e13bc1fe84b30d2e1f943de86710b0649bc2c6857105ae0d944148bd48b1b0ff400784ef0cfa2fac00d829d16d5160e25986970fca1ef417f8b6b0a5f15c41b28829219912ce501815f14110ff600783fd09f6140464e43fd801e140428184ef058219f433883fd04b21a5c3f284b304020c3c2358c0f1cca2862259cc3b0cfa1a942598b9705ae3ca41bc854b18d63eec70e44b3860627c21fec00f0a02140c27782c10cfa2fa41fe8bc488d70e0c43e43fd85ae3e545e986390d4a29ac8f243dd92d613ac4aa434b91fa13ac47b43298c6e18e44b842c185820d2c3498de9247e0c8479242c186960b0433e86970fca1f34349800f09b6043c352903709ba0ca464a86370b7e357c83e836503ea1704955836f12f6155c1bc82fb126d0ca66ce8201065241d21a5c2c1001e096427d810f17290b061608952865304342c142c1801e043c14ac4fb17c9096633e86970fc61cf417d829d06120b040978bb4831b2fa493b8bc482bf16346af401b8d2e1f9435286710b7e357c3ee836504b1003e0078b61001e006c4d84115809a37ea00dc1150036003c6478d2e822b003c00d869305d6045467b81b3228e2ef208acde923ae0c846f9401b980e003e007893102be1a6c3f7875d031a006c14880ab10b64a1a00dc00f003606340af84b3136a4a2c08a418d8036003c0af8693031a18ec53a8639066a29ba0c6c693190e1a940878a7b060204d48ba8c6515b62ccc356855b20ee2c9a0afc00f163104d631d8dce80371a4c175801b05f2003c00d834b0a561a6c3f686ff0fca1e24385824d0d4a057c32b91750c6e18e44ef8b33035604546d98135027605ac904818d10460ca20afc34b0036003c34982eb052a07340af81ab11e10d2e007801b0d4a1a4c17582f9162e18dc1a582950cae29f42cc434b801e1a4c175801b13a62c540e681ad02bd006e3498c8700350cd6228809e80370cd4007869305d6006c087834b0c6e2d621a5c6a5069631948ba82fb16090d2e34d87e50f9a1ef435285bf1b8620a40fa83650b822cc48ba82fb16023d9c57f4335801e1a4c17588530d360cd43f28b170f12043c430862d16220d941bd915709190cd62df86370d36370c3f281f50f7a1f34087882916220d9478a8642863321b415842b9835a2a6a0dcc0e1037109662318d3c845b043c293400f8cfa1a543f7875d0d260bac007831905f208b412c83030572249c148848285730c0c33e86950fde1d740d58115224e4a2212cc67d0d2a1f943a282591b8227ea12cc2f9139d08b633e86950fca1e2434982eb001e0c6417c82b9045a284412c83350c761a944db867d23fe2f9219aca93152e1574246836908a62a5212cc69305d6003c18c82b905f20a54116c67d0d2a1fac39286a50d260bac0e683dd0a4e3e44305822d069606b45e28071066908b633e86a5140e26e44fe88f51402282c31d8071041e08b4443825904550f7633e86a50d260bac508834b0cfa1a540e687ed0f321fac39286a507ba18ec18288f3178a01c41fe8f9522e90ff618781f50c1608ac1078bfa87bb2a6c54981ad00e23e440848e57152a1b24187434b95fa244431d85f485f3367410088610562434c17c4335906e3a7218cc00f0d26027c15cc619001d093e1ea821c801f093c349800f0d4a0bac15c8295219a0c642a585630ada0de431c8b8686331afc190928f1be50be672283188573003c127869305d607344df815f9f22057c6ca88d8852b34d43c183dd1bf1093e34982eb0036003c087869305d640c40afc3e10a4d03d61129008803737a43d4866700ee1b2483a400f8cfa1a9431b800f01ea057c8358fb721521f944db83790036093c22981f71c0222f473d8ab2849f0be4529401b80361164229800f01ea19f40af90a9136e41ac3f1873d0fca1d14352863706f23edc1b2801b0ae23b7c3f7875d0fda1bfc3e687bd014a0a547e585f113d224d41278a7e80371a9431b815f001e03d4349867d215207d44db837900360be44f782b907fa434483a42f9a0d61fbc3ae87e30e7a)) (q (ReplayFast.packedGroup 6 0x473c1c9423991fe05dc90992bd068235341a1881305d2148c88286210d7e107412484230bde08e42e588f10df6374c55688bb0c51108e21190ca8473182c9218523220a188435f92130bde21842e586fb1ba6109c11c820f121923fe1a182e902ee484c3a3841d257a092430e85f1068235344098523220a473c11c88c9809e0e4a213c071119110760bb826d084e23441748523220a188435f88f90b6a1072468c267067a4c8c158442782ee4af48c9417780860abc8d588d102ee109c882862111fb23f419e442785d2109a0bbc8d1235607e40ff88ff220a188435f85b502ee214c125826891ff23448d582e90d420cf432d88fd832e23e62da823c91a3358c8d544278c2e1a843309120883b109c84942398c421afc3e588d110c223e472e8e911c823a1c75e8eb9030208e20e1c41d038523e6112880091eb01340f2866f11ae172c103418791ea08940c348f59ff2403c80a48f18d7e234620e8f0290c3218473e48c7a01a402c1de8e88917b2b947e64887a2c60c1448748619fda0ef47f74853817a03340e548358fd242c495f482d8b6e0d0a414c6751a25208e61b9317187518a67438ebd0c523ae20ddc0dd03751f768c6833c8c4b0b8c31247cd8ad61afc24b862089cb1f3427f84e513211f364d184ed19751ea6909829f063e3a4a3c1c11716ad190e32190388e8326cc67c81ad14d11b0606891ac8d730ac402681d08caf181416e46439d3a0ef481e46358b7a3c521abc88f06ae21122fac5f518d2154c517462b99a2318c2a68c6c8beb15442af8a4e8bbf155c2a8855f148d0be635c82f91896287a2e0d2e50ae116662cc855f0aa2270a2ccc9bd0aa62ada2c6cda7106a154c46345839412050c5f8452f8aa61544512452d9a9222ac44f452b97a60dbc5ef451d8cf62342259c52b14f9122e28e8fe287fb1a5c3f287e70f7a29c21eec18323c90dfe3c4852c86f71aa41bc434b8f7a1e242ef865509150ca627982f4862337842b842f98c7237ba02fc36b00bd0b0635a8a2084b319ac15182a10bde0dec1c4802e846b333c2a98a50830f3a6c75086291d0500fe01f826c82bf1a942df9264823f3c9c136401b88de45b46fa400f803626c400d800f09f632ac08f800f0a02140c00d8cf7188e15c41b2856b05ae46fc93b8c831a0e3c04680411f801e13bc665801b803624c400d800f09f62ce40af800f0a02140c277801b09b6047c0c38259046a15ac93b8b1e846b4abc35289dd163a275459283030c7208d212cc50309de186458d418796262c3458a856b24ed047e0af800f0a02140c277801b09b62c640c3811f163e15c41b2867105ae46fc81386971abe1f944ef8e65164d047e3528b4d13ba2c7408f86370606152c11ad1e50cf247cc5a741878a0613bc26d89d91636061c2af8553164634b459d4187860624b431b86a52401057e00784fb021e006c59c411f969a2cf458e8637237e387486b8b4e8037047c00d867d02be1a5c3f7875d124e48fc055415f92a6047e0af800f023e13ec12c8b9482bf003c27d8be5023f006c33e86a5001e136c338811f02be043c0c382c10d2e1f943f3823508da4abc18883790a960be424d92e51f250c4631d8639122908d633e86970fca0b0426d8671046a0d2c93783dd23a23fac8099254846b19f434b87e50fce0b0435284db0ce2440c1c18d2b046a18ec1bc854b093603f423882f923a2217c7f542358cfa1a5c3f282c10ce223bc48c926f09ce245483b891c830f043c0af811f003619f4352800f122223d457e863b09b608d49578187128908d626d894912860e0c6958a4912950636338818d09d625ac4398986831b2554439895a82bf047c00d867d001e136c0c686970fca1ef411a846d021e0c440af874086230b0433e86a515760c441bc42c186060c044774235823e006c33e800f021e2a84160834b07fa08d2160c00f0036047c0878aa10cfa1a5c3f287bd0d4a136c160863b06f20c4419481f51a4e26a2194c00f09b643ec336869320e90c4634b87e70fca19c48968d5f06ca34ac17cc2f924de154c4b642f991fe21cc47c42c18cfa1a5c3f286a50ce223bc48f926f0c6e24541bc8d2d123508d6777898a831b047c00d89111eca253a08fc01b0cfa1a9400784db09de140c280811f031a096411a856b058215c49579277154e043c41f92e5103e4792160c00f031a09645bd8619023d08d635284db172e4abc55c8b7d070649dc974854b06f20c0c18089c4831b047c00785010a0613bc00d867d031a15ac11a9277179908d630c8bc2831b1a9454d818d0c76152c2b98ac723c9047e0078503003619f435284db0ce21a5c3f287bd021e08d408f857106ca20a4052898d05ae2aec7a18c610e35047e007867d023e1a5c3f2825909de006c17c82c116f50be63a2831085831a4c11a867d0a5d08d6007810f0cfa047c34b87e50a02140c277801b0ce208d416086fd18790b0635282d715760b044c68c6b173d0b0633e86970fca1a946af83651c3a152c95683790606271211ac6a5001e136c5699007196e28fc550863b255a154c1bf8d2b195d047e00785010a0613bc00d867d0ce21a5c3f287bd046a043c08f857106ca20a4601411f823e2f0a11acbc517d20b5c0878bd3158e49bc503401b8d260b0400d82eb05f1006e00d823505820ca448584b30c6e26a2259c67d0d2e) (q (ReplayFast.packedGroup 6 0x423c17446298bda1872312c5271c19163e0bb8fcc89970c6c0b04409855a1fa21c3c29f20521ae432b433b853e149c47342e9a4524502116c68b115618220b0c8ff016302c4229838702c20ba4116810f208a1882058c38702c20ba417180c9021e102435686650d56196c2c780050a720cec1fa809f0e8e0e342bf84cb0b561b140c280b089970fd435e86210b720eec2c380b1099606041ce44098d5a1994355865b0b1e0014360911108c10e1e0b0908502c20e1c174809e870f05841c382e902c2102408785cb9bd2149a204c1611bd2058431282e905c603242e58fff06821c4c8aa8eab09ae102401480150546205c30e45cb8b960ba435f861d0c52180c1578161021e0ba4363d045102518a618a82af02c2043c174904505c61bec136912b0c521d1a2e5c16105d20b8c064843b24a61afc30e85690d16101484c802b21e5163e76b802b081515861828095203514f644c8223110105861578160881b1aac2e7881687130e5c68b42558d56173c4194161819205842b0825516de41dc18790e30cca196c33185ef0712044c07b840d232109562b0816104aa032428490cb0bde198c6b5425582c2032417185610c1609542f790cb0c16163c29e8d3506fa470c89c865b1d0115860b084530b9605842db81610b961b1c171856106821b048e78407232235aa363c6ab1ad5180648986c68b970ba417180c90c3a1a2c2e58665094e14e497082210c0614ca2e5c0c905d2187434581610ac20e3495e82e30d7e158c2e5833b235e3534902881326120c5477c91930e8e36c44bc86010d8e02b471346c7959a13e44924601878201c472688fb1332050c49f45cb8b6a0d022b0c16108a6058406482e305d2158430e42558cd219742e58e0d17ba4b820e3c02b0725058617481610a4e411417181c682c30aac0b0862505c6032408581110c020cec42990bd04aa0c6c177c4a705de14e2300c1610682463418d42ef844214ca0b0c8bb02c1095610b821d005a462c6a5416185d209542938111021603242368341055618940b0425585d20b8c12a9045038f4af40e3881284ab044408580c908da0d04155862505d205868c688a90c3a1afc24c8160819320dc06441459d92419c76c40c9828a0bbc064814504aa0ba435086170cb642141c3c10f071909560a28387021e09521c3c0c9028a15cc2ba809f07190326064814505df0bbc174810f231e147a177c145021e148a064c2ef01920514087918f1836350a177c2af0192051408792d704ab44146a140c9828a15cc2b7851f0192051430b809e81930954064814484ab0abc96b9213028a05e413681750c3a15cc2b78c1b0aea15a41a082551ee21d1c89588130c0618a212ad24903d2204a0a2c8370289071e4308853042d05160e382af028905de4e590a9151105160e382e905c605dc0858129028a095430084e50ad63b84177837d070e1afc458840b12ce001419d8da08c0309540bb81c705d21f3429285cd8c4223c2177c1c705d20b8c3a34255828a071c31282e905c605dc3a3816184aa1ea20a2c177038e0ba40a2816109ca15ac77086bf0d5a46442298ff082c305140bb84970c421afc0bb8499028b071c1748177028a136c272856b120105160bb81c7028a00b40b084951dc20ba429284530d7e3c0c8c84161828a058412ac5cd0bdd05860a281770c42071c15082e925a218742e9862102c105160e3862505d205dc8f7814509b634cc2724145838e0ba40bb862523de051413682550a4a15ac2298ee101ca464a12ac6fb093505160e382e902ee18943d4861d23de042c0a285250c42044415588ab02c319bc3008812828b071c17481770c4a1ea408582e30ad63b840888c0d08a602bc0a28d35094e15fc19182490a6e0954560836b15dd051680883450ad63b840948abb015e22c469a8ae7003e09cc0a584a70afe0c8c1ce824901e200f402b853704aa075c2cc86c71f9a1c14177816102891ea67a485ee8c53374c3d48eaf1d0e18a475c8e33157e39ba3d4c80100e2089c7e38922838f20dc0bb81c70d5634d446846f183d23c5a0e3c1c702ee0ac4457856b0cce1afa0e3c1c70f52000c0bb88af105a1bc422990b8905b22bc0bb856b105a240669986650d7d1ea645781c70f52114c2f690b88f5305dc085829f115e15ac3d486bf0c16196c4808bc08f5322bc0e38177105a34cc32f87a9256120b641688ae9203443419e48ff91760d0a457c8af056205dc33388d091fb29344928ae114f22a3c5748ad7095e2732478c4990d7d22be0bb88af0a4a139431088d18636424c47c8342917742f415e48af838e185c8fa861102ee08e419e8853217a22bc15e910d233a0c6a272c4e525891bc60fe823d86fa30320e3c8d103f20d0c19e823d038e3be42298f74847b065c11e44e5a00e1392321cfe302623c722d8c5b10c85070e7878f1904aa3b020bbc1770de2070c45d486f8b92109c95246f182ee21bc95e834306820ba477088b90df609b4378486f82ee46ac47881c385d23b8435580ed0b6a21bc0e18d170c3923c68d5817711771aac47e48b9a4923c5c30e486f83860c52319cdfb0c6218cc047806084730ba41a14177906e08e40bb92bd242621bc96b91050c42204c10b80cd11f121be6b1823890c335341a04813902621bc45c8e6e90273f649958fa6884f013c814441d809e) (ReplayFast.packedGroup 6 0x385492b4583918624bc3dd457b8462209a0f3c36f03cd0afe15881f9181908d657290cd0af608d415f829d16e2262c5da4235846a2c5c2c18b4c857f433437c82bf09ce2fac5cc86d3197d0afe34a87e30e7a0afc1078c011c76296a37ccbf919d61b4c5d5457b846a2b943c7857b162e160e4ef8b4714262cfa2bdc57b09ce160a2bdc6950fc61cf44bd857b0b072fac1848b988af71fb43cc87e50f3e15ec37c89450612160a4bdccd9174249145f8478f8f1e2fe233fc97b168619fc5ad497b8d021a0c6624979959a2b0453c8af315ae2bdc1b7868102bf11940af49718542253248cc1a721a64a9231acca91a0a18d46404917841e3b8a0e1cbb7161224fc0e18b9a91fb33ec6608b57134e245c10781171e3105de34a87e50f7a07dc70c81770306349c53088f319e11e563ca8cdb1762050c52e44af91fa25e40fb84ae856b0ad465b81f712e21404273891892e324742778ad2910f25c42d18fcd12e2221c0d689c3136a414c4e04887910e23ba4b7cae7151231ac8ba47fd83ee25bc3fe49798d1631844c3496f9c3231f222dc45b2139070e08b820f038524be39e90ce8f5f1a5c8f287e50d4e194435487af0f7a2e3c3ba8b84917b050c6cc4633a3ea18ca3bfc92f134d0ba63bf8ae8856b2aec65b82b51eb23c8215ac8bd1a4e1eec3aa82e9127624744b782b513290ba617484ef15a62e5c15a8cae917b32e427789a0895f2aec31588bd0d1623f440089870efe12bc4bc87bb1a4d25e639e8979169233845d38cb3053a1a0496f49798eaa1e4c4bc82b51652414c62d49799612414c5cd44af977633245af8a65095e33923bfccbb175a335467a8a570efe31c245ecabb15ce2b940bb88bc846b276c11a462b9f3e18ac6354971950e458c4e2496d889e468a4a3c1111a951f364b88a0f05fe2dd23c7c94717551d2e3a589710f1e2dd23a5c7cd206a1c1c35d874b0e391e3e81a897b141d1e2e4b685ee8e971e2c3c7874b134627244d589bd12f226c24e4ca3b14861c0c52b49bd935626c4689814310562d424d8ccb30e0633524d5cc8b1922483464d49a397262e6c3818bac933b154c5364991990a157c534410191ea040216fc67305bd262e5b88bab035e27ca48bc91719fd261e63c8cff176229745ab8cdb15de3544660498188861cbc762492f925e24fc14e89808ffb17943fe85bd1a0926064978975135626444c186810cb316f423286588f071e0c660497b97ea2f8c4bccd1317f925c618182fb13f11e566768cdb1982269c3ca8b56918300bc46080f709a50be617c867918a50be63388fcd0d2a28e470587e50fce0be24b6c0b51ba125ae023811292a319c47e686791f5a26b46028c431cce33ca3fdc8431e1a1fea48dc0fd0ac6246a481d2911205253e31f89bc831b140c0c6494d8fba3032496c6a90ca62e344968b94928706cc4a1494b8c9a22a24a4c6790cfa2cd24a3c309169925165d589f323aa2dc24a1c1ab1389235633884fb08ce235249ec63d0d7524e65bb82ff1421240e63d864115e1239e4738aa311ce240a49bcc45182e0fb461a493585f61aec3a5925a92672ddc14e8b18925b0dbc75b8774924f0e9c6f3492592ee261405089a48c573d6431549238ab635f2098c131026604bc71e41319cb204c478446d1a50e49ec93c86d122ed247e24b841c922b05149454899999a26cc08b8b62828b051444c825b1849244e48a89129213190451341f1872e24240f847db89b61f6c272491ba2363a3c75d48d182222342430c91f1236218248fd0431d460efc823491b87820eec75248478c96211a48bcbb104662bba416c3211059232e72b88cb1f15245617e830116e9244e54782fb1545243e3568866921b2ebc5ff830916a524262ea862e82330064016808f0e5e2574355811892070c0c4e649018d4e2d2a47cc9010c7a18fc5594825904a30443208aaa91eb23d447c8ca092032b2c3208c4e89a3162426848ff86f22d6247dd17709ee49ea47cc36906da31e247ac36b06da3152473c3050602283a468c4731fe5232e1de8f8c9177156462f48af9dee260205cc0b9128522a63398ef483e30ec41cb80d103e120b691f882c9103267c4a848619d520ef4824482d8b2244f48254801935e24244c88999127e269c4ba877f12491f762018ec48f9b1a9c3548ba68f5f1a9c3548ba08f53480c66e4741999a32b46ad8a688e0b16441c390408d834c544d9465794d21d0464283051a7118963548bb289971fac38490e70d150e1e67c8ce90af6333219dc46511950ba6277850118b108e68138696816320dc05840c98fd21352058c0b10fba02c40648343038305d435f40c981621f740644187a12a0b72064c0c901620d0c0e088f882c314242b883531bd5032605880770192058405886bf0472115c3d740c982c202c4064818724261224174820111360c6c30e868f070e0cea224c2ed08190ba606481870912484c0b080b10d1e0a7c17482890d72189481442e988da042c0f288f523a2081a144c29f2241061e0b0854905d202c41a18657072e115c19e81970d7e11243ef83ff19120a2443481a90a96132c82281871a16439c3f687990b4e33da345d325258227e232bc0c9016205841a184cb0a4e48a432b804d21c61a2c84790a52051061e0c385a48caf0d0c87182b1211e4872174c4cb02c202c406490e30686)))) (q (q (ReplayFast.packedGroup 6 0x8d611a833f031a03cc9098693257a432c8e7804f0492044c07e829b1f12114c6b4429ba22e26dc3498523198e188483b81cd245e0a6c7ab8f8485473ff44db913b054340148ba429b839a48bc7bc8e5d044e3b3a11ac33f01e6063434991170b921aac437868f1f4a07b6291881283b735d4409418d8c1603cc909818d061e076c8028ffd136e19c40f68571245e3e4c8ba91e50e36134c33c8759224e30120f6c0f324260634088810b0bde0a7c32e888f03da0304192884a831b182c0798383067e0df40ed830f24260a7c0c6868f08da08d426d829b22f2464214dc5e9108908d6079868f07060cfc18781db200a3ff490989b7053e08d428486210bd2436211acf9312a106367fe8443198e40144db823523ca1a5c40f87e7031908d62fa9005136e45d20edc6ab11e24a920d8cbdb035625da0bbd08b1a2d03ce3f980f282d313dc6ed40f38d2603cc033830f001e4a941b28381036205a458c89e314f62ce458f84f70d361f943f787890eba376c8938b4b035e348c5a941698d2603cc033830f001e4a941c083650cfa1a5c3f287ef0f121d740b4817703b613dc5588bcd1b2202aa0bbd28702ed076e187922102d349ec0b441b1a0221a5c3f287ef0f121d7434986d112b205a49108177939e02ac5084169959e02ac5f240f3834e000c00740af90161a5483d868080cf019c07980af027e240c0b481b102ed04fe09f91d313f506c6058854b22763e4c70e8365237e437c6ef8ff682ef05dc35491e50c9a19f445481f714f505de5858a910cfa07dc1ee416992062a2474f813797660dec5ac40af920604dc7c98e9f18de334c89d867d0d2e1fbc3ae87e30e7a1f943de89b70ae20d942f380af090608848f84137936e04dc354890323ca193433e8b2b1632278c5ac89bb14f504de48189b717662ddc58589fb171a2a444dd867d0ca24792079c0f30fe604da09fc2fd05fe273a09bc00f254a186486540f381e602c408583830222223c2f740f3801e1bc4952838305d60cfc43140af96ee25044fd8781152101b62b1854280cf03cc05782a300ce04a405682e880cf03cc5348c8515f602544c88bbf26361a2c057829b02ee333465684650cea2d8c34188e914d226cc44c874104ae138c3c387910e7a1e4c36787010e2206c416184b106a204dc0b481db086a019c036813e82ef03cc05782a11232092405692270aed03ce05780f302ee08d425782a104360aac48182c10d521ac431a42c1815a0b0467e8e8b122e2d62160d13b202219c461591e5099624ac545876510160ad670c8ac2846b08d42578176846b02bc0798177016208d433682a11fe60a8c094821b0556240c15a892f15122a2c7ac820f03ee3d7c78e42b5a0223e4c8f242359ffa25c47d8417781e602bc151866b0cc2003c0bb862f056a177430986ea82ef003c4db80f3202202bc15086610cce253469a8fb102ee08d4948859923c903ce05787f30cc2199c00792a5123218aa057c0f30ca60b0400a80af01ee0ba407b8015015e00a433f82490aef29a46428afb1132459c04a8ec28583194c079802b20ea1fcc2bb854b14660b04770891a8aef4044481858f185615da340cca70eaa328a33fc6ab254a21bc865860f0d21194e08580f28c6b2e545858ce7173915de34a8fcd0fca1e242bb458f925624bc6738e0e8aef1aa432984e1890e2e52174ca69190a2bec44c82e9012a3afa079c0f320ea12be30980b085d3340c0fb8afa83871aa45c641778bba426418a40f38d2205dc35680ad05d212bc2bb8ffd257a04a48e7821b0492176433784630b1e2cb447e80f311fa19fc55d8ac509c243e449485bd038620e43fe40f3957618d43bf80f3110d163e89d8ac5202230ac34a87e50f12121c5ca8ca31956203c59c45778d2205dc17492bd0226086c02080630a42137440942b58642044c95e82eb0082086c15a91770aed0ad610d82eb06420ad42bbd19f1f7d12be3f9907485d31ab40888e7300c2260215ad28f24f60ad41b7915c856b4a3c8318b5d24f249ec89d8d2482ef1cfc0bb85770a42137408980411a8505de340873f0d2204442488177056a1e5440082e909d233320bbcabb0b3212bc80886950fc61fb43c9879912de05dc56c858e89233b8424880c78d56031a340c73f0d221e0c340874b0fe71864058474b8b220c84007900322ee0e1c703874a8f07044483a888f01620e0c2f747559c322b3a39fd0750d97116405846818d5617243c541ed83da223c06182188c5717a4213459998d618ac0fb85988cb30a7c42285d71819134e8f286791241116e7c08dcd1ef10cee93a80608627116c41b42e793320fb44ba4105820a3a9c269428d90ee39e41108e8c84670c0c79541df8b9e20ba0afc1e50fe503ce0798b29166e2d5c5af833b168503ce562867f053a03cc6828cfb18fa33140af8ca481e70a74562867f041e19642e2873f12f21714107829d158a08cc3fe8e1703ee1a043dd806d00ce0b9c0ef873d0eaa1b3c14690cf05862a1407983130d951cfe5628ca119821e0c232873e8cb3320467f8cc90cb232a24a4cc971aae2b224a2c50123291d4e35482fd0ea51d5e17d87568ea725148ba46818d02083c3a98e18928b25248f2493b89f624ea497d32105fa2a32443cb931716363c5d842a981460aa4409478f83ee22a22c7cae70b1e07dc44346f98436) (ReplayFast.packedGroup 6 0xcec56e83a9219a2a748ba43a981e6019c33885c114be26a466e8bb30356267219dcc6105831704635424380ce03cc51a81eb000604dc56e90cd06f107ae09b80f31ef504de1118067000603cc3558243026e0a7c1d4884505820cec0f542c18d560a7c42285d50b1a0b021d4c06701e628d400190cd0c4a0de676e917483d726340f58a5f15e20a4442d89a8826f04dc07980671d3d04de00180f300ce433409b42438d56019c1bc846d048645cc1d4833b8222042c19d43a98c820ea2121c0f300ce088c355800306f234d494786b707fa090a1bcc6b70446019c00180f306f213ac347829f07ce26fc64a92bd0f460c1c1368267008e090408984490432407a1f3c64107cd13ae079800300ce088c35b837914be4a3c1fecb59247633ba1f3c067075303cc57843798446019c079837900c6328c66e89a91dba477c5d9437980ce03cc52f424380ce03cc4ef8ecd0fca1d144ef858b24b627ca111c00301e6019c60141c3a45e169a033c0670a820de403341b19ae60a8a033c067044606c40e18a2f190631cc4bb86a50a0223ca0d8c22300ce000c3388b8d145e06c44ce8e2b18d1070e0e1822300ce000c3388a2f171a2f6c44e897703620f9c5618267048626741d443e7842a449c3268e4285831aac32c422380ce18dc64182c10446070c03380f3171a22744818c7312ee099c12184eb0753253463442c18c6e019c6418681038507ae33887590eb60b0438d41c383d628cc03383a918ae31cc27981c322e90ea60f58a330446019c00180f317b6315c6398903035e13cc34d87e50f1236dc77f422380ce28ba0f5c067000628bc5ed8c57171a38ac634897709f6477a033c5511f26019c1d485510c7a132c1fe83e706ca000c91781cd053e03cc3388ffd0c56479435d91750cee1c4426d8cbd1a5611b424d816b0d7a104442287d720e2472c72d82231efe07ac16585fd019217621f3c63d00ce15441d4829f0c560f9c7d891e522ea19e465e825519c633cc5dc84eb13590f9e355863d00ce0ff41b2855100061a4c1d4922f099607346d3846f0fba34ac606865909b614947eb8ba522ea331c3ae83e7262217d2315ca59121627ec28093048aa30ea400186830c6a157c2a88a4f08de18ac1b2836b1a7a435231ac63d07fa0d941b585710ce23ff431a91e50ca6193c33d9181173a38b4665468387521a062b58ee08cff11641ee4667812a2042329c46f1a5634f426d90191cf62f3231ac9fb148a1aa451643a98c7a000c1d48a3307fa0dbc5ca8a3d17ca32743548d971cf50ea60338003075218d42af85510ab628c231ac00300ce0ea431e80f307fa1ebc1b782b50cf2184c65343a9a27618f41fe836f056a2e5451e8be50d5239ec8f284db0cf619e46468ca70752307a315c5c114ce357c33d8a448b9b173c44f44d38abe132a033c06709a6150618182fb13f5134e0338379800624e2033c37909a62cac33e86970fca1d1444e8b2b0d26019c92d8b8c89a70de40018bda86f30de42af85cd0d26278c33e86970fca1d1441d806724b627ea1bcc5cd0c7a132c1fe81f706ca0dbc1b584d30cfa0de43549019152227ec5ca8fb11a56250426d85150a823bfa269cb39163e2c2c35484d323c9173600185cd0abe28422e6c63d0b9a19f42fac00323ca1aa45bb45cd80062c621fec67107fa19343258da28b1f13f431e858e8b33050c597458f8f660dac423458b9212271a2bbc65112590d4635583508a9b15ac8ed430d8bbe0c3200dc565003515160159024854b174c152452f8a9a14ba02ec47100b913be1818d1489d715643dc428388ea162a0c5c18b26010646141819088d70cac4cf40cb88d6032a271c46d1c3d120e0bd80f921d1076e67b80a11955000e05884e3021e1b2c909800301e6099c136890f15be3ec4275892503b613ec2418b2b171a31a433e829d11aa184c2de8c7e83b7327428081da89d72d6465189a910ae3372271c11f0005134e81391bf2021076e30983e103b5132e0c1894b23c9000e90984af000512c60fb8d7689070284405867d16a50ad61b7836b184d02be1b785e6800702bc3498003021e019a057c0f312061b2c34980af12923252057c6cb1de203cc4819027015e2bc43a98bb2815f1a543f287bd015e0ad463f446b8116023c2a2446585fa2bc222dc6ad1b4e11bc44f4443a10634ca1a8c1a7254a3eac1a843dd87ba13bc275896687bb36e44c9438181a243f21bec39b10ee0a34735437b84260b821abc6690cc64b721a8c38b06fa0d5a152c2a525e50ba66ed8a4e858749e46d5839b16b90b063258e208493157c63b418d89e6430a079c693190e03cc3f9860b0d260b0418786190586391c00791cf022603f40c687f304910b0e1608619061e1fcc3559077206e0922160c11f01e50a8e151826c85372e545f28ca70da62ce2124c0f304920a6c95e826d0546498c2f786631ba90a8e1338f6f017a092a14dc0f308d621f424b88370b990926079860b0d264a9430c82491ad220dc0e6922f205e3de47c082231cb9092630c92a50d5634d483b90ca846b23ec6d5418d89b63e2488240f381e61a4c64340f38c1618640c691170d2608d412492a50bde198c32e86691b0603cc90989b7031a0a6c22981cd0a4e48bc72a869b1c1a3e143f782cb1eae1d7422d429b906e0a6a124c235254a03cc909818d0545)) (q (ReplayFast.packedGroup 6 0x73460d81450d7e159c2c888231f3a3f240fb89be828b11a40e68837107e02b40a244dfa57a086c41b9077015a20943a48c21016220fc80c84df028b308480c814512be255c4b081e712a9137e0d488131e9e137a35dcab1106e02c418d80ad1a6a07344b386bb03d2348235dc83712ce051672886bb028909960f48264838f00540e346d195be09b2367c0b10c2e0baa097ce5100e204bc3b18f0724711aee099812f0ec648e412d8e248d6f0a347dc46b18ffe06b40d58bc4813b3bcc04e82f3100d1a663d683428d173f7c21a8fe48d07344413446599796305c329ca1b155e192e14887348c8f08043eb45998d120a7c2cc81fd0fad0bd60d782f48bbf0a7c34485c10216177c3eb43578cba0d5a31ac51921dd15f6347857c8c57014401745f986ca0b7a2fbc10b128d0f1634683c48b17162c058829f0d1e39d416c45f58ce6384a2e6c6a91521170614f85c10b3207e43eb45c1853e17342e045dfa30e44346b882db019a049a2e6c29f0fae04340838075230d170695e85998b32460c2d3ca17230d166616d82d91cc24bba2c6d0850719162e18f8123051506fe25b81be8afb0a9c8e6455188ce248a2a0c6730ab6079a297c6eb1b8e10aa275cc8506de32b215ac2b5213512c66b9826687ff050c5bf430d8bbe0c321feccf90aae32121f3c6731a6d0c36186852f11750f167a880f7230d0dfe18a86eb0bb90d8635585cc86771aac1b0831486731a3c14f82b103f2473c35c83c5066f443416e4329864a17f47a642b79ae20ada121c07f029a003c0edc5751dc105b6087807e829b02c422c807f021e063403f810f016201fc259800303ea053477085690c26409c34a87e50f7a19cc4928243044634fc31e8c5718d20dfc0b6414d8966000c0fa892503b62da412140cb8ad20534065430b855e224a0c6c18d20650c263498c4d25550a6e4a2893b172105b60b6894083b7076c641416d971a05b45ca4243965605b459c422387ce31fa0b4c63f0f1d01fe11183fd001e1aac2ed85a720ee01fc176831524920ffc1f4823108a2029419d8243053613f434d87e509621d143c4879f104e2ea40b49065172a1504868825485370cec4868b53245e2ed2121c33b14222fdc5ff8b7712661664836407f87fa0cec81386970fca0ff400786ab044601fc83b85a704860a6c18587ef0eba1f8c39e83fd066e0c245ae90e514c50c263f7875d0fc61cf42c587ed0f321f943a283fd04464a1c18481af175221642a082d7065249ea19bc4eb19e50c2e3f7875d0fca1e7c3c4870b049a2d4c5a5886b13c606bc19b833910b209d45a282d7161649ec8a5814306161e9c5398ddb160e15f4401429b84460ff43398c0514222fdc5ff85bd16321e7c8138b77241a4b345f6846705ae0a6a121c5a707fa003c355822300fe41dc5f790270d2e1fbc3ae87e50f12176c0528243096215445ae8a6321ca33ca2a8c22307fa003c3f7875d0fc61cf4355907709d613f42a8858b866e06bc86789fa8aa31fb43cc8da9250d13ae48690cf175d12c63f2870b16a62d2c4f188951615090e007869317ee21fc0b4829b07fe434417582be80ff088c22885a707fa003c111807f2492114c12189b7046213ac5f786970fca1d142a89069152218fc258455192023e0c53d424387fa26dc1fe8a0517ee2a9427586a7048501fe1fe89b70b4e409c34b87e50f7a170403f87ef0eba1f8c39e85510b1a162c57a458d97de3ec47c192451521154681386970fca1ef42a8807fa04e0ff4552858d00fd170622982228b4f438c111458d9c322a7a2c5ca6321da33ca03fc63f03ee38640c18bc7141601fc5fd455194f6409c34b87ef0eba1f943de8e19224e27840d78b4e8a8349e45ce92cf148913ae326864b0cfa29ec5a989e3125e18fc2ac878e8967114405843fd8162114411143a989fa23ca121c63f23c9088e2ed822304860ea46398b2b145e2f6c0d7830322b22ed21d4c3a90bb6088c51782ff17190ea603381f504860ff431b85db01620cac1d4824d00ce07d41118b2b0cfa184c34b8c7f0fd6083c2de87250ee617dc114822b0bf209dc06f84370c8e1ce414c43a98bb6019c0fa822304860ea44ff84b28753176c25782230486019c0fa83a909674a441fe43a980ce07d435b8f5907510cee2a0893884471a4c111824300ce07d431e8f59096613ac19d86970fca1ef42f3836b0c261d1a275cc050606298a259c06703ea18f41fecf930995088e03381f507fa12bc31e8f59204e088c68343fd81623b842a586130c7a019c0fa8f590996298c17f8bb887cf33cc0508ca6827f019c0fa8f93027e132a121c6cb0486003c3558d351c562cac6348c570cfa1a5c3f2878921ba05a61b6816887532af41828a2884871b2c00786ab0d7e34d42a5863d00ce07d4265833b04861a5a19dc67d0965090e3f287bd0bce0dbc6a042238b7e3772033c0f300ce31ec09bc0f300ce04dc111833b0486330c67786250ef50cee00180f300ce4332121c0f300ce3a7c03380f304862b7419d424380ce03cc74f80f300ce18940798067044604dc661876b04850cee1118a2d026e019c0798cc284871aac69a8ca2844704dc033800301e61adc35a82231806297c4818cc319de19ec0d784e71dfd088e09b806701e63dec66186ab0cf607ae7158d350d3104de111813703d6090c07980670006) (q (ReplayFast.packedGroup 6 0x48943db839f049a012c37b4181853e1b3207fc15b0a52054c7a940ef8bda218a073c3d3097a12d46b640d582b2056c7a980f91bad02fe4718f5280a301447f3409b809e00ba028c0eb1cee039c771803301da035402880ff1fc602fc7f280ef0dee026c0398105a43e4b6a04dc0ef1fbe10dc05f8fe51fa609dc0758e7700aa039c771808101da3df406a86d501361e6c0bf8f5281df03fc7f180bf1fca16ac25c92f6817f03b47be818501ce3b8c04080eb1cee10e47e9827701fe3f8c0288055109a1b641f080bb22fa041437b819110c602dc6de804d017e3c740c0849d096a12f437081e501de102401741819b7a4a8c921835d055a17fa05fc0bf017606020c8c0eb01da02fc05d92db030312fc16a41059cee423496d92ef093a12fc0c88fde81ff01447ee8fd304ee03ac73b805501ce3b8c019808101da3df406a83c1253e1b5407f8fe5087206143cd40ff81aa03ac0738ee301da3df40288fdd1cee00cc1e0929f10c61b5c8cc8fd3017a026c7a9815b1bda025c7e7824d1ac1026e36b91990daa01447ee8fd304ee03ac73b805501ce3b8c019808101da3df406a809b01c21e6c7ed81811e3a03fc08284111fc214fc7bb41059ace026204dc0bb017a02dc21b84331fbe3f84322853f088e42fa028cfd304ee03ac73b805501ce3b8c019808101da3df406a8dbd020a3f7c21b80511fc60efc94f86d501c21e6c7ed818502fe06047f28f531e3a218c07f80b70e9a452434782d1051e2282028c1051fbe10dc7e9827701d639dc02a80e71dc6020406a83d700a2082c90a919910c600cc2f68e631dca093404d840f092e1c42105c0ed1efa06147f285ab25ed01460768f7d00a206140c08fe509763c72028c1051fbe10dc7e9827701d639dc02a80e71dc6020406a921523320f5c0758e7701ce3b8c01980d5016e218c2f680511cc600ac772822d049a187404b84570a1a056486541059fa609dc07580e71dc602040768f7d017e02dc6de83c706a648cc85d849d020a233425f84b51fca3c7496d84390dc2218c07781e50c55041691983c7017e0d4c85d90911fa609dc0758e7701ce3b8c04080ed1efa36f47f18133020a082c78e827d08663f8420d860b1f5d09f624e8353016e1b8443180ef051a18aa082c0eb1cee03b47be8fe3026612747e9827700aa039c771808101aa02ec7f2859f0872061413e8ba302b2056c29481051ea51b368e192da8c6b185c64346239ed6386229cd09f0d5a11ae2a586be88570b9496c8263a38201da0fdc46b1101036e35e86ad0d560cd4207824d0c6a362c39a81fb0bda098c77c842b1a9e0fa486091c10dda45ec2bf92370a720c8c36684370076188c06d47358cc617bc212826c8c6b198c100826b084a17ba19ac6170669185608a92488b830b9434480b10e6a185431a85c08e6b4b2c05841b58af210c40da47118bda0e32367c6710c32182c34e8aa723b9088611088128d830d242088d55215602621d1c0cf1bd2118210bc1ad1dd5064601883a3207617cc7ee4085a2522bc202cc019005a01ec04286c10a66016435686630cb61aac1f490c10dda361419180810a7246343668609236205242f98b5d03220d0484786c4810b1ab435592110436353410b85370be2052400285390876033404283e91ee246c436686ed08a6016c2cb81910d891b0600286b781620c821ffc6ad0c2e30d404f8a1b07fe1ada35dc0b1001d1ade33184cd246d19b60d288688cbf0804079437b8cda197c1bd43dd87ba15c488b469d8d2e19e462145419fb603d607a8e948a7b063436044df84023582266d1c1220e17ba264c0b511ad11ae482846b035a2fea262c4bf0251130e0a6800e89231ea46614115822a1864209c413013e0452209c6170229098633986410f7a1ccc38d880d08260982234c32100090a3e26284cd03c90a3626484c303c909968a68dfd095610d493f8dca84430994147846904420a342518e3688d339ac2518e34851f21dc1138225112d099635b84a31e26363471c41b19e36204a098c53d1cb904ae05882eb0c2202c40958837064200141f4814905861bb2095c0b105d61a7c0958131055e043c009807b004a086c4098de9183504c605882eb0d3e04ac0588daf1b4e030405b8131039215ac6f14131825636bc18d80c5016e1182095c2af025504be7cb8f9b077a3972031d0770e5e10140318406825704ac087883701620bac34f812b11e204ac05882eb06363c9c0d89227248607340988d2b023e1a7496987d306420a3c430812f247d06c669a812b826202c436781b1210a20dc1c682651836147c92190930d7e15a4095817902ea09b4147c321105a245443042659bd206c605882eb0d3e4af410d883708d105166ea826c826306c40a286bf106e04c46f4856902f2306c28f85911046099414741318362051495e821b106e489c05882eb0d9e1a7c2a08c1b0262438c2c884de82634af410d8837016236ac0e6832113ce04c42484541a57a086c41b80b120ee36ac19089e7092204c4072826c892340644af895712c215044aa4131826214f475441b1828a02c417586bf0ae60c6c088826725a60aac085869d092206c20a2c0b105d61a7c0a24469a226204a0a2c145021e20dc55884691836204c05881e91c9236ac7e144df90460a3a234cde9028b02c455892270d9e1aec95e821b09be) (ReplayFast.packedGroup 6 0x304019812901721bdc30891cf0fbd02e60048129016202e447b412981c236f48638e7701ba21540608fdd01c2431c73b803702b2041400480511dc604a404c86e30db2423437b86110e260e5c898412980a2103c208909307aa228c7f0410581c200cc29340e19fc600cc8228d8101c103be2cf874f253d03867f1803318350306060803301c2306c7f140c180660302070c03301c20306060838d0c2e149a060c0c1006636f4027887481cb03bc30e40e1893a03847ef8fe3020a39dc0728009084a106c77180831fc103960708fdf077e00cc004805123360d547f08083048e3b8c3b680e510921c647be8159062e45547f24105809e014403c40c181c200cc07e80f7018204147f184d50d0e4112082c0c10066071c2938dbd0d0e17a489b40c1806603dc78e80e11fbe013c060851f1fc5030602884a318620efc06040e1809e00cc6de834f06a60e3c20780e11ea604a4082802901f603dc78e81570b8e393c89b8685185e122a0abc35300120e5c1d983b122720e247f0849d01a210b47f2811b0a6a1bd40b783f704961692082cdaf009e04141a741298066013c1a9834f02520094011860b109d04a6019804f069e0d4c31640e180660382082c35310da217c15840e1809e0d3c04580f906a618b4027811281bf01f473b405380a201ba019c00900a2014c06f8fdd020a3f841a480330e26455407090c70dee259a070cfe51fbe12040048fe30776127c9348c3109c63df2019c0df020a3f8409480e11a5600ca094c3b91fba0d242408009093a387437d8ee3007610441b887610e8637f436e8247211a3f7c1e88e7681c3041424784950a1600cc0708bf2820b014c028843b08c20414092c3e11fc500ce00485910065041602980510876118406f84db1a5610148c490990056126c7ef8105093a128c24f8f1d022b4a6c7f241058df63b8c7ef83b91fba00241f28e771fce423421b86d51bfa038a070ce230841037e24c8064818301e473b4083877e01ce129908c80a736f418d404b80e6037c7e94033a27a3f92004c0511b7a00247be80831cee00cc7f18643032a47ac914868f0096014c0e790ef208a11b4372831b0579014e0048f7d1b7a16d2025c0091efa020c73b80330c8603dc0ca87f71fa600247be80831cee00cc32181950182112c028804b10d23f3c13885af1fca16748f5849d2452014c77180d700aa36f47a9821f03163f84398896c809700247be80c10b5e3f94227859d1fa6020c73b80330c8647ac24e922900a63b8c06b80551fb644fc40a8275009503060048f7d010639dc01980510c8606540e5817500cb36f435f404b8ff201b484c8f5303163f82019c0531dc6020c73b80d700aa02040048f7d00a216dc01981cb057605f40cb81951fca3f6c78e806507720f341eb8fdf0d163f74255804a80cb00247be85b700ca00ce1f0815900a63b8c0418e770066035c02a808100123df47f38fd304ee030404b86df0dce1cec14c832b23661f240be92811fc90306126825104b63f3c2098fa081230934128825b1f9e04547d04083801247dc7be405380123df40b980091efa014456f8e770106072c2db864301ca113c029408395be39dc02a92631fba00247be817d032606640cb8f531fca3f6c04180e51fa6103c20f80df04ea3f841a484311aca3552032c0b10399014e058815680130144004800b80de39da004c1a900ca04cc96d8fe301ee002c00484bf098a049c1e280cf0fb100260058065035204cc7f181051fca4b6c7ef868b024a014c00486b90902125c7ee86f703423f6c7a980f7056207d41a380370106061406e80551b763f4c13a80e122fe1d848be85b306ea0e7c1d0863d093a1294254812907ce0acc17881d28013068406680c10d163f940c280f701ba01546de81590562043c048817b096e1304264800882f704a4290868905b102460ac8fdb1ea6020c2ce8fd3066206e2004c0650dee3f747ed8f530d163f7c07b80551b7a127425b84c103023b8c0238009018e45a2029c12500ca06a40998fe3020a1a2c0058fe5030a4b6c07b80dd00aa36f436681270d1e127425b915b01223b8c0448047111e02247ef8dbd0562079487588a11f9e3f4c7ee86f700a63b52048cdbd01ee049c8ad84b70d1e3d4c7f280dd035200cc0ad818901223d4c158810d021e06440bd8027011e15d47f086c10bd60e547ee41919b7a079446b88a106c63f743608fe08313019435c84970a161bdc50e412580ca06a40998fe3020a1a2c00592db01ee03740cd812505263b8c6b39149096e161407b806500661274347808b1fbe36f415881e5009a3d2c450872d1fba1bdc1268dc90061002e14f800a80a745f4018400b80163b8c03281a902663f8c0828fe5030a4b6c07b80dd0d9a0d642c29227098a03040668f53093a3f7c345815b00e23d4c7ed8fe503023f7402782ad10da3e841a2835500a60e7c7f08fcf0ed214d48e2816f0c3e0fe20c0cfdb01020154025c04b0061002e335866100ca06a40998fe3020a3f940c292db01ee037402a80511b7a011c0c081a103363d4c14f9227098a002c05482ad2052346424b850b1d8e1bdc3a3400b8d163f7c24e80831fb6011c0448159001207bc017834500160e7c025d17d22fe09d47e9400b80a236f41dc86f7084a0e8a004cfdf01063f3c13f8189253a4784005800922fa))))) (q (q (q (ReplayFast.packedGroup 6 0x116404f85b708be0f8c0e48197032a114c07991cb08b2182c02482eb053e018c839821910260b84347910480c73ef405f404981e6012414f91bd051634742f78219017e3fea024c21d10c501165b78049040a012430b84590c16037c2e485ef1f4a01141c5910503d9012622c807b08b2185c03180e103ea185c305845900c61aac6f480e3016220fc02480ef1562287434e87e70ce2406460c80f98abe190438340efa032305c5578a1b179602541488d470ca5038e031820108b2185c070c0f31891018e30b845901be018c2c98ee080c73b8430b84590c16037c2e4921b076a1aac2b1856b0d963c5c68b8d75234e10142f780e310c203bc14f806301c20b3c2d840ef8d2208d4154811881c70a1c2e484df0bdd0386157828a81bf116406f82010c1617247d286ab034e21ec1028617016207c42f680e1064201ec17580090b6236ac07a40e1864201ec3e7800901ea36ac91f8b5d00e2019206fc6ab1bd217242f7861901be142486540df8b9218642f786ab1bd205dc2b1917109a1035e6048cf9035e29a206ac11111a200b40fc83188183083c00440bf81824b6447680bf01821f5c14f810b0222223c2f78383067e125c31090d9059a204a060c0c105ca18342cc40c1817e0abc3f981fd0c32010c03b8d350a4a1c147fa823d1a5502fe30b861909ca15ac41b91970c2e136c30c84e50ad620dc30584431a12490c05ccee10d7e38ac7f883ff0b0e16b41cd8b88815301dc69a4091a54217cc79b876e81071fa426740738fae07fc215868903f207d4323829f193a14e4308861b0d7e43c436485df04f2226c19c88eb004205d42ea87e917ca309c46588c703660ccc457897c80cb47e4750405d8df20022028c0430da1012e2b6856f00cd00ce85f84d680631c4c6f480a88017015488f929e801300c47ef8065018200cc004800b0ad615c424d84712545002e0058f1d00ca3f740608fe30096380c73b83c1010500260188fdf087a002c78e80651fba03047f1804b0066167400486db0e3e02e402883af093a15c47018e770782141c025800b1e3a00cc0188fdf075e131c6de87c1055a014e229806680a300c47ef80650182012c019835d1a66473a005c0311fbe36f4005802b01f603f401dc43d079e1f02005c0651fba03047f1805100160ee41e080de801701cc7a9800b00a63df40328fdd01823f8c02580330b3a0024028803b0db61c640db8ee30112011c2988f6f0226017486882be801700cc00585af1fc9002e0398f5301823f8c004805118ea42dc36d800b0107012c019800900a236f48468ee320ee3dba039c7f900e63f940c780c11fc612840188fdf00ca3f7402580330b3a00240288f7d0c9239dc01b803b01de1b5436d914d0e321c7c08e81bb0a0a0acc1958481001e044c0aa881b009a019a039c04b1be100ee01b929e806301947ee80c11fc6012c019859d00120eec01884810ad6126c07e803b1e3a128c91a87971bfa4534132824702363f9405f8fe0807700cc018856b00ca030424d80fd0ae212047ee83471fc60eec00491eb1efa49a408a40318062114c019403181823f8c0328fdd0776012c00480511ede3b8c0188fe1082200ec78e8e031cee091484680830daa127424f875f23d63f944598f7d034603fa01dc0311fc201440258f6f1dc601947ee80c11fc60eec00484a300e6002a018c05100963dbc771839901823f8c019859d001200ec78e84a300621a2c2d78f7d012249747a940918e2e06da01dc0c11fc601947ee83bb009600cc0048e031cee423436a8dfd069a3f942d781a322663df406a803a8063012c0608fe300ca3f741dd80330b3a002425180310eda42dc394811b1ea603e44718fe5031e1604294815480cb00cc032856301c23f7c06b809081c300cc032856d09320d4c1e5919a81af0144005804b00a201942148ee301823f8c01980090106127c2d48fe481a7056c36040c1806636f46b540b988b200ca048d08b1fc1012e019856f00c900ee7a984db007600cc2ce80090782012c122908d081e3f8436d843b0e3206dc7be85af245247ac3479253043e4264267404ba11a035c3e840338066056402583b9001202e477183e51cee3f4c04887b4817336f437d86be806700cc02880b9083e3dba05cc05100163b8c04080c11fba012c1dc800900aa423406b86d50db237f41f083cf1fc63f7c1a68fe51fa63f9c13b843722fe038c0be80b88067012c092805101c20fc473b80c11fba3f841a4804b077200241e78fdf085e00cc771908d082201cc36a849d093e1d7c7f283f3087e068c6ec40339fc2012c1e78fdf085e03047ee805101c20fc473b803700aa021c1dc8089006605640b981711efa3d4c06e929f11ca05fc36a8fe50f3610fc0d1826f01a500ce023803303a203867f080c11fba012c1dc800900a23c741f083cf07ca3f8c7ef8e77094600dc0708073048e3b8c3b687711ede42dc36e840f02364a7c1f58f531efa14a40c9815081c303047ee803700960ee40048159048a3b8c0b981711efa3d4c42e929e81830f6402540b9887e22da029c0531ced012e05c803301c2147c24e80c11fba014403e8e77006e36f40828fdf00961b546fe8031048e10b47f0931f08c1012e004804a820b147c03e843d01ce0ab443140b981723df4028807d018236f437b88830e2502e6028807d020a) (ReplayFast.packedGroup 6 0x19742a49273001e00f2019c50b002a15c49748d2b237e00fc156889b00d6015c175887d0df20afc1d38033064215040b89176806745841ed803280d7387401f82af235603b434c4057855e144a01fd1d91c3900f634388ec802b00540c9829f01b600f41ec850b0d1e11b42b88e1d1a561af402681e500ae00fc0af40578a1611b40358f2d1a92048409190b10b2d00f601e80db0336187201ec01503fe015c01e857d055e005201ec03d053e226c6a54057807a0a7c2fe8844807b064400ac10f007a484c28582d7053e064c23680570936492c1bb87d70192020c93a801481931a3c35682a304ce3fc411f800523760b1c1e440838326036c14f868f08da068c4224057807a0b5c0c9868f08da1af40da403f81920a14041403d822200fc93a8c0d00ae0a7c01e8845007e03c62e987de80af069c347803d08da236426a403f853e00f442280db0336174430e403d834e00fc0d2857103260acc24e84a70afe0e7401e8057031e0d1413691c704e6052c3a880f10dea1b0c0ea81d70a66484429b418f8d5a063c8568005087e38420c7c39d00ee1ab4347846d09b21b14860818f1159069693a80db053e1a3c236849709aa4a0c1a9844522720e4400a86ad2316099c1438e11034a111a00ac46d002a14b20d3d27501b60a7c0c9868f08da04840d38497009e00fc0db80b5072200bc6b9845524c609aa0dbc6ad03520d5481f41b589620a8a0d4c077225e00120d3c10f0222069c090927501b6066c14f81930d1e1f5c30e82cb225e22ac6a58005218218220d3c56523ce34aa06dc29f01b6211410092751e79036e35e92770cc6080c79c80db0d5a064c10091a080f301dc8858078834717640af84b08337143487841938d5611b48b985d50bae226c6064015802a048434781930796485a0c9c3d7002906461578c14802b00ac00a810b1191062623c82a70afa01dc3034015802a01ec23c8121054e00ac3478189119e15f403b92e3254d062600a807b08f20484153802b004600a43478189242e23042a284451a8a062e313919083130b940058d68830b456c68e41698b7a05a2053c267014d06062f68d5882ff173c8e4860882fb2b7c8b0826c82f720dc31041778c3602c2060c0c116b105ce34681de82e301fc947416f8cca493c69941638cfe32f2048c2810121057610082b082b7050c3ab415782ae23bc48881af1239055e4a182b91371054634382ab016a09e418d8fae826f0c0431f873302c635da099c63d0ab604b61b7834a825307e413641258c4602aa08ec6ad229e366a039c2e500e5046e27b8d1a82330b942ef40ef8abe03ba08bc641049104561ad84410c4e1efa082c3fd0cad03fe33981e68083010418940fd87be00fa064c477019103ee3328ad081f3153c41440ef8c822082071c7db2089037e1dc860081a713d43ba836f215d031635586ad00b246a2061ce150dd2099a05fc86512d609b205cc30501f102a61728689053e0cfc03b8278810f2e6c49f8117161102062df82de80c7018c28c89b280d3103c09b406380c618644d4406388a201a403184db0a16043c34d87ed0f321f943cf87bd00ce07d46938183131e25cc48385f502ba22c44cb40698d56018c26d869b0fca142c3f8879f1282264c48586a905fe48342fa899b21c625da031c515134901260878066808b156c71f8eb1103900d668792230681002e71584530c6a011401a80f308b2018c005804904022b9c5158c230541012605882011419002e04386a50c6a114c01a80f300c6182c22c8045016208044db800b0d6a0be2005c04508b2018c01a80f30c6a02c4007820500160e6402480691a3e044a034c453008a00d422c80b101e6080435286350c16021c4db86cf00d219c40058cc70d3602043f28fcd073649bc31d8ab4810f00d407985ed08b20f72040c0350d4a182c22991e50c7231fa034c0630c2e321c51e8617190e114c01a80630c16116403487850fda298c98590f480d301a45178369143901a698582e8806b185c2298c85006a018c229861718ce11646438cad14d20da40588c091366443c6fb805583563d1a01ac61708b23122005c00b08b2182c03186170fbe321c8e7400b80c6185c8e584590092114c01a80450bb602a42dc8f610ade02e407985ed1e6601540058eb31d6a3ab471780c5082213dc4b4400b9b2601a47cc905720b24154810904d1df6061421c8277078200dc040800a80d3031415785b080ab030c05f8d9300aa140c034812f209e3bf482d80d3025a3da47538f3a80ab02fc043805501be413c77e905b1f3641748118037069210440c281b506e61dda06fc4fb184630741f68c0a81873acc75a8ead1c5e140c27d8411181502e605c80c31d663ad449b84f91959030e05f8071126d02fe7cc813320a902e64c1896512ea02fc1b48eb32042089c82685ed1f8902a68e585871ad5018e05c80630bde198c69a4063840a018c8e582af0151018e05c8049006a030c305861708b2018c2f7810b111d02e602480350ad6182c22c80c32486185c8e584530bda03cc05c8d08818b256c4b183ed12a9030e2b585090b7102fe17389ae8093114c022907f0092425a031c0c3004a086401380c5075e02dc009807901e6237c45f837d111901263318005099a463201ac0490c3200d403191910b69018e0228e2b1ec1012630b84590162)) (q (ReplayFast.packedGroup 6 0x3cc66e806b0d2e484c3f687ef17ee1bfc3ae811b1336324c28081b3021e04ec45a8a4e811f023c66e8045186e11440228c3718d2184c31e8f5919c5023e0228619186d016695a8045808a0ee40588bf719d2016434d87ed0dfe266c038808f149e06ac09d408f808a023c66e83b901622fdc08d9060811f011467480590d361fac39283b9133601c407980b10cbe07d45fb911d15c5011630880b3022a2b8c30b8cdd19c601641dc808f1696083c0588bf700ba0144022812b19261a1c34f846d0c421f4c73e408f822a2b8c30b8cdd0772023c17280a9106e229c64941158c2e337467183b903ee38643e28727045e0a4408a40658712019208ac0b117ed016626d83b913362aa428184ff09da324c6748cd7196a05dc09480930ae2176c172846d0d0e46dc1558151022a11a2022c137186e0db408d813f03ea04b419581f715c6011466b84f1133601c40d98f46808b4b6461b836d0902176c02c8c69071a051c65a8611008a338a0a3cc370a2201444cd8aa921fd016683b8321028e016472383931bfd04de30d811b825a33a409b8c690c7a0dbc08d8ddf02b104fe096813f19d204dc634863d06de046c7ac8159986e184c671413f8902176c30d8c3706da056409f8a4f186e266c038869f106e01dc2c68e9682b30db409f81590f1a1d942f185bd0c22338a0acc4db06da488209fc61121e2338c5a585bd041e178c3e28727016608aa09bc45319ae13cc34d87ed0f3204b48f4899a825b120429c84531ed904a60058cdc8247131c3034119994213e4620406f8a5200cc0378459070d01be0a18529006604642c8859b00de052c69a4119828605646c48119024634d40e641238232050c7b1803305c6343c44c8f048233050c4d98f45035a153467c40eb8cea08da06dc30102d10366182816881930bac00440a18ce624f2036cf711e0611ec036405f812e187422c810f012e34245dc8cfd00be33ca011c02300560afc8fa40978bbe43c4344861b106e01dc379829f0fae02841ab8097210a1ae204bc68921e2186c41b80770fae025c050c29f030a06fc19b40978fae0134344861b106e01dc37980930b820a7c33483570e5a03dc09186b90d7e05e41ea8683056d023e00a8118810707dc041405f94c6167402f8223194e325c34d87e50f12438c9878ce280bf1674000807f15ea005479082ff0d5223cc31b863d18fe0bdc683403980fe043c121803918e6090c01c8c9d00d614ec29c85db0c7a046c0524039807202840358243183200e429c836d09e634a434d403980be01ac121803918162c8404786d31705023e27e82431642130c62892490af62e0a01cc03900d6176c05240398c7a017c29c807f02b2000427e85a106d6163c34d8f01011e1f943f587ed093a1ef43be87670f320d9c2f3841508320f0c084843101b200e404b883d0749017e29c806b0486130c0a686931cbe032406d8bcf162218f402f867d1bbe1a545f087e50efa202420a40db848605340508bda819301ac0a686931cbe14e41218bd30a56327431e8d1a811f14e412182fb20221a5c3f2808f01d62e52047c2fb171901ae035808f02da036c30980c881d718f409640db8c7a00047a08f011eb21f941b781f50e8a2b3c59c925b172903260b682430445023e03f810f00d605345ff80a117c901ae0a6824317b6090c3098b2b18fe3d043f1873d248a2e32000c08f0192090c03580010c7e09342ed829f03ee3d64531868d01b628444db84cb17de39cc2dd82151215036e14f92130162042c171909505ae461a064c63f049a04fc047c10f00d703240a6824d0bb6484c17181f5212a0a7c035863f049a023c7ac83c51db501ae29c863f00d6032490981f5011e0bf414d869b1b861f9432a878909c10326850808f8a7218fc047406b849a1a4c0a6807f098601ac924861505da41d40f4810d075501ae0a685390c7e090c035808f83ee132a035c63f0602355c5fd8be101422f5a000c1f702b201fc182863f049a176c265808f0a72154c2ac829f00d602c417190950192000483e40c98a72152c03f8f590c9a1a5c3f287bd0bce0d9470e83c519e5023e03f83050c7e132c2ac9213011e1f943f7875d01062ffa047c6970c9a2ffc10a89a480d70c1431f807f099615642a985391eb23b940358697000319dc973800080d7156429c863f0fca1fbc3de875d0bc216ec0418a0500d62fea041c137224d01ae026845a80d301a40fa806b0c7a023c041830509a5020e0358a5900d207d431e85570105023e03589cf0c7a01a40fa855f010726dc265406b95e201a40fa8cef1806297c0d78291224e42d42b04057a3de473c853403f863a285201ec10f0066005401e9229007e125c03583b709ad00fe01e810f0ae2073201ec01505d600cc01f80571f6600f400a84691a6900f608780150079015e01f810f002a15c401e403f807e043c019801500ae020c620807f1891020e0198fb30ae2023c21d846101d6232c094835b181901ae1a98fae80af3e3c01f8ed31b2a043c019801500ae3e340b08713064e03ac1368e57009a367c7c5841118f601fc35f8c1717b212541e08d8680af3e3c01f8ed3021e00cc00a88370732015c24c8f8b11961044620807f182d015e6ca86be807f043c793403d81ae01fc4df4033821e00cc931826d00660f1c28581f90066005423692e1240e) (q (ReplayFast.packedGroup 6 0xa417282af1bd2019c6fb402b88a6008a013c005004600a417282af08a6002c35f8d3500960402002c017000a20dc2c3857f004e0eec3104027804600a41728017000a02c42bf85ab0b6e0fd40158523055e043c02980268057161c362843500b6196c35586651f0e347c26c910103520b1c165814b226a01b40a48323081e0cb43e3402380520b94058802b00621494293810f002a0734157883700460fd2018c01700520b9401586bd01c605ea015c029055e00ac01482e5002e00c4822804f106e01ec4d99085013e040487f407b80560014014804f106e0b94058829f021a029c01890450a7203cc30e86bf1fa201ec37d85750ad21124231826d0135013e01482e5006241140158017000a02c40e680a90046014402740a9802e001441b812e814f00a41728031208a00ac00b8005106e013c4338005002e00a4172802b0062411441b804f013e001400b802905ca00ac0189045106e013c05881070a72187435f86fb0aea09b403d846308fe0cec242809b8d361f943c4848711f22c0c14b407b8d1a0a7c33785fd1025013e05881cd025e035c011814500cd00c6015802905ca005c00280b11a56043c0e688370062139409780d70636019a018c68f08da135414284ce805700a417288dc8047035c07980228053005c00280b1005201dc2d8802b119607040ee402b802e00a400280770b6235ac015810f002e001401485b10a4e185c3088096805702c49178017000a00a46e285b08053010c3eb40198016187200bc0190c160064346833f002e0a7c058802900ee013c07b8279092619bc194852c8053001400b8019053e1a341658029016a2324002801700321a3416588f10053198c3044027936630240d58a68803302c400c85ed0c2e00a200cc61d05ca02a437985de802f02c400b82e50032009c30e802981e6002c04f80d70162073419f83f50d7e126421140278052041c14f810f009e1a3419f80270c1609e2013c29f0cca4634013925e80530cfc05880290c161072014c04f0d1a0a7c0858493004e0b84192918d0a59009e346829f042617f444591910cdd008e06b8157000226fa00cc2af002f0a7c05880170d1a3d4416d83250562084c346833f00ee0a7c88a8181053e39c40114017853e005c16d86890c5249c200bc33f0162005c30e862901e6027c00589b325660cbc6b48892802f0a7c34482dd221a4b62002c005002e00641a980b10052009c192809a804f00641a980b1053e382400b8005004e00ac053402780520d4c19f80271c120a7c027883480530d4c3e583531c120a7c0588029005703441c083ad24f900a61a9833f004e450c1d885c70055009e704829f01621aac03b811d05c20e040c5400580320d4c704829f0162009c014812102064aa4375866f07020012014c33f06a6382401884c722e612fc35581b6804f006401380f70061009e00c8017024216541a9804f2161005e00c835301e200a419f83531c120a7c01380170062131c25f81b70cdd00c695480cf024d005e0138029004a005c1a9829f0062125c1c9885f0fae0b942918843251a43048c84031804a0d4c14f803100f6043c0588cdf07c607341d883af0fc205bc6da407b8052009400b83531ff60e4c42f80bf06a6009401480170726217c7fd8027257a457c0ba852f0fbe0eb4152912b014d00c6018801706a6382414f88931ade0b943378493257a027c1c94031804a005c1a98e09053e01ec1d8821305ba0b840c5803111a501ee0148025002e0d4c704829f016211041c0800505c20b6c88a821305ca0ecc4d9884501e60e4a018c029004a005c1a98e09053e0ec41d782131a960b741c982e513661abc0794027802e0d4c14f803107620ebc12a802680631104317402b8216071a013c60b0725006614f8031005a009c015801906b60d741af807b000a02ea03dc03106be0d7400c802b004e00b414f807b016e01e405dc8eb0a5a490a05bc35b053e0b248c887e88167039c1d740a78762462c0474031887a1f2c3ef8837031600c4047c29f0bfe180c263925e8063023c059803101620c943ef80a7055e00841528d11237215d42b79092814f10f40588325014e1f7c41b87cb0316382414f85f70bf640a2053c43d106e062c35f80b1011e02cc14f843d00621f2c3ef82c5058e0434197883703160b9405388690d0617fc073846d055e204c06f90451a42012c4d940a7853e043416382c501620c9441b82e5055e17dc053856d0a4e1b1a053d09300ce35ac0d889b2808f205c2e38206806310f405883250fbe20dc3e5818b053e00c402382af0042205c72580a6806310f441b818b002e375401840b3906e10f40c587cb053e02cc23c803a816702dc3ef87cb053e02c4059802f0a5a131c395837a8167023c15780ed017602f405b87df0f96023c172829f016204342fb860b1912117c033852701ae411447a8f96811f02cc70487df0f9620dc03b808f01620c940c4829f042618140178833021a1c8a059ce090fbe1f2c41b8077011e02c41928189053e3d4426388d70561023e14f8d1d02460b62035ccad19f229a407c8bbe80b3300c88c8be4801b06bc006404580b233a4022861b186d016602c8045186e01ac33c8ce3011e2b8c000860f19b9023e03591810c9e016466b8045186e00cc6498539196101ae02c8cd70d26011461b808f03ea) (ReplayFast.packedGroup 6 0xc403c85f100b64064107805d00a2185c08780071882421461380ff183100c650e807d060600c203ec089188e171403d80792032001458f807d188219cc31b8715236a22a40fa80b1179a496c5c04089800a17c458f820f01120014157805c811301ec35591d90d7d01f630b805a80f7016c30b8079188200c480c80db156101e62f8805b016200145e68b1f041e01e455889890c2e310203cc0050162152c02e80510d7e001e0038dab0291016e02d807381622f3417d8b8080db02c4002800e80b7001462486bb00b6312400280a480b70014058805b161a182c3788bc7041e032202dcc4901e607d432f80050016027c305800d1561015e27b929880a71a9c2a9871a809f073469d400da04e0a440298f41009e1fbc4f1800d16a5014e6218cf314c613f4785404fa10e47f47a0404b802608e2023c2010c32185c3f9804724ea096400282eb02b9011e30c80050c2e1fcc175800b0c161864127804701fa186430b860b01ca011e30b87f3052900ae30d80048053001426186ab000a37a403f402380261f943388fb10e3500760878a2e8027004c00cc4590009004e34d8cbd0d2e19e434d801319e614044d640138026183c00c40138026005434d86970cf2007427e80290c262bd40008cfc803b33bc00bc00115d5004e0c6869a800b001400982e512ce007400c8c31004641bc3f287bd002e197c620802b008e07d46938c46808f01440b1804b0d7e1884291810f00a500ae01180170cbe00146208019016200740b18c312032311c31b802b22ea14744f3810f16f100ae00b801305ca008c00c816300a21494310846a802f001400c8c310026259c058802320de1fbc3ae801d02c60b940158525002e310407981e3013e1ac40e68ab1224e3e145e48b64805700140058c411562006400e802302c6001409a8c468047004c172802a8033013c002801d188e001400c8c410b7e18dc00982e512ce40646248b81042a0bec5588015184e445c68691751876153c010ce2b00890066305800500260b9430e8c4901e6197c058800500260b9400c89670c3a027c35881cd003a406414f80430bd631241fa884510f619c429c8879108222248408884803b004c157801d0d56004c1728023008e1a3c00a80210c3a4a942e4809f084d008600a868f0026014414f81f324ea1aac002896705ca02c485985cf004245cc18a817f0c12114c1fd84c7016641140e686b10261011e00e801305ca00140b980468047004c17280050046011e070861c8047008c346837e80471aac01185cf22e60a7c859868f003a00144b380b10bba49241d684c70166023c143872b0fc201f40d840238d1e1aac00982e50c3a027c95283510b92109a00ec01305ca0074009829f05ca008c0239275263240bc722840c808f078445c808d0dde35d40ff840c8047004c157800500260b3435582e5053e007493a80230c3a17f4109833b0cde303401080571036019c62440238d564a942e490d9226e0cd4187881b0f15007637788b880270a7c158804d003a07d40028209002602c4011861d0402312434e87eb0e4a08a40368ab08047001400e81e11122470403b8023053e1a342fe866f12ba11cc853868d053e00748e08077000a078444885fd0cde11cc023860b00e9011e0fa802300260014323833b188230c462489590cf642a46234023800a224400e829f00460ac40f08263020e043400988eb1e9617f430e40238d1e007400980230c8e00543eb861d03fe47042fe80772051008e00e8005053e008c02d87d7009a07848868079008d016e0028023003a0a7c68e8121106e01dc158804d1e9601d2011c0b101160234192887110f22104148805a803b0074058829f00461a3c16c83250afa004c41b80770e4645ac2fb8111111e187200ec0b1053e008c34782d9064a0b742be801d00260ac408682631e96187439688a5098e3ba2011c07b053e004c03980191ea21a3416c81a1003a02c41c0872b1a2201f403b886301f6351445c8453004501ce039807b80260a7c1e292f480e7001461880130162259c61c8525039a1ac47c8401d80260a7c05886470fae013430e81f90d1a3d4416c80f7064a01e40d0802f115642cc00e4013800a0a7c05886890026191c3eb804d188207e403d82dd05b203dc1928079005e22843978089012600544758073022616ec8f68d8109b63c5460c4089853e1a242d3807b8fae01ec06686111ae101ee344829f016201ec8fd82da80f71a2435080130fae470403b829f009a0b4c07b92ef012600540c284b7022617f4953908507a9004e00280b100f6004c036c2911799004e0028617188201ec0fb8689053e3ed40c38617000a310403d81f71f6a3b948fa80b100da1cac03e80770702004c344829f05a606840048d111ff2076404b808907de4afa044d015056640347e8809111420d1c805407b800a2ac2036c6170d120a7c71482d880b73d747fc82f32011004e058808b004a02340098089064a21c442082070139013e002803181622f32015c005189100a600b8c408047001462086730dfa02c441f81f52032008c2658658804700143a4881f25ce1a3430e401780022ac2002c023000a35ac00b402783ee340a00bc8370052005c1728023000a009c01580311d5e0abc7348de9001634d40338f271366046413681f701bd00c601580050046)))) (q (q (ReplayFast.packedGroup 6 0x552024c025001e11440338ee523ea101c067814e808300940078001151100de012800f00022a24000803700822b7400083788083003c0008c98806f00dc012c00f0002297c0208ca3004a058c661867b0d2a1f943c48257135100960078041001a009402480130fca1e240008ca31dba35fc022850f257a0a7c3fd404980020104651800f004a02445ac867d1dba1a543f287891afe0114871809c8083003c012800111b6003406a845100f100960008cef14be26a40d685010d361fb43cc800119de0034228810918f500763f68799042d003e05e800d003a003c012803d921e0112012c0130fca1e240008025021e35fc65140258002043c64a400f801e243c022803900022d646808bb319460a742338e850c2633f200ec00d003a00940008add021e14e447f800108ca2eca012c10f006e004c3f2869300022b743388539192a1c6c5a0921309120b8c84a820723c600942c58521014500de006801d88a22aea000c001019201640248669007a019c00e81f9008218c200ec037016e004c3f287bd019200f403381f51a4e1f9c02c804908de011400e867116e6083201bc037016d012602c816d003a18f402c80c90bb6004c3f287bd053e043c03381f50bc234fc2dd807d0092017a03ec059021e032403cc2af00cd012634682630cdd010604691ee807b043c02c4039813e1fc200ec059021e01fc0648001003a01ec5ed401d803a03245c6401d85f61aa419580c900b2176c3498001007a007401c8c8318ba18dc516810f019900e606480590bb61a4c000832b007a058c00685151a6a0104310401d80b21a0419580c900b2176c3498001007a00e400987ed0f3201242bc8c5d18e6139c8ea801c809301e40fc804880f3004c3f6879906563174639811109ce25dc0d98859008a032c7c981c280b302dc00987e70ce200dc02c81f5030601e403e80830c7a02f429c8d410e0d020e03e80c918ad01f603c805900261f943de81f5006e0324057800d00262f6c517807d08b231ca03ec7ed0f3213cc17a407980b2004c3f287bd03ea349c01b87ed0f32032403c80af17b6320c4bb86ab09f637a429c91e918e501e601b8be500f2004c3f287bd00b207d469381830192315c65585f50d5637a464e4059801a0004064806724ea00dc00987e50f121f9c338829f021a041c22c85390aee01f409988310612121c24684630bb6317402c8b8d0d1e0bec063924d0e0d01f6064803708b214e42bb80130fca2f9464e8b9505f617d462b407985f62e52039c17904d900de03d8001806e000403e8af9029a176c90984890c6500de000814d00261f943de8d2703ea484a00bcdf50089000601b80170b3a00044e78037002e16742ed8069001a01fc00987ef0eba0004552859d08a2029a01bc07d021e01e47fe8073038a19c401b853914ee1c6a01bc07d021e02cc0e280371c56011405d8ace80fb02f40004079a2a200042e680c900e6071408780010bb619c448180a90e3501ce3f28013016500de31b863f0ade3b8457c4017802e01fc0e2800d006e114428a806703ea01cc94880130fca1ef433885e706ca34ac029804480e7003422885db00e618f403c40738ce2071403f80130fce1f943de8037001a114403381f50bce02fc5174037801a01fc04180371372036c2278f2e806f020c2ed8073038a273c03f80130fde1d743f587250fca1ccc3de863f03ee20340558e19224e0a4403e881103061784130825d045200dc06e80990b8609ec3908210810701fc00987ef0eba1f9406f808300fe03842ae8ace81c3173400680130fca07142ed86710e36113c48140df97ca157455280db80261f946198b76819b00e400987e50f7a019c40c87a08193114400640bf86ca0dac43980071c36011205ec459001902ee294854f004502be31e80ae816f01fc059c0390ade3b8426140a99586156c56740a586d2001a04fc09f04da2b7c04f826724220bba04fd1850d7a1ab43bc834115be120a04ec21f0b120a0c2c28926812f302404b806d013a33e204bc097013b0064028409799f20cd468186731812043c29e853903b641446858637177e0bec6a9406d836626ca032d0e316de29a40228c0901ae2efc0a1875716c61144002400d800a003202bc5670089003601480f3040a01b40588693000e003437885ed021e182c005838922ca0bac0e68009118e232c0fd822500c9003602b80290c16002c349809f0019015e0588007012e2f9427b86950fca1e2402b802900da03cc00384f70d26027c305862913ca35fc02240578162025c00380290cbe2f9427b86950fca1df4349809f013900360038057016200a432f89b701e607d4052800d204e1a5c3f68799139e0bd457540a798e643b456140a5816200a432f89b701e607d40068ace813b2f6c5f28aa514220da40774029812200a401c409b856a001a04bc67d163102460588097021e024204bc07316b1024634980b1000e417c175800f0d562d644d48073106e01c42e58e9c811f0dac22c800681170014095408986da001a03ec1f7223901ee44d92b1063a0c7c718800480f3253c5134073856601fc60182b300fe01cc3698bb280e719f4159807f0d2e1f943a2800f19fa492411890691765017630c800480b7240c38d4051a2ee0c848444007800e184402d4031a1c60112003cc43016201ec0398005163e) (ReplayFast.packedGroup 6 0x2d60518041014f18f402380008147029c00880a3000218dc009809100c9029e05180010c7e0032051c00b066a1144058800501460204024801b010a003c0ad80368147004c31d8047001902060578d16805f04f405380b3014600ba00bc13d0af2005a03cc1cd010a3e42022c0b31d1e011201dc079000100ce009804d0101005601d8033002a02c4190805f011a0bac41b80ab80e23a52019c619015600ec01980010106043c05a86b300f102d601d8033018600ec064810f0072000404185bd08a200cc03085f90169032635386a3013a1afa05ac03b0a16043c01c8001010616f4228803300c211b424d809d0d4e22a2055c50b002a47ca03cc039001a036400d403b8a1a005434391b7079e14340bb80150c221a1c8db839708d211b437982ab0fd200ea00ac05d0d1e005423681110192032c9098001002a0014087846d0d1e0444064807b08a2018405680ab0b3a073403c800c815711b400a868f022203240618005021e11b400a868f0222032401c845100c2042c14f80d1010e02748b98e1d0b760d9405a82df009a009402580aa81a319cc002810f08da00543478111019200e422880610d4e1c1c3d280d122e616ec45440d18d561af40098fa91c39032e39682af04c50326215872d25b101b6012806d0475027e04f85730046119c2b785750082032435380cb019f18d400040cda1020232065c0230a7a248a064c037018f0bec02440aba2462382053c0a7015602ca061c027001903060a18072800f0ef400340bf877e001a05ec3c1000d01c60388006817713e400340b98776001a05bc4ed000d01162a180448167151c02240af88020112055c403008902a62c48044814f11ec02240a388fa011204fc569008902762b280448133158c022409788ea0112043c6ad008901d62ac83031cd901ce35492fa807f001402f4039807e114c01c403f8036157c0204039804a156400d40358162021200ec025009208cc00d4011816200fc00986ab0c26020c22e8097048202640678d751da201cc4588039006634d4022859100ea00d404f83410022027400e80871e45027e0ce8037013b01bc00d407380e612cc020407388b2103c01f80130c26025c6ba845d04820264039809d06820cf40cc819502fa36fc78884dd055e204a04ec03f0026117404b82410132033c44d866d0faa065c0be8dbf011a3c44185811e80e700fc00980970482026477081bd06860abc0394099913638c204bc451007e004c134845d1dc205e47ba403f88a2187c22c845d012e3dd401f88b1257a3be41a08853049500fe22e80971eea184c22c844d007e030c1f083e5079e187c0228f71013a384404c819d0f561afa04ecf750682428c847885309ae45141108028812f023422c87f3000216fc01c890f012e011204cc0830fe6000431b830701321eec69f81f523b10266041873d006e433c007403f913600fc958409780460094069804080c7136c40280628003000468140918002025a036c00100d90196000806480a3000402840278002009a035c00100d501be000806e811b00044d940878002021a042c00101ad020e0008d0880ff0004275407d80021f3203dc00111cd01e6000810480eb00041c340698002244a033c00126350186000931280bf00048bb405b80024b0202cc00122cd0136000905080970004476404980023022020c001190900de0008bbe805300046664025800233e2011c001195900760008b088037000453440138002342a007c00116c500360008afa800711bc02240018036197c006800f03b600040148013194613cc2ce8539004a33f47a087e50f12236c006801b001e1aac349810d020e1c0c24380611986118c8b980c301820abc00182ea8037008c000801b0c4a0034012800f0d5633f45d982fd1e8242143f287f10039008e00d800115e10076000867122a6016a009c10f001b0074006807b017a0324006801d0cbe000463580230002004c3f68799137e00dc00a8cb70922168c6774037800226fc64a92928047032403382af001a007414f800f00461f746d382be8047003400e829f004a008c35c83568047197c00e829f00021a4c4218cb7039a26fc3fa400d817a0324006801b006d0036011800f003a003435582e30d7e159430c82890039008e00780c900ce00740068023091218643194023817a0324186800f00ce007400689b7004601240208d6101a2101468b89028093186477240418c621724481401d80360094813800f0d56000452f89a9008233bc02585010039010600081ea806f00040348c7a8053000405e8cee804b184c006400f801e006e30c800c801f00040078a5f008200dc012800f00022b7400d808500520124207845100b20ea400340498d5a000446d806725ce013415782ad0bee1a3c03a80c119f900a6012800115e2340400780450052019c79f8c7b1dca02541f6840b095900a602f8041004a1144024802880bf00dc00d800f0002154c02280c90581016663d831119dd006e00d800c8093004c3f3800115ba19c404287068037058c0208037004a003c22880671dca0164024801a80b3000456e8451157623cc0338f3f008a102c6808af119de31ec28a88c48093000456e8163004a00dc228800f00ce19c4024819f02a64b9c33b86950fce2bc405c8c7a80930094007803708a2019c8fa804917e6)) (q (ReplayFast.packedGroup 6 0x5ea002c027106e002c00d8149210a0012003c023000e000c005801b005600bc0148031007a18f42c14007906e002c0018037000e007400a8071017600b60008eae800f000c01b8027106e002c01980891d46000400387df202e00b4112821b1fd100ce01388370013000400489a88047002c00f8027106e008c01a800300e200cc01b8e051d45008e005801f004e20dc001803700463a8c03889ac8047029401c4015802a008a01fc015013d00f600a809a8077005420e4039802a304a00dc015003500de00a838c8033005400c4025802a009201ac01512fd00ce00a8c9e8063005462b402f802a2ce2015c015194500a600a8b94800b001400ac0110029004e03880bb00023aa2004c071002500060008008804f002c35b4005800a28f2012c005146d008e00d80890041003e00792868043003c947401f801e2d7200ec00f247d006e007927a8033003c5f24017801e254a000c69f0001005600a808b0011004e05d8ea8800b003c0058b3917ca004c64e8005130a21445ca4013800a127400484590115002e0158000800b002c64e8c8d000200141728013001e00045f28b390c22329c45e8b948027000400785110d0e026404b80a922dd002e0078be5035e1674000800f00120b9430d81cd130a20dc35b807124f63962004c001005600040bb83210002002c00888370026002469886111c29004e41b800b01e9003e0bb8000801700040bb80010056000430b8001001e0004008883700ee4a3c00580151b0249ec91f808900e23a5c1c69085123d002e2f880112486002a008c61b0001003e3088b5c800b000430d8001001e1b2c00c8005012620dc93c8077247e02dc0388e9d0a2e49ec001928f01123a5c83b8710801f1b2c00740078022001c75280bd2091001e05c80071d5100468238ea3017e410a007c0190642006400280010c22385400480f50c36010a002c001000a146c96a400580021844002400d8c220002002c001000a02c419088370126490c698800b906e001405882c3247e01c474c40038c2e0006000800b004e008c30c805d0022005417584e5005d00060098025004e006c008807d0072000400780410c7a008c00a8029001a00c43398067006e1c543ce920d013a000c00e849b00c6005c277401d8022009c00d801300720004339807d001e010431e80670e3a1c3c04281650062003c02080010c7a009c00d8013004a00e4008807d0ce6019c01b8023002a00a438a879d241a02740018365001a0ddc1c280850476017c3848765009604f4022836100b1004e22c800d804600340088015000a004c190808d011640b46f280aa801f008c2288011002a0014046808b106e004c19080aa801b008c0878037001e010400d8033001a008c00e80211a6a007c037401d8022008c02480010ce6003403e803900ce029c38d87b10e2a1e74384876501421c0400a804b00520074012808500be0504906808d09d243dc04384ab006a04e404182271a7d00d60018dad1fae3032019c00f001a004403380010ce6029c0118013000a0c840628d35003900c60088048801b00ec0078061002201ec01c800100460124020801b001a030c04a803d006600c404185bd082e0b7c2f280e907d21a9c3e18331013a000c01a403d8036003402080950186004402480010ce6023c042864b002202b4027403b801e0184008807b0072000402480410036003404a80c30076023c01280851aba1d643858074807700440248001006600c40928082806b1c3c0b380b28063025418a924907d208c412f81168027004401f400f806e00c42288005001e006c008807d00ce000433980350c6e019400940358072004400e807302860082018c01108a200fa017c011004600542928078802300440588619095e009c033803b0105009e0878023804600bc01380b108b20092017c0270162184c0418027005e0234008801b001a00f46bc878d0eca3864067402f804e0044041808d0aaa02c402d81ad001a00dc7ea8031008202540b5870d0f4a386430c8000804f00dc01a800508b201340178027008e000403380490046024429e804105f61542026c035005e028c002845900d500d60178027008e2b14051805f006a00e403e800f0182006a01ac027008e2b1402880490a72028c02f806705f601b2017c027008e000401180350cea009c010853900ce028c0268053018e1c548da80491136010402b800f015e24d441581f903fe00ba029c03500a6001202cc8c30105013601a804d0112014e2288040809b004c0108539018e3d5201ac049004e011c000836f0ab619d4010806701460bec38e87850a7a1232013c04900fe01a401a856d00162b1400680270522008c03380a31dc2027c02c9078806b003401a804d009214e40518023004a19d406640358a72012403f8069014600340118675052200d418a9249015e08c435390790c16009a01ac00d0a72012403f8069010600d4000806702d100d60118675001a028c643803500361d640298080806b321c30c8035224d027e2a78539010e41da03fc09f00f6028c0208049001a008c00d8095015a01fc0058085224e1d64027923c80ff010404a80490522008c0518001004e01fc33380e90e6e1944075409f80d2010400680230ab618d4000802700fe028c04f8ee10065028e05a80a30c820032051c0a30081) (q (ReplayFast.packedGroup 2 0x1c40168037000200ea002c00d004e20dc0058007000a007c0a48009210a0092004c00b000e001400f801313590016002800300160024044800f004e20dc0058149210a004c4a0890b126236640a180570d7d004e013883700250026013883700160084004400f803a01c405d803f00aa003c000d0850002) (ReplayFast.packedGroup 0 0x88005002e00640098003106e002c00e80150176)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34681 : (runProg 6 (evenMask 217) (s34681,get4 s34681 0) p34681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h90 h93 h94 h104 h116 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s34681 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R Z7648 u28 28),(R u1 Z4 1)⟩,⟨(R u90 Z908 90),Z4981,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1905,Z5638,Z1905,Z1905⟩,⟨(R u116 Z2648 116),Z6576,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4478,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5225 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z5748,Z2136,Z2136⟩,⟨(R u57 Z3033 57),(R Z6818 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4744 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1515 62),(R Z5421 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2261,(R (R Z5859 u63 63) u127 127),Z2261,Z2261⟩,⟨Z3439,(R Z7178 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z710 7),(R Z4864 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1750,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1750,Z1750⟩,⟨Z2423,Z6260,Z2423,Z2423⟩,⟨Z3677,Z7419,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4064,(R Z7712 u88 88),(R u65 Z27 65)⟩,⟨(R u20 Z971 20),Z5003,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1957,Z5666,Z1957,Z1957⟩,⟨Z2722,(R Z6700 u119 119),Z2722,Z2722⟩⟩,⟨⟨Z288,Z4556,Z288,Z288⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5243,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2196,Z5777,Z2196,Z2196⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z6847 u28 28) u119 119),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z535,(R Z4779 u76 76),Z535,Z535⟩,⟨(R (R Z1601 u93 93) u127 127),Z5454,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2291 u76 76),Z5980,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3505,Z7223,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R Z4885 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,(R Z5560 u93 93),Z1788,Z1788⟩,⟨(R (R Z2475 u40 40) u64 64),Z6336,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3737,(R Z7491 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4208,(R Z7763 u28 28),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1053,Z5023,Z1053,Z1053⟩,⟨(R u71 Z2016 71),(R (R Z5697 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2792 62),Z6760,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4618 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),Z5266,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2225,Z5805,Z2225,Z2225⟩,⟨Z3318,Z6904,Z3318,Z3318⟩⟩,⟨⟨Z605,(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),Z605,Z605⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z5476,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2342,Z6052,Z2342,Z2342⟩,⟨Z3579,(R Z7297 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z794,Z4928,Z794,Z794⟩,⟨Z1833,Z5588,Z1833,Z1833⟩,⟨(R u57 Z2515 57),Z6420,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3780,Z7533,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4340,(R Z7839 u119 119),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1102,Z5047,Z1102,Z1102⟩,⟨(R u104 Z2078 104),Z5726,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2957 121),Z6793,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4706 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1393,Z5290,Z1393,Z1393⟩,⟨Z2245,Z5830,Z2245,Z2245⟩,⟨Z3373,Z6955,Z3373,Z3373⟩⟩,⟨⟨Z660,(R Z4844 u76 76),Z660,Z660⟩,⟨(R u65 Z1703 65),(R (R Z5505 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2370,Z6188,Z2370,Z2370⟩,⟨Z3632,(R Z7356 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z840 65),Z4961,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u104 Z1861 104) 116),Z5612,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R Z2582 u52 52),(R Z6492 u119 119),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3854,(R Z7591 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4002 u76 76),(R (R Z7688 u28 28) u88 88),(R u1 Z15 1)⟩,⟨Z917,Z4985,Z917,Z917⟩,⟨Z1921,(R (R Z5652 u63 63) u127 127),Z1921,Z1921⟩,⟨(R Z2665 u119 119),Z6592,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4500,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5229 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2160 u10 10),Z5756,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u121 Z3048 121),(R (R Z6829 u28 28) u88 88),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4749 u76 76),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1554,(R Z5429 u93 93),Z1554,Z1554⟩,⟨Z2269,(R (R Z5868 u63 63) u127 127),Z2269,Z2269⟩,⟨Z3447,Z7193,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),(R Z4869 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,(R Z5538 u93 93),Z1757,Z1757⟩,⟨Z2428,Z6284,Z2428,Z2428⟩,⟨Z3708,(R Z7440 u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4084,(R Z7720 u88 88),(R u65 Z31 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5007,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1968,Z5672,Z1968,Z1968⟩,⟨Z2735,Z6718,Z2735,Z2735⟩⟩,⟨⟨Z295,Z4576,Z295,Z295⟩,⟨(R u90 Z1316 90),Z5248,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2206,Z5784,Z2206,Z2206⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6852,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4803 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5462,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2295,Z5996,Z2295,Z2295⟩,⟨Z3519,Z7235,Z3519,Z3519⟩⟩,⟨⟨Z758,(R (R (R Z4893 u63 63) u76 76) u127 127),Z758,Z758⟩,⟨Z1799,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1799,Z1799⟩,⟨(R u104 Z2482 104),Z6356,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3750,(R Z7501 u88 88),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4224,Z7778,(R u65 Z67 65)⟩,⟨(R Z1074 u93 93),Z5030,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R (R Z5707 u63 63) u127 127),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6767,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4636,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1374,Z5270,Z1374,Z1374⟩,⟨Z2232,Z5812,Z2232,Z2232⟩,⟨Z3322,Z6913,Z3322,Z3322⟩⟩,⟨⟨Z623,(R Z4829 u76 76),Z623,Z623⟩,⟨(R u1 Z1666 1),Z5486,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2347,(R Z6060 u88 88),Z2347,Z2347⟩,⟨Z3595,(R Z7309 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R Z805 u76 76),Z4932,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1846,Z5594,Z1846,Z1846⟩,⟨(R u121 Z2538 121),Z6428,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3789,Z7561,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z156,Z4362,Z156,Z156⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R Z5056 u63 63) u127 127),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R (R Z5731 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),Z6798,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4729 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1433 90),Z5296,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2249,(R (R Z5837 u63 63) u127 127),Z2249,Z2249⟩,⟨Z3382,Z6974,Z3382,Z3382⟩⟩,⟨⟨(R Z677 u10 10),(R Z4849 u76 76),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1723,(R Z5511 u93 93),Z1723,Z1723⟩,⟨(R u126 Z2384 126),Z6204,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3644,Z7379,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z849 65),(R Z4968 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z5618,Z1871,Z1871⟩,⟨(R u116 Z2589 116),(R Z6508 u88 88),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3861,Z7597,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4016 u76 76),(R (R Z7693 u28 28) u88 88),(R u65 Z19 65)⟩,⟨Z943,(R (R Z4990 u63 63) u127 127),Z943,Z943⟩,⟨Z1931,Z5657,Z1931,Z1931⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6628 u119 119),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨Z247,(R (R Z4512 u63 63) u127 127),Z247,Z247⟩,⟨(R u20 Z1193 20),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u74 Z2169 74),Z5766,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3069 u127 127),(R Z6835 u88 88),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4771 u76 76),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1564,Z5433,Z1564,Z1564⟩,⟨Z2274,(R Z5910 u88 88),Z2274,Z2274⟩,⟨Z3458,Z7203,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z725 7),(R Z4874 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,(R Z5544 u93 93),Z1761,Z1761⟩,⟨(R Z2448 u127 127),Z6304,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3715,(R Z7449 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z35,Z4092,(R Z7737 u28 28),Z35⟩,⟨Z1023,Z5013,Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R (R Z5679 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2767 u118 118) u119 119),Z6725,(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩⟩,⟨⟨(R u7 Z306 7),Z4592,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5257 u63 63) u127 127),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2213,Z5792,Z2213,Z2213⟩,⟨(R u62 Z3182 62),Z6860,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z555,(R (R (R Z4812 u63 63) u76 76) u127 127),Z555,Z555⟩,⟨Z1614,Z5466,Z1614,Z1614⟩,⟨Z2304,Z6016,Z2304,Z2304⟩,⟨Z3525,(R Z7250 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z775,(R (R (R Z4900 u63 63) u76 76) u127 127),Z775,Z775⟩,⟨Z1814,(R Z5575 u93 93),Z1814,Z1814⟩,⟨(R u104 Z2491 104),Z6380,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3759,Z7508,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4252 u63 63) u127 127),Z7800,(R u65 Z71 65)⟩,⟨Z1079,Z5036,Z1079,Z1079⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5712,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u57 Z2942 57),Z6779,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4648 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1379,Z5277,Z1379,Z1379⟩,⟨Z2237,Z5818,Z2237,Z2237⟩,⟨Z3337,Z6926,Z3337,Z3337⟩⟩,⟨⟨Z647,(R Z4833 u76 76),Z647,Z647⟩,⟨(R u1 Z1675 1),Z5492,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2356 62),Z6076,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3610,Z7320,Z3610,Z3610⟩⟩,⟨⟨(R Z810 u76 76),(R Z4952 u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 Z1851 104),Z5599,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2547 121),(R Z6452 u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3818,Z7572,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4376 u93 93),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1132 7),Z5212,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z5736,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6803,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4736 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1459,(R (R Z5302 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2253,Z5843,Z2253,Z2253⟩,⟨Z3388,(R Z6988 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u74 Z683 74),(R Z4853 u76 76),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1734,(R Z5515 u93 93),Z1734,Z1734⟩,⟨(R u126 Z2391 126),Z6224,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3651,Z7399,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z856 65),(R Z4972 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,Z5626,Z1888,Z1888⟩,⟨Z2613,(R (R Z6532 u88 88) u119 119),Z2613,Z2613⟩,⟨Z3866,Z7615,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4046 u63 63) u76 76) u127 127),(R Z7699 u88 88),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),Z4995,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1950 u40 40),(R (R Z5662 u63 63) u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6652 u119 119),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z269,Z4532,Z269,Z269⟩,⟨(R Z1206 u56 56),Z5238,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u74 Z2180 74),Z5770,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6841 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z514,(R Z4775 u76 76),Z514,Z514⟩,⟨(R Z1578 u63 63),(R (R Z5442 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2282,Z5968,Z2282,Z2282⟩,⟨Z3472,Z7215,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z740 71),(R Z4881 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,(R Z5553 u93 93),Z1765,Z1765⟩,⟨(R Z2452 u127 127),Z6320,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3729,Z7468,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4118 u63 63) u127 127),(R Z7744 u28 28),(R u1 Z41 1)⟩,⟨Z1046,Z5017,Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z5691,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2780 62),(R Z6753 u88 88),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4602,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,Z5261,Z1358,Z1358⟩,⟨Z2220,Z5798,Z2220,Z2220⟩,⟨(R u62 Z3193 62),Z6870,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4818 u76 76) u93 93),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5472 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2316,Z6041,Z2316,Z2316⟩,⟨Z3545,Z7266,Z3545,Z3545⟩⟩,⟨⟨Z782,Z4924,Z782,Z782⟩,⟨Z1818,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1818,Z1818⟩,⟨(R Z2503 u128 128),(R Z6408 u88 88),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3764,(R Z7515 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4330,(R Z7822 u119 119),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1087,(R (R Z5041 u63 63) u127 127),Z1087,Z1087⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5718,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z2948 57),Z6784,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4672 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1389,(R (R Z5284 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2241,Z5823,Z2241,Z2241⟩,⟨Z3353,Z6942,Z3353,Z3353⟩⟩,⟨⟨Z652,(R Z4840 u76 76),Z652,Z652⟩,⟨(R u65 Z1695 65),(R (R Z5498 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2364 62),Z6172,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3615,(R Z7333 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z823 1),Z4957,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5606,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨Z2556,Z6468,Z2556,Z2556⟩,⟨Z3830,(R Z7584 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4424,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),Z5220,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z5741,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),Z6811,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4740 u76 76),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1472,(R (R Z5309 u63 63) u127 127),Z1472,Z1472⟩,⟨Z2257,(R (R Z5852 u63 63) u127 127),Z2257,Z2257⟩,⟨Z3427,Z7003,Z3427,Z3427⟩⟩,⟨⟨(R u74 Z696 74),(R Z4859 u76 76),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1743,(R Z5522 u93 93),Z1743,Z1743⟩,⟨Z2401,Z6244,Z2401,Z2401⟩,⟨Z3663,Z7407,Z3663,Z3663⟩⟩,⟨⟨(R u90 Z895 90),(R Z4977 u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1897,Z5632,Z1897,Z1897⟩,⟨(R Z2637 u52 52),(R Z6556 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3875,(R (R Z7633 u28 28) u88 88),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R Z7649 u28 28),(R u1 Z5 1)⟩,⟨Z909,Z4982,Z909,Z909⟩,⟨Z1914,(R (R Z5642 u63 63) u127 127),Z1914,Z1914⟩,⟨(R u116 Z2649 116),Z6580,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4486,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5226 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2141,(R (R Z5749 u63 63) u127 127),Z2141,Z2141⟩,⟨(R u57 Z3034 57),(R Z6819 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4745 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1516 62),(R Z5422 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2262,(R (R Z5862 u63 63) u127 127),Z2262,Z2262⟩,⟨Z3443,Z7182,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z713 7),(R Z4866 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1752,(R Z5532 u93 93),Z1752,Z1752⟩,⟨(R Z2425 u63 63),Z6264,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3679,Z7428,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4069,(R Z7714 u88 88),(R u65 Z28 65)⟩,⟨(R u20 Z973 20),Z5004,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 Z1961 104),Z5668,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2723,(R Z6708 u119 119),Z2723,Z2723⟩⟩,⟨⟨Z290,Z4560,Z290,Z290⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5245,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2198,(R (R Z5778 u63 63) u127 127),Z2198,Z2198⟩,⟨Z3124,Z6848,Z3124,Z3124⟩⟩,⟨⟨Z538,(R Z4780 u76 76),Z538,Z538⟩,⟨(R (R Z1602 u93 93) u127 127),Z5455,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2292 u76 76),Z5984,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3509,Z7224,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z749 71),(R Z4887 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1790,(R Z5561 u93 93),Z1790,Z1790⟩,⟨(R Z2477 u64 64),Z6340,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3738,Z7494,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4212,Z7769,(R u65 Z64 65)⟩,⟨Z1056,Z5027,Z1056,Z1056⟩,⟨(R u71 Z2018 71),(R (R Z5701 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2837,Z6761,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4620 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1365 u28 28),(R (R Z5267 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2226,(R (R Z5806 u63 63) u127 127),Z2226,Z2226⟩,⟨Z3319,Z6905,Z3319,Z3319⟩⟩,⟨⟨Z609,(R Z4826 u76 76),Z609,Z609⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),Z5479,(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨Z2344,Z6053,Z2344,Z2344⟩,⟨Z3589,Z7301,Z3589,Z3589⟩⟩,⟨⟨Z798,Z4929,Z798,Z798⟩,⟨(R (R Z1839 u40 40) u52 52),Z5589,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u57 Z2516 57),Z6424,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3782,Z7535,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4344,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R (R Z5050 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2083,Z5727,Z2083,Z2083⟩,⟨(R u121 Z2958 121),Z6794,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4707 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1421 90),(R (R Z5291 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2246,(R (R Z5831 u63 63) u127 127),Z2246,Z2246⟩,⟨Z3375,(R Z6961 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z667,(R Z4845 u76 76),Z667,Z667⟩,⟨(R u65 Z1704 65),(R (R Z5508 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2377 126),(R Z6192 u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3635,(R Z7359 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4965 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1862 104),Z5615,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2584 u52 52),(R (R Z6496 u28 28) u88 88),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3858,(R Z7593 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4008 u76 76),(R (R Z7689 u28 28) u88 88),(R u1 Z16 1)⟩,⟨(R u20 Z919 20),Z4986,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1922,Z5653,Z1922,Z1922⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6600 u119 119),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4506,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z5230 u93 93),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R Z2161 u10 10),Z5759,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u121 Z3058 121),(R Z6830 u88 88),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1556,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1556,Z1556⟩,⟨Z2270,(R (R Z5871 u63 63) u127 127),Z2270,Z2270⟩,⟨Z3452,Z7196,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z720 7),(R Z4870 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R Z5540 u93 93),Z1758,Z1758⟩,⟨Z2429,(R Z6292 u119 119),Z2429,Z2429⟩,⟨Z3710,(R Z7445 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4086,(R Z7727 u88 88),(R u65 Z32 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5008,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R Z1975 u118 118),Z5673,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2741,Z6719,Z2741,Z2741⟩⟩,⟨⟨Z296,(R (R Z4586 u63 63) u127 127),Z296,Z296⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5252,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2207,(R (R Z5785 u63 63) u127 127),Z2207,Z2207⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6853,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4804 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1606,(R (R Z5463 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2296,Z6000,Z2296,Z2296⟩,⟨Z3521,(R Z7242 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z770,(R Z4896 u76 76),Z770,Z770⟩,⟨Z1805,(R Z5566 u93 93),Z1805,Z1805⟩,⟨(R u104 Z2485 104),(R Z6360 u88 88),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3754,(R Z7502 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4228,Z7791,(R u65 Z68 65)⟩,⟨(R Z1075 u93 93),Z5032,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u104 Z2061 104),Z5709,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2938 57),(R Z6768 u88 88),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4642,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,Z5271,Z1375,Z1375⟩,⟨Z2233,(R (R Z5813 u63 63) u127 127),Z2233,Z2233⟩,⟨Z3324,Z6918,Z3324,Z3324⟩⟩,⟨⟨Z625,(R Z4830 u76 76),Z625,Z625⟩,⟨(R u1 Z1668 1),(R (R Z5487 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2348,(R Z6064 u28 28),Z2348,Z2348⟩,⟨Z3596,(R Z7310 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R Z806 u76 76),Z4933,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u116 Z1847 116),Z5596,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2541 121),Z6436,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3801,(R Z7563 u119 119),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4365 u63 63) u127 127),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5208 u93 93),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2105,Z5732,Z2105,Z2105⟩,⟨(R u121 Z2962 121),Z6799,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4730 u63 63) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5297 u63 63) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2250,Z5838,Z2250,Z2250⟩,⟨Z3384,Z6978,Z3384,Z3384⟩⟩,⟨⟨(R Z678 u10 10),(R Z4850 u76 76),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1724,(R Z5512 u93 93),Z1724,Z1724⟩,⟨(R u126 Z2386 126),Z6208,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3645,Z7384,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z851 65),(R Z4969 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1873,Z5619,Z1873,Z1873⟩,⟨(R u116 Z2590 116),(R Z6512 u88 88),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3862,Z7599,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4018 u76 76),(R (R Z7694 u28 28) u88 88),(R u65 Z20 65)⟩,⟨Z958,Z4991,Z958,Z958⟩,⟨Z1942,Z5658,Z1942,Z1942⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6632,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨Z261,Z4516,Z261,Z261⟩,⟨(R u20 Z1194 20),Z5235,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u74 Z2171 74),(R (R Z5767 u63 63) u127 127),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3071,(R (R Z6838 u88 88) u119 119),Z3071,Z3071⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4772 u76 76),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1565,Z5434,Z1565,Z1565⟩,⟨Z2276,Z5930,Z2276,Z2276⟩,⟨Z3469,(R Z7204 u88 88),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1762,(R Z5549 u93 93),Z1762,Z1762⟩,⟨Z2449,(R Z6308 u88 88),Z2449,Z2449⟩,⟨Z3716,(R Z7450 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4096,(R Z7738 u28 28),(R u1 Z36 1)⟩,⟨Z1032,Z5014,Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z5683,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2769 u118 118) u119 119),Z6727,(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩⟩,⟨⟨(R u7 Z310 7),Z4594,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1341,Z5258,Z1341,Z1341⟩,⟨Z2214,Z5794,Z2214,Z2214⟩,⟨(R u62 Z3183 62),Z6863,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z564,(R (R Z4813 u76 76) u93 93),Z564,Z564⟩,⟨Z1620,Z5467,Z1620,Z1620⟩,⟨Z2308,Z6020,Z2308,Z2308⟩,⟨Z3528,(R Z7251 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z777,(R (R (R Z4903 u63 63) u76 76) u127 127),Z777,Z777⟩,⟨Z1815,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1815,Z1815⟩,⟨Z2493,Z6392,Z2493,Z2493⟩,⟨Z3760,(R Z7511 u119 119),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z88,Z4320,Z7812,Z88⟩,⟨Z1080,Z5037,Z1080,Z1080⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5713,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u57 Z2943 57),Z6780,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4652,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1384,Z5278,Z1384,Z1384⟩,⟨Z2238,Z5819,Z2238,Z2238⟩,⟨Z3339,(R Z6936 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z4837 u63 63) u76 76) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1689 65),(R (R Z5493 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2358 62),Z6080,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3611,(R Z7322 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z811,Z4953,Z811,Z811⟩,⟨(R u116 Z1852 116),Z5601,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z2548 121),(R Z6456 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3823,(R (R Z7578 u28 28) u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4418 u63 63) u93 93) u127 127),Z163,Z163⟩,⟨(R u7 Z1135 7),Z5214,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R (R Z5737 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6806,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4737 u76 76) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1461,Z5305,Z1461,Z1461⟩,⟨Z2254,(R (R Z5846 u63 63) u127 127),Z2254,Z2254⟩,⟨Z3422,(R Z6992 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u74 Z689 74),(R Z4855 u76 76),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1735,(R Z5517 u93 93),Z1735,Z1735⟩,⟨(R u126 Z2393 126),(R Z6232 u119 119),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3656,(R Z7400 u88 88),Z3656,Z3656⟩⟩,⟨⟨Z859,(R Z4973 u93 93),Z859,Z859⟩,⟨Z1893,Z5628,Z1893,Z1893⟩,⟨Z2632,(R Z6536 u28 28),Z2632,Z2632⟩,⟨Z3868,Z7619,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4048 u63 63) u76 76) u127 127),(R Z7701 u88 88),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),Z5000,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1951 104),Z5663,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6660,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z270,Z4540,Z270,Z270⟩,⟨Z1235,Z5240,Z1235,Z1235⟩,⟨(R Z2183 u122 122),Z5772,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6842 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z515,(R Z4776 u76 76),Z515,Z515⟩,⟨(R Z1579 u63 63),Z5445,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2285,Z5971,Z2285,Z2285⟩,⟨Z3477,(R Z7216 u88 88),Z3477,Z3477⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,(R Z5557 u93 93),Z1773,Z1773⟩,⟨(R Z2453 u127 127),Z6324,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3732,Z7470,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4120 u63 63) u127 127),(R (R Z7747 u28 28) u119 119),(R u1 Z42 1)⟩,⟨Z1047,Z5019,Z1047,Z1047⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5692 u63 63) u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u62 Z2781 62),(R Z6754 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4608,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1359,Z5262,Z1359,Z1359⟩,⟨Z2222,Z5800,Z2222,Z2222⟩,⟨(R (R u62 Z3194 62) u64 64),Z6878,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R (R Z4819 u76 76) u93 93),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1638,Z5473,Z1638,Z1638⟩,⟨Z2318,Z6043,Z2318,Z2318⟩,⟨Z3550,Z7274,Z3550,Z3550⟩⟩,⟨⟨Z783,Z4925,Z783,Z783⟩,⟨Z1820,(R Z5582 u93 93),Z1820,Z1820⟩,⟨Z2507,(R Z6411 u28 28),Z2507,Z2507⟩,⟨Z3775,(R Z7516 u88 88),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4332,Z7827,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,Z5042,Z1088,Z1088⟩,⟨(R u104 Z2074 104),Z5723,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2954 121),Z6787,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4692 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1390,Z5285,Z1390,Z1390⟩,⟨Z2242,Z5826,Z2242,Z2242⟩,⟨Z3355,Z6947,Z3355,Z3355⟩⟩,⟨⟨Z654,(R Z4841 u76 76),Z654,Z654⟩,⟨(R u65 Z1698 65),Z5501,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2365 62),Z6176,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3616,Z7337,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z827 1),Z4958,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1857 104),(R (R Z5607 u63 63) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2560,Z6472,Z2560,Z2560⟩,⟨Z3833,(R Z7588 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4434,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z5221 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R (R Z5742 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),Z6812,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4741 u76 76),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u62 Z1504 62),(R (R Z5312 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2258,Z5855,Z2258,Z2258⟩,⟨Z3428,Z7016,Z3428,Z3428⟩⟩,⟨⟨(R Z702 u94 94),(R Z4861 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1744,(R Z5523 u93 93),Z1744,Z1744⟩,⟨Z2402,Z6248,Z2402,Z2402⟩,⟨Z3666,(R Z7412 u88 88),Z3666,Z3666⟩⟩,⟨⟨Z897,(R (R (R Z4978 u63 63) u93 93) u127 127),Z897,Z897⟩,⟨Z1900,Z5633,Z1900,Z1900⟩,⟨(R u116 Z2642 116),(R Z6560 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3876,(R Z7637 u88 88),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3976 u76 76),Z7654,(R u1 Z7 1)⟩,⟨(R u90 Z910 90),Z4983,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1919,(R (R Z5646 u63 63) u127 127),Z1919,Z1919⟩,⟨Z2655,Z6588,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4488,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5227 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2157,(R (R Z5752 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u121 Z3046 121),Z6823,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4746 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1520 62),(R Z5425 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2264,Z5864,Z2264,Z2264⟩,⟨Z3445,Z7185,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1753,(R Z5534 u93 93),Z1753,Z1753⟩,⟨(R Z2426 u63 63),Z6268,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3706,Z7430,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4074,(R Z7715 u88 88),(R u65 Z29 65)⟩,⟨(R u20 Z976 20),Z5005,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 Z1963 104),Z5670,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2731,Z6714,Z2731,Z2731⟩⟩,⟨⟨Z293,Z4564,Z293,Z293⟩,⟨(R u121 Z1276 121),(R (R Z5246 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2200,Z5781,Z2200,Z2200⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6849,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4782 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5457,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2293 u76 76),(R Z5988 u88 88),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3512,(R Z7227 u88 88),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1791,(R Z5562 u93 93),Z1791,Z1791⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6348 u119 119),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3739,Z7495,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4216,Z7770,(R u65 Z65 65)⟩,⟨(R Z1070 u93 93),(R (R Z5028 u63 63) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2021 71),Z5703,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2848 u56 56),Z6765,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),Z4624,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1372,Z5268,Z1372,Z1372⟩,⟨Z2228,Z5809,Z2228,Z2228⟩,⟨Z3320,(R Z6906 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z620,(R Z4827 u76 76),Z620,Z620⟩,⟨Z1659,(R (R Z5480 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2345,Z6056,Z2345,Z2345⟩,⟨Z3591,Z7304,Z3591,Z3591⟩⟩,⟨⟨Z800,Z4930,Z800,Z800⟩,⟨(R Z1842 u52 52),Z5591,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2518 57),Z6425,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3783,Z7546,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z141,Z4348,Z141,Z141⟩,⟨(R (R Z1123 u88 88) u94 94),Z5052,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u57 Z2086 57),Z5728,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2959 121),(R Z6795 u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4718 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1424 90),Z5293,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2247,Z5833,Z2247,Z2247⟩,⟨Z3376,Z6965,Z3376,Z3376⟩⟩,⟨⟨(R Z675 u10 10),(R Z4847 u76 76),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1712,(R Z5509 u93 93),Z1712,Z1712⟩,⟨(R u126 Z2380 126),(R Z6196 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3641,Z7364,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z845 65),(R Z4966 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R (R Z5616 u63 63) u127 127),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨Z2585,(R Z6500 u88 88),Z2585,Z2585⟩,⟨Z3859,(R Z7594 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4012 u76 76),(R (R Z7690 u28 28) u88 88),(R u1 Z17 1)⟩,⟨(R u20 Z922 20),Z4987,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1923,Z5655,Z1923,Z1923⟩,⟨(R u116 Z2694 116),Z6604,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4508,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1183 20),(R Z5231 u93 93),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2162 u10 10),(R (R Z5760 u63 63) u127 127),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u121 Z3059 121),(R Z6832 u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4769 u76 76),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1558,Z5431,Z1558,Z1558⟩,⟨Z2271,Z5902,Z2271,Z2271⟩,⟨Z3454,Z7199,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z722 7),(R Z4871 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1759,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1759,Z1759⟩,⟨Z2432,Z6296,Z2432,Z2432⟩,⟨Z3712,(R Z7446 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4088,(R Z7734 u28 28),(R u65 Z33 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5010,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1977,Z5674,Z1977,Z1977⟩,⟨Z2744,(R Z6720 u88 88),Z2744,Z2744⟩⟩,⟨⟨Z297,(R (R Z4588 u63 63) u127 127),Z297,Z297⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5254,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2208,(R (R Z5788 u63 63) u127 127),Z2208,Z2208⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6856,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z551,(R Z4807 u76 76),Z551,Z551⟩,⟨Z1608,Z5464,Z1608,Z1608⟩,⟨Z2299,Z6004,Z2299,Z2299⟩,⟨Z3522,(R Z7244 u88 88),Z3522,Z3522⟩⟩,⟨⟨Z771,(R (R (R Z4897 u63 63) u76 76) u127 127),Z771,Z771⟩,⟨Z1808,(R Z5570 u93 93),Z1808,Z1808⟩,⟨Z2487,(R Z6364 u28 28),Z2487,Z2487⟩,⟨Z3756,Z7503,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4232,Z7797,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1076,Z5034,Z1076,Z1076⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5710,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z2939 57),Z6771,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4645 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,Z5275,Z1376,Z1376⟩,⟨Z2234,(R (R Z5816 u63 63) u127 127),Z2234,Z2234⟩,⟨Z3326,(R Z6921 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z632,(R Z4831 u76 76),Z632,Z632⟩,⟨(R u1 Z1672 1),Z5488,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2351 62),Z6068,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3608,Z7312,Z3608,Z3608⟩⟩,⟨⟨(R Z807 u76 76),Z4935,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u104 Z1849 104),(R (R Z5597 u63 63) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z2542 121),Z6440,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3803,(R Z7567 u88 88),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4366 u63 63) u127 127),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z5209,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u121 Z2112 121),Z5733,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),Z6800,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4732 u63 63) u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1450,Z5299,Z1450,Z1450⟩,⟨Z2251,Z5841,Z2251,Z2251⟩,⟨Z3385,(R Z6983 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u74 Z679 74),(R Z4851 u76 76),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1726,(R Z5513 u93 93),Z1726,Z1726⟩,⟨(R u126 Z2388 126),Z6212,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3647,Z7385,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z853 65),(R Z4970 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,(R (R Z5624 u63 63) u127 127),Z1879,Z1879⟩,⟨(R u116 Z2602 116),(R Z6520 u88 88),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3863,Z7608,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4024 u76 76),(R (R (R Z7696 u28 28) u88 88) u119 119),(R u65 Z21 65)⟩,⟨Z961,Z4992,Z961,Z961⟩,⟨(R Z1945 u40 40),Z5659,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u116 Z2700 116),Z6640,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z267,Z4524,Z267,Z267⟩,⟨Z1196,Z5236,Z1196,Z1196⟩,⟨(R u74 Z2175 74),Z5768,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6839 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z493,(R Z4773 u76 76),Z493,Z493⟩,⟨Z1574,Z5436,Z1574,Z1574⟩,⟨Z2279,Z5956,Z2279,Z2279⟩,⟨Z3470,Z7209,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z736 71),(R Z4876 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1763,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1763,Z1763⟩,⟨(R Z2450 u127 127),(R Z6312 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3719,Z7455,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4100,(R Z7741 u28 28),(R u1 Z38 1)⟩,⟨Z1041,Z5015,Z1041,Z1041⟩,⟨(R u7 Z1995 7),Z5685,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2770 u118 118),Z6750,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u7 Z317 7),Z4596,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1352,Z5259,Z1352,Z1352⟩,⟨Z2217,(R (R Z5795 u63 63) u127 127),Z2217,Z2217⟩,⟨(R u62 Z3191 62),Z6865,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R Z4815 u76 76) u93 93),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5468,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2310,(R Z6028 u119 119),Z2310,Z2310⟩,⟨Z3531,(R Z7253 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z779,Z4922,Z779,Z779⟩,⟨Z1816,(R Z5577 u93 93),Z1816,Z1816⟩,⟨(R u104 Z2495 104),(R Z6400 u119 119),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3762,(R (R Z7512 u28 28) u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4326,Z7819,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,Z5038,Z1082,Z1082⟩,⟨(R u104 Z2071 104),Z5715,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2945 57),(R Z6782 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,Z4660,Z334,Z334⟩,⟨Z1386,Z5279,Z1386,Z1386⟩,⟨Z2239,Z5821,Z2239,Z2239⟩,⟨Z3351,Z6939,Z3351,Z3351⟩⟩,⟨⟨(R Z650 u93 93),(R Z4838 u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1692 65),Z5495,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2360 62),Z6092,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3613,Z7324,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z814 1),Z4955,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1853,Z5602,Z1853,Z1853⟩,⟨(R u121 Z2550 121),Z6460,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3824,(R Z7581 u88 88),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4420 u63 63) u93 93) u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z5216,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),Z5738,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6807 u88 88),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4738 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1469,(R (R Z5306 u63 63) u127 127),Z1469,Z1469⟩,⟨Z2255,Z5848,Z2255,Z2255⟩,⟨Z3424,(R Z6995 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u74 Z691 74),(R Z4857 u76 76),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1736,(R Z5519 u93 93),Z1736,Z1736⟩,⟨(R u126 Z2394 126),Z6236,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3658,(R Z7401 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z864,(R Z4974 u93 93),Z864,Z864⟩,⟨Z1894,Z5630,Z1894,Z1894⟩,⟨(R Z2634 u52 52),(R Z6544 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3873,Z7620,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R Z7705 u88 88),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R (R Z5001 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1952 104),Z5664,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6664,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z271,(R (R Z4552 u63 63) u127 127),Z271,Z271⟩,⟨(R u57 Z1248 57),Z5241,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,(R (R Z5773 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u116 Z3106 116),(R Z6844 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z518,(R Z4777 u76 76),Z518,Z518⟩,⟨Z1584,Z5447,Z1584,Z1584⟩,⟨Z2289,Z5972,Z2289,Z2289⟩,⟨Z3501,(R Z7217 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),(R Z4883 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1777,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1777,Z1777⟩,⟨Z2454,Z6328,Z2454,Z2454⟩,⟨Z3733,Z7483,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4197 u93 93),(R Z7750 u28 28),(R u1 Z45 1)⟩,⟨Z1049,(R (R Z5020 u63 63) u127 127),Z1049,Z1049⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5694,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u62 Z2789 62),Z6755,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4614,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1360,Z5263,Z1360,Z1360⟩,⟨Z2223,(R (R Z5801 u63 63) u127 127),Z2223,Z2223⟩,⟨(R u126 Z3198 126),(R Z6880 u119 119),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z599,(R (R Z4820 u76 76) u93 93),Z599,Z599⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z5474,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨Z2320,Z6044,Z2320,Z2320⟩,⟨Z3572,Z7287,Z3572,Z3572⟩⟩,⟨⟨Z787,Z4926,Z787,Z787⟩,⟨Z1822,(R (R (R Z5583 u63 63) u93 93) u127 127),Z1822,Z1822⟩,⟨(R u57 Z2509 57),(R Z6412 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3776,(R Z7518 u88 88),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4334,(R Z7829 u119 119),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1098,Z5045,Z1098,Z1098⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z5724 u63 63) u127 127),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z2955 121),Z6789,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4696,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1391,Z5287,Z1391,Z1391⟩,⟨Z2243,(R (R Z5827 u63 63) u127 127),Z2243,Z2243⟩,⟨Z3359,Z6950,Z3359,Z3359⟩⟩,⟨⟨Z655,(R Z4842 u76 76),Z655,Z655⟩,⟨(R u65 Z1700 65),(R (R Z5502 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2367 62),Z6180,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3619,(R (R Z7343 u28 28) u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z830 1),Z4959,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1859,Z5608,Z1859,Z1859⟩,⟨Z2566,Z6480,Z2566,Z2566⟩,⟨Z3835,(R Z7589 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4466 u63 63) u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R Z5222 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z5745,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z6814,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4742 u76 76),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u62 Z1509 62),(R Z5418 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2259,(R (R Z5856 u63 63) u127 127),Z2259,Z2259⟩,⟨Z3430,Z7018,Z3430,Z3430⟩⟩,⟨⟨Z705,(R Z4862 u76 76),Z705,Z705⟩,⟨Z1746,(R Z5525 u93 93),Z1746,Z1746⟩,⟨Z2403,(R Z6252 u88 88),Z2403,Z2403⟩,⟨Z3672,(R Z7413 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u90 Z899 90),Z4979,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1902,Z5636,Z1902,Z1902⟩,⟨(R u116 Z2643 116),(R (R Z6568 u28 28) u119 119),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3877,(R Z7639 u88 88),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3992 u76 76),Z7656,(R u1 Z11 1)⟩,⟨(R Z913 u84 84),Z4984,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1920,(R (R Z5649 u63 63) u127 127),Z1920,Z1920⟩,⟨Z2659,Z6589,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4492,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5228 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2159 u10 10),Z5754,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u121 Z3047 121),Z6825,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4747 u76 76),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1553,(R Z5427 u93 93),Z1553,Z1553⟩,⟨Z2267,(R (R Z5865 u63 63) u127 127),Z2267,Z2267⟩,⟨Z3446,(R Z7192 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),(R Z4868 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,(R Z5536 u93 93),Z1755,Z1755⟩,⟨(R Z2427 u63 63),Z6272,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3707,(R Z7438 u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4080,(R Z7719 u88 88),(R u65 Z30 65)⟩,⟨(R u20 Z982 20),Z5006,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u104 Z1965 104),(R (R Z5671 u63 63) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2732,Z6717,Z2732,Z2732⟩⟩,⟨⟨Z294,Z4568,Z294,Z294⟩,⟨(R u121 Z1277 121),Z5247,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2202,(R (R Z5782 u63 63) u127 127),Z2202,Z2202⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6850,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4783 u63 63) u76 76) u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1604 u127 127),Z5458,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2294 u76 76),(R Z5992 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3515,(R Z7228 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z754,(R Z4892 u76 76),Z754,Z754⟩,⟨Z1793,(R Z5564 u93 93),Z1793,Z1793⟩,⟨(R (R Z2480 u40 40) u64 64),Z6352,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3742,Z7497,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4220,Z7772,(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1073 u93 93),Z5029,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u104 Z2058 104),(R (R Z5704 u63 63) u127 127),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R Z2849 u56 56) u63 63),Z6766,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4628,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1373,Z5269,Z1373,Z1373⟩,⟨Z2230,(R (R Z5810 u63 63) u127 127),Z2230,Z2230⟩,⟨Z3321,Z6911,Z3321,Z3321⟩⟩,⟨⟨Z621,(R Z4828 u76 76),Z621,Z621⟩,⟨(R u1 Z1663 1),Z5482,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2346,(R Z6057 u88 88),Z2346,Z2346⟩,⟨Z3593,Z7308,Z3593,Z3593⟩⟩,⟨⟨Z804,Z4931,Z804,Z804⟩,⟨(R u104 Z1845 104),Z5593,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2535 121),Z6427,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3784,Z7553,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4356,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R Z5053 u63 63) u127 127),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z5730,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2960 121),(R Z6796 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4720 u63 63) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1427,Z5294,Z1427,Z1427⟩,⟨Z2248,(R (R Z5834 u63 63) u127 127),Z2248,Z2248⟩,⟨Z3378,(R Z6972 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z676,(R (R (R Z4848 u63 63) u76 76) u127 127),Z676,Z676⟩,⟨Z1715,(R Z5510 u93 93),Z1715,Z1715⟩,⟨(R u126 Z2382 126),Z6200,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3642,Z7377,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z847 65),(R Z4967 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1864 116),Z5617,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2586 u52 52),(R Z6504 u88 88),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3860,(R (R Z7596 u28 28) u119 119),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4014 u76 76),(R (R Z7691 u28 28) u88 88),(R u1 Z18 1)⟩,⟨(R u20 Z926 20),Z4989,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1924,Z5656,Z1924,Z1924⟩,⟨(R u116 Z2695 116),Z6620,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4510 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1187 20),(R Z5233 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u74 Z2166 74),Z5764,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u121 Z3060 121),(R Z6833 u88 88),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4770 u76 76) u93 93),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1559,Z5432,Z1559,Z1559⟩,⟨Z2273,Z5906,Z2273,Z2273⟩,⟨Z3456,Z7202,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z723 7),(R Z4872 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,(R Z5543 u93 93),Z1760,Z1760⟩,⟨Z2434,Z6300,Z2434,Z2434⟩,⟨Z3713,(R Z7447 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4090,(R Z7735 u28 28),(R u65 Z34 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5011 u63 63) u127 127),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u7 Z1990 7),Z5678,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2766 u118 118) u119 119),Z6724,(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩⟩,⟨⟨Z298,Z4590,Z298,Z298⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5256,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2212,Z5789,Z2212,Z2212⟩,⟨(R u62 Z3181 62),Z6859,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z553,(R Z4811 u76 76),Z553,Z553⟩,⟨Z1609,Z5465,Z1609,Z1609⟩,⟨Z2302,Z6008,Z2302,Z2302⟩,⟨Z3524,(R Z7245 u88 88),Z3524,Z3524⟩⟩,⟨⟨Z774,(R Z4899 u76 76),Z774,Z774⟩,⟨Z1813,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1813,Z1813⟩,⟨(R u104 Z2489 104),Z6368,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3758,Z7506,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4240,Z7799,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1077,(R (R Z5035 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u104 Z2067 104),Z5711,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z2940 57),Z6773,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4646 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1377,(R (R Z5276 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2236,Z5817,Z2236,Z2236⟩,⟨Z3327,(R Z6922 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z646 u93 93),(R Z4832 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1674 1),Z5489,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2354 62),Z6072,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3609,Z7314,Z3609,Z3609⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4936 u63 63) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5598,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u121 Z2544 121),(R Z6448 u119 119),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3806,(R Z7568 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4368 u63 63) u127 127),Z159,Z159⟩,⟨Z1129,Z5211,Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z5734,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6802,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z387,(R Z4734 u76 76),Z387,Z387⟩,⟨Z1455,Z5301,Z1455,Z1455⟩,⟨Z2252,(R (R Z5842 u63 63) u127 127),Z2252,Z2252⟩,⟨Z3386,(R Z6986 u88 88),Z3386,Z3386⟩⟩,⟨⟨Z680,(R Z4852 u76 76),Z680,Z680⟩,⟨Z1729,(R Z5514 u93 93),Z1729,Z1729⟩,⟨(R u126 Z2390 126),Z6220,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3649,Z7398,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z854 65),(R Z4971 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,Z5625,Z1885,Z1885⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6524 u88 88),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3864,Z7614,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4042 u76 76),(R Z7697 u88 88),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),Z4994,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1949,Z5661,Z1949,Z1949⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6644,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z268,Z4528,Z268,Z268⟩,⟨(R u20 Z1199 20),Z5237,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u74 Z2177 74),Z5769,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6840 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z503,(R Z4774 u76 76),Z503,Z503⟩,⟨(R Z1577 u63 63),Z5437,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2280,Z5964,Z2280,Z2280⟩,⟨Z3471,Z7211,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z739 71),(R Z4879 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1764,(R Z5552 u93 93),Z1764,Z1764⟩,⟨(R Z2451 u127 127),Z6316,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3725,Z7464,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4108,(R Z7742 u28 28),(R u1 Z39 1)⟩,⟨Z1044,Z5016,Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R (R Z5686 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2777 62),Z6751,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4600,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1353,Z5260,Z1353,Z1353⟩,⟨Z2219,Z5796,Z2219,Z2219⟩,⟨(R u62 Z3192 62),Z6866,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R (R Z4816 u76 76) u93 93),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5471,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2313,Z6036,Z2313,Z2313⟩,⟨Z3534,(R Z7254 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z780,(R Z4923 u93 93),Z780,Z780⟩,⟨Z1817,(R Z5579 u93 93),Z1817,Z1817⟩,⟨(R u104 Z2498 104),Z6404,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3763,(R Z7513 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4328,Z7820,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1086,Z5040,Z1086,Z1086⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z5716 u63 63) u127 127),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u57 Z2947 57),(R Z6783 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4670 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1388,Z5283,Z1388,Z1388⟩,⟨Z2240,(R (R Z5822 u63 63) u127 127),Z2240,Z2240⟩,⟨Z3352,Z6940,Z3352,Z3352⟩⟩,⟨⟨(R Z651 u93 93),(R Z4839 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1694 65),Z5497,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2362 62),(R Z6100 u119 119),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3614,Z7326,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z817 1),Z4956,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1855 104),Z5603,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2551 121),Z6464,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3825,(R Z7582 u88 88),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4422,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1139 7),Z5218,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),Z5739,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3018,(R Z6808 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4739 u76 76),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1470,Z5308,Z1470,Z1470⟩,⟨Z2256,(R (R Z5849 u63 63) u127 127),Z2256,Z2256⟩,⟨Z3425,(R Z6998 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z693,(R (R (R Z4858 u63 63) u76 76) u127 127),Z693,Z693⟩,⟨Z1740,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1740,Z1740⟩,⟨Z2396,Z6240,Z2396,Z2396⟩,⟨Z3661,Z7405,Z3661,Z3661⟩⟩,⟨⟨(R u20 Z877 20),(R Z4975 u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1895,(R (R Z5631 u63 63) u127 127),Z1895,Z1895⟩,⟨(R Z2635 u52 52),(R Z6548 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3874,Z7627,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4062,(R Z7708 u88 88),(R u65 Z26 65)⟩,⟨Z969,Z5002,Z969,Z969⟩,⟨(R u104 Z1954 104),Z5665,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2719,(R Z6672 u119 119),Z2719,Z2719⟩⟩,⟨⟨Z287,Z4554,Z287,Z287⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5242,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2194,Z5774,Z2194,Z2194⟩,⟨(R u116 Z3117 116),(R Z6845 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z519,(R Z4778 u76 76),Z519,Z519⟩,⟨Z1585,(R (R Z5453 u63 63) u127 127),Z1585,Z1585⟩,⟨(R Z2290 u76 76),Z5976,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3503,Z7221,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),(R Z4884 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,(R Z5559 u93 93),Z1787,Z1787⟩,⟨Z2461,Z6335,Z2461,Z2461⟩,⟨Z3735,Z7489,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4206,(R Z7751 u28 28),(R u65 Z62 65)⟩,⟨Z1050,Z5022,Z1050,Z1050⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5696,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u62 Z2790 62),Z6758,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4616,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),Z5264,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2224,Z5802,Z2224,Z2224⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6903,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z602,(R (R Z4824 u76 76) u93 93),Z602,Z602⟩,⟨(R (R Z1655 u94 94) u128 128),Z5475,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2336,Z6048,Z2336,Z2336⟩,⟨Z3574,Z7295,Z3574,Z3574⟩⟩,⟨⟨Z788,Z4927,Z788,Z788⟩,⟨Z1827,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1827,Z1827⟩,⟨(R u57 Z2512 57),Z6416,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3778,(R Z7522 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4338,Z7837,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1101,(R (R Z5046 u63 63) u127 127),Z1101,Z1101⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5725,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2956 121),Z6790,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4704,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1392,Z5288,Z1392,Z1392⟩,⟨Z2244,Z5828,Z2244,Z2244⟩,⟨Z3372,Z6953,Z3372,Z3372⟩⟩,⟨⟨Z656,(R Z4843 u76 76),Z656,Z656⟩,⟨(R u65 Z1701 65),Z5504,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2368 62),Z6184,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3620,(R Z7347 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z833,Z4960,Z833,Z833⟩,⟨(R u116 Z1860 116),Z5610,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2581 u52 52),Z6484,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3840,(R Z7590 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4468 u63 63) u127 127),Z194,Z194⟩,⟨(R u7 Z1146 7),(R Z5224 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2131,(R (R Z5746 u63 63) u127 127),Z2131,Z2131⟩,⟨(R u57 Z3032 57),Z6815,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4743 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1510 62),(R Z5420 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2260,Z5858,Z2260,Z2260⟩,⟨Z3437,Z7023,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z707 7),(R Z4863 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1749,(R Z5530 u93 93),Z1749,Z1749⟩,⟨Z2412,(R Z6256 u28 28),Z2412,Z2412⟩,⟨Z3675,Z7417,Z3675,Z3675⟩⟩,⟨⟨(R u90 Z907 90),Z4980,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1903,(R (R Z5637 u63 63) u127 127),Z1903,Z1903⟩,⟨(R u116 Z2647 116),Z6572,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3878,(R Z7646 u28 28),Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34681 ok34681)
