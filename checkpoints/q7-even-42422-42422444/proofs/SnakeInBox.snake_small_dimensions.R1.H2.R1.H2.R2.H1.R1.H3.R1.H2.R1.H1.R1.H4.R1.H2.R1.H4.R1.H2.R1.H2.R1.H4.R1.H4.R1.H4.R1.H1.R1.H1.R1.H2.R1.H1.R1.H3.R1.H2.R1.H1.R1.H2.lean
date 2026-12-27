import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s40991 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408183) (lf 107762877497376) (lf 90117)) (node (lf 88858040197222780681601030) (lf 8486457122796149047324) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595147973) (lf 116561655005256) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076843046387410583718) (lf 1130500274902138922) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433759) (lf 3408231) (lf 122057602613296) (lf 1433759)) (node (lf 91882494649641645491159056) (lf 1117009263874179112) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1728595) (lf 136353133035596) (lf 1728595) (lf 1728595)) (node (lf 1941739) (lf 828747002958528520) (lf 1941739) (lf 1941739))) (node (node (lf 12416376981) (lf 864791188308672523) (lf 127556637229126) (lf 12416376981)) (node (lf 94905178124558541550600218) (lf 116560447045686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691900407449987498056) (lf 1053965465221365856) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 958549) (lf 999900281742016524) (lf 958549) (lf 958549))) (node (node (lf 121506840682637) (lf 15435874315) (lf 121506840682637) (lf 121506840682637)) (node (lf 13356277955) (lf 128655343566906) (lf 13356277955) (lf 13356277955)) (node (lf 122609909481630) (lf 1130534357749841932) (lf 122609909481630) (lf 122609909481630)) (node (lf 3350935) (lf 8781442895090918227990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 972878685722574886) (lf 1409359877)) (node (lf 1333122667058085896) (lf 8634085118581622439964) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 58829040083011) (lf 1117002666804543560) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129454227497) (lf 1130522265537675312) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11879587985) (lf 3359091) (lf 972885284000301124) (lf 11879587985)) (node (lf 1515699) (lf 15435874344) (lf 1515699) (lf 1515699)) (node (lf 102762974726246480931749908) (lf 1035944469373681748) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 131407411994831) (lf 1044936277747367944) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14564139169) (lf 12886007872) (lf 14564139169) (lf 14564139169)) (node (lf 35738356244511) (lf 9150593966940080570422) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272265) (lf 15704342628) (lf 15101272265) (lf 15101272265)) (node (lf 1693419988264583272) (lf 7010456383720266088468) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6375596055) (lf 7084369465202851627036) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021381) (lf 9150503900445091135552) (lf 55531042021381) (lf 55531042021381)) (node (lf 9445746397716005191840) (lf 1130496975025029142) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162383) (lf 8781541974282720559126) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40134926016521) (lf 3391821) (lf 8781650069469870669862) (lf 40134926016521)) (node (lf 1450125) (lf 918836583665713192) (lf 1450125) (lf 1450125)) (node (lf 42336231399437) (lf 8634031101774372962380) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465800) (lf 16845881406) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1220629) (lf 3441021) (lf 1044953873154637912) (lf 1220629)) (node (lf 101717107957927) (lf 7379562420672666271798) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641470487) (lf 1053959967663145046) (lf 52232641470487) (lf 52232641470487)) (node (lf 132507057856689) (lf 7305577262904345001996) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 85232590957989897477251082) (lf 116554944118795) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144030826654) (lf 864793389076840506) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241869909) (lf 138001460928574) (lf 6241869909) (lf 6241869909)) (node (lf 2056427) (lf 104463537258516) (lf 2056427) (lf 2056427))) (node (node (lf 10625612834976808796176) (lf 8633913981795782049820) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687948871) (lf 1008911876090445888) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280644) (lf 1130507970409906202) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326231) (lf 855785094605422618) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13758505101) (lf 3211615) (lf 855785096081817648) (lf 13758505101)) (node (lf 11879702695) (lf 1035937872303685672) (lf 11879702695) (lf 11879702695)) (node (lf 8707854107422429315212) (lf 9150593979034708475980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407411765419) (lf 16845979722) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10256632915856606773254) (lf 85768618082315) (lf 122058542137406) (lf 10256632915856606773254)) (node (lf 12953526455) (lf 109963377180726) (lf 12953526455) (lf 12953526455)) (node (lf 8191327264458147414166) (lf 131955757547606) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 811059) (lf 7305631306099873546252) (lf 811059) (lf 811059))) (node (node (lf 15944730714125) (lf 9060515930) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744801) (lf 8486457139288823463994) (lf 141300197744801) (lf 141300197744801)) (node (lf 1826911) (lf 1130531058946473992) (lf 1826911) (lf 1826911)) (node (lf 17249018097) (lf 7010483406417541988374) (lf 17249018097) (lf 17249018097))) (node (node (lf 12953329809) (lf 900805694092541980) (lf 12953329809) (lf 12953329809)) (node (lf 8486430125394151096454) (lf 7822338331533634011208) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726957799) (lf 1130522264463933472) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260711) (lf 828753601639006240) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 111061412429856) (lf 155659)) (node (lf 88859811120685952352403462) (lf 8265105201110486532124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147913) (lf 9150548940839411433544) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454243941) (lf 1130512369530224682) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187857) (lf 3391851) (lf 8781623053369664536624) (lf 1187857)) (node (lf 12953460881) (lf 14362001448) (lf 12953460881) (lf 12953460881)) (node (lf 6107619411) (lf 8855401042256591503444) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 828753600028393480) (lf 1957999) (lf 1957999))) (node (node (lf 14563942551) (lf 1116992772206690358) (lf 8781695123058330501190) (lf 14563942551)) (node (lf 105015911276699) (lf 8634040096878999814198) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384981) (lf 126458870415456) (lf 14564384981) (lf 14564384981)) (node (lf 8121147447) (lf 7453376395475658784780) (lf 8121147447) (lf 8121147447))) (node (node (lf 990879889489084556) (lf 16107044875) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13624729795) (lf 7896107289032050409536) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517664) (lf 1130494775867523092) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3547567) (lf 12349259798) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 7305766428382346068006) (lf 4630683653)) (node (lf 10994736874783047434250) (lf 10469802012) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99739700883462732043010058) (lf 126457259802696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642313) (lf 138001461477438) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812111379) (lf 3375481) (lf 972886383511928902) (lf 1812111379)) (node (lf 1499191) (lf 16643981352) (lf 1499191) (lf 1499191)) (node (lf 121510599237829) (lf 14227898452) (lf 121510599237829) (lf 121510599237829)) (node (lf 1080995317913600174) (lf 8560145008904202862600) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 972878685320429716) (lf 954875280248963148) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11732412989545260630046) (lf 1080963973644058678) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52233044189211) (lf 9150639029324633423974) (lf 52233044189211) (lf 52233044189211)) (node (lf 136905775456473) (lf 7010483405318030360596) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12819112095) (lf 7896026204447548293148) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853827) (lf 954868680830386240) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859683) (lf 1130511268676403222) (lf 1859683) (lf 1859683)) (node (lf 3293455) (lf 127553416003606) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205152083120300038) (lf 3391829) (lf 855785095679164458) (lf 9740205152083120300038)) (node (lf 1433647) (lf 1080966172666970152) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601153036) (lf 963882476483821644) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 61030211084331) (lf 1130534361105285182) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1243039678521843716) (lf 3383707) (lf 1071984267011932264) (lf 1243039678521843716)) (node (lf 101717107859607) (lf 8265006136212335362102) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 8486511197877514797142) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1085498367919587504) (lf 8191029985643268849676) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 102814874558611) (lf 14228185172) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356260897) (lf 9150449853951027707962) (lf 35738356260897) (lf 35738356260897)) (node (lf 6510321741) (lf 1130485978969063432) (lf 6510321741) (lf 6510321741)) (node (lf 1007677) (lf 111060607123476) (lf 1007677) (lf 1007677))) (node (node (lf 10805829789) (lf 7822284264148849655836) (lf 10805829789) (lf 10805829789)) (node (lf 98531217821735768226848774) (lf 8634085138372831739968) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13134604257418583777348) (lf 16845586458) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3375389) (lf 972878684917268506) (lf 3375389) (lf 3375389)))) (node (node (node (lf 253969) (lf 3408225) (lf 1044936280431722544) (lf 253969)) (node (lf 12819226795) (lf 954875276826345512) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 1080976068271964236) (lf 6375989323) (lf 6375989323)) (node (lf 9224444023324234301610) (lf 1130534361910591562) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84023517546408279781031942) (lf 112159246352424) (lf 8560289153779092930622) (lf 84023517546408279781031942)) (node (lf 136902151184567) (lf 8265060179407863906358) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798001593970114710) (lf 1117015860944044122) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023651) (lf 8191102043237306908684) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477269) (lf 737291) (lf 33537319477269) (lf 33537319477269)) (node (lf 141300197630113) (lf 8265105217603160948794) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690001999) (lf 1130488178260787212) (lf 53332690001999) (lf 53332690001999)) (node (lf 17248952513) (lf 828753600967917590) (lf 17248952513) (lf 17248952513))) (node (node (lf 8265006124671624773776) (lf 7822338307344378200092) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1646665) (lf 8633995070778330677320) (lf 1646665) (lf 1646665)) (node (lf 135805324288167) (lf 1130496976098770982) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522857) (lf 6494019613846566944800) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 548883) (lf 3244351) (lf 130852622024736) (lf 548883)) (node (lf 126456052375686) (lf 117658213859356) (lf 126456052375686) (lf 126456052375686)) (node (lf 128107668906121) (lf 1117002666804461640) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642343) (lf 1130525563669954602) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214731785) (lf 3162479) (lf 12752191550) (lf 2214731785)) (node (lf 1080969475564880016) (lf 1117015860944044072) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430134467) (lf 1053958868151517268) (lf 14430134467) (lf 14430134467)) (node (lf 61030076833871) (lf 96766150443016) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10805747849) (lf 954865384644313146) (lf 122060286967896) (lf 10805747849)) (node (lf 1126004372998013082) (lf 100062269751350) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136903762043081) (lf 131956428636256) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130775) (lf 8781559983183671934988) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214846491) (lf 819740897712603164) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 8633977051981774651456) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212065) (lf 1130507970007253012) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260681) (lf 1071957876451164182) (lf 3260681) (lf 3260681)))) (node (node (node (lf 319495) (lf 3260743) (lf 8560172046994641551398) (lf 319495)) (node (lf 15772016811) (lf 128653330300956) (lf 15772016811) (lf 15772016811)) (node (lf 113813212455107) (lf 9150666034429723279432) (lf 113813212455107) (lf 113813212455107)) (node (lf 136905372803303) (lf 1507451) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403094675) (lf 3473785) (lf 13557497930) (lf 10403094675)) (node (lf 34638307581975) (lf 7822257256844736544822) (lf 34638307581975) (lf 34638307581975)) (node (lf 990910679573217428) (lf 8855491114249139077204) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129856946225) (lf 111059801817096) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269787) (lf 1035940073541779532) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 126456051843126) (lf 106115691372719) (lf 106115691372719)) (node (lf 50033349713947) (lf 136354877866086) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153058410315186360) (lf 91269397528596) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14966579355) (lf 8486322014807327686684) (lf 14966579355) (lf 14966579355)) (node (lf 112163609419970) (lf 9150539929242110165056) (lf 112163609419970) (lf 112163609419970)) (node (lf 15772475619) (lf 1130522263792844822) (lf 15772475619) (lf 15772475619)) (node (lf 3227925) (lf 7010483408616565243930) (lf 3227925) (lf 3227925)))) (node (node (node (lf 221195) (lf 3359063) (lf 8191210146121038413866) (lf 221195)) (node (lf 7449485359) (lf 963875879145439272) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 117661435084876) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076801067) (lf 16845930564) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 10537312403) (lf 819740903148535836) (lf 7969885257028256448574) (lf 10537312403)) (node (lf 135802505322663) (lf 7527172402059630149686) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610110881943) (lf 123159664394326) (lf 122610110881943) (lf 122610110881943)) (node (lf 958563) (lf 7010456379322219577356) (lf 958563) (lf 958563))) (node (node (lf 102265185861787) (lf 1008923970718318603) (lf 102265185861787) (lf 102265185861787)) (node (lf 1441187619047702560) (lf 109963645616186) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6241755165) (lf 1130496974085505032) (lf 6241755165) (lf 6241755165)) (node (lf 14020074998952721350716) (lf 8560262109091584475156) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 15100813471) (lf 864776897073512476) (lf 15100813471) (lf 15100813471)) (node (lf 127007083520195) (lf 1080969471202197568) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273252903) (lf 1130494776672829472) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522845) (lf 8191210137324945391642) (lf 3522845) (lf 3522845)))) (node (node (node (lf 81605370723245044590002182) (lf 3539297) (lf 104465416306736) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 1035940071326973992) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 8855473095452583051340) (lf 7449862223) (lf 7449862223)) (node (lf 7584194667) (lf 16846274670) (lf 7584194667) (lf 7584194667))) (node (node (lf 14429708439) (lf 9060515880) (lf 111063828348996) (lf 14429708439)) (node (lf 2039993) (lf 112162400469046) (lf 2039993) (lf 2039993)) (node (lf 66526426882133) (lf 1053968763756265562) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056403) (lf 8191120057635816423436) (lf 2056403) (lf 2056403))) (node (node (lf 88521223397525) (lf 15033171979) (lf 88521223397525) (lf 88521223397525)) (node (lf 1153027620231053472) (lf 12482986042) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 12913148743045081579550) (lf 1130496974353940492) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3187075) (lf 93468555034646) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 918820092602056732) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 7896161336625625464904) (lf 57730333745223) (lf 57730333745223)) (node (lf 127008828350631) (lf 1130511269750145062) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260715) (lf 855785095008075808) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 7969786164642314584102) (lf 1597575)) (node (lf 57727649128487) (lf 1116978477548650524) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262138234951729288) (lf 9150593976835685220424) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500754985) (lf 1130511270421233712) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10805715085) (lf 3408241) (lf 1071961177267748926) (lf 10805715085)) (node (lf 1466515) (lf 136347495727144) (lf 1466515) (lf 1466515)) (node (lf 51133264076869) (lf 8634085149367948017748) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507192090831) (lf 909828288926007304) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14563844233) (lf 12482723851) (lf 130856782774366) (lf 14563844233)) (node (lf 4362575901) (lf 12214550582) (lf 4362575901) (lf 4362575901)) (node (lf 15101272277) (lf 1117019159478976612) (lf 15101272277) (lf 15101272277)) (node (lf 16577650871) (lf 130851279847436) (lf 16577650871) (lf 16577650871))) (node (node (lf 2080595991) (lf 85768618180636) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 7896125303430559924288) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890961569) (lf 1130534358286712852) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244301) (lf 8191210135125922136086) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1368199) (lf 3195211) (lf 122056931524646) (lf 1368199)) (node (lf 1450155) (lf 100062269456424) (lf 1450155) (lf 1450155)) (node (lf 128656686547147) (lf 954875277229064268) (lf 128656686547147) (lf 128656686547147)) (node (lf 1117024664621465800) (lf 138004682702958) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 12013723795) (lf 3219847) (lf 14899675230) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 8486340043499488362550) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761367) (lf 131955623329876) (lf 1761367) (lf 1761367)) (node (lf 1657386792527921200) (lf 130851011411976) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 50031738740763) (lf 13690830859) (lf 50031738740763) (lf 50031738740763)) (node (lf 7084410014100092207262) (lf 136351656640566) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 104576584816600607743361050) (lf 136355548954736) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056315) (lf 96766955749396) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104918) (lf 7379535384781250838556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 8634040102376557953088) (lf 1630279) (lf 1630279)) (node (lf 59930430972003) (lf 1130494776270176282) (lf 59930430972003) (lf 59930430972003)) (node (lf 3211543) (lf 828755800259641370) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9887580933094851559428) (lf 3440987) (lf 118758665027626) (lf 9887580933094851559428)) (node (lf 4228243495) (lf 918844280247222312) (lf 4228243495) (lf 4228243495)) (node (lf 1062970472097464516) (lf 13690945612) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 109412288176133265261609002) (lf 1130514570432561222) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14295474325) (lf 954848891969896476) (lf 111063425695806) (lf 14295474325)) (node (lf 9076653869361651925142) (lf 8265042165009354391606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 14362116182) (lf 122609976533143) (lf 122609976533143)) (node (lf 974931) (lf 84671790792716) (lf 974931) (lf 974931))) (node (node (lf 18143888236565) (lf 1080981567373705302) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389089) (lf 8486421110491804434490) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832804045) (lf 1130512367248523272) (lf 14832804045) (lf 14832804045)) (node (lf 2105581) (lf 84672461881366) (lf 2105581) (lf 2105581))) (node (node (lf 15100813469) (lf 7527172387765978988572) (lf 15100813469) (lf 15100813469)) (node (lf 118211393151171) (lf 128655746220096) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214755541699262988326) (lf 1130507970812559392) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3277089) (lf 111061009776666) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1695889) (lf 3457381) (lf 108863462883376) (lf 1695889)) (node (lf 62126769446953) (lf 963886874261880872) (lf 62126769446953) (lf 62126769446953)) (node (lf 14966972615) (lf 9150639015030982262860) (lf 14966972615) (lf 14966972615)) (node (lf 7584194637) (lf 1130534363923857512) (lf 7584194637) (lf 7584194637))) (node (node (lf 118209782210711) (lf 136348502523944) (lf 130855037943876) (lf 118209782210711)) (node (lf 34638576115739) (lf 954863183272247350) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287332425) (lf 15704342618) (lf 53332287332425) (lf 53332287332425)) (node (lf 1728691) (lf 855785093665898508) (lf 1728691) (lf 1728691))) (node (node (lf 121506572230805) (lf 819211) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033730115) (lf 1080966172667314234) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926440472734) (lf 1130512367516958732) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3252619) (lf 7305703369191469744150) (lf 3252619) (lf 3252619))) (node (node (lf 30239724199971) (lf 7896161312436369653788) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933166948361) (lf 8486457146985404858440) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805189808295) (lf 1130522264866586662) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260721) (lf 999900283084193824) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 8560172043696106668064) (lf 155653)) (node (lf 88859811084653856798556166) (lf 8634031075386093895708) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 8265105225299742343240) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 138001058709546) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695903) (lf 3457383) (lf 127555160834096) (lf 1695903)) (node (lf 12953460911) (lf 14227767336) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 8265105231896812109908) (lf 5839167571) (lf 5839167571)) (node (lf 16175177933) (lf 84671522357256) (lf 16175177933) (lf 16175177933))) (node (node (lf 14563860629) (lf 900819985864507399) (lf 130855172161606) (lf 14563860629)) (node (lf 94905178115550791936065562) (lf 963870381855916086) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622509781) (lf 1117015860944076896) (lf 123709622509781) (lf 123709622509781)) (node (lf 2023543) (lf 1044936278015803404) (lf 2023543) (lf 2023543))) (node (node (lf 121506572181645) (lf 15704580202) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624713411) (lf 131953878499386) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1130485979774369812) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 855785094336987158) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 999900283486847014) (lf 4630585349)) (node (lf 1333122667527872520) (lf 9150593952646429409308) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 58829979623499) (lf 13422592072) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500738633) (lf 1130525564072607792) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 792721505079361672) (lf 3391859) (lf 999906881764573252) (lf 792721505079361672)) (node (lf 1466517) (lf 15704342568) (lf 1466517) (lf 1466517)) (node (lf 102762974726248130400518164) (lf 1053958868151599188) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131407411994799) (lf 1071957875511640072) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14564139145) (lf 12885426187) (lf 14564139145) (lf 14564139145)) (node (lf 96111964126363120197550110) (lf 123157516910646) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16711950553) (lf 1117024657037197412) (lf 16711950553) (lf 16711950553)) (node (lf 1693419988264583256) (lf 7305604288900155785236) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6375858207) (lf 7379517370382741323804) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 112163071557696) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564941984) (lf 1130500273559961622) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211535) (lf 111060741341206) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740061023700435124228) (lf 3457357) (lf 7010555475006696325162) (lf 9740061023700435124228)) (node (lf 1941681) (lf 954865381221548072) (lf 1941681) (lf 1941681)) (node (lf 59928551710733) (lf 8855392030659290234956) (lf 59928551710733) (lf 59928551710733)) (node (lf 136355549880520) (lf 1130522266477199422) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 1243008891726479364) (lf 3473789) (lf 1071975470918910040) (lf 1243008891726479364)) (node (lf 105015777091751) (lf 7527136373262611120182) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 1117010363385856086) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419314353) (lf 81373255860236) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 85232590957989897410068490) (lf 1035944471588290644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 860289795624386718) (lf 8265006138411358617658) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241869901) (lf 138002266234954) (lf 6241869901) (lf 6241869901)) (node (lf 2056379) (lf 8560145015501272629268) (lf 2056379) (lf 2056379))) (node (node (lf 10625756950164884652048) (lf 9150422815860589019164) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98530627489893313900199942) (lf 105559827890240) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134604257418583777378) (lf 1130511268944838682) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3162395) (lf 882806692369694746) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13758603405) (lf 3277151) (lf 12349472816) (lf 13758603405)) (node (lf 12819243183) (lf 1080973869248479272) (lf 12819243183) (lf 12819243183)) (node (lf 1062970472097415308) (lf 123158993305676) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 129207851638955) (lf 1130522267282505802) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10256777031044682629126) (lf 1116978478555529244) (lf 127556100358206) (lf 10256777031044682629126)) (node (lf 1515703) (lf 7822338321638029361206) (lf 1515703) (lf 1515703)) (node (lf 9076798002144061571222) (lf 136353804124246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 679987) (lf 87970325725196) (lf 679987) (lf 679987))) (node (node (lf 33537051025429) (lf 6711623691) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115288670369) (lf 8634031091878768312378) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690034775) (lf 1130534357481406472) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249018081) (lf 87970996813846) (lf 17249018081) (lf 17249018081))) (node (node (lf 15100813457) (lf 8633977032190565351452) (lf 15100813457) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 918844281186779208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 1130525562998865952) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309863) (lf 7305658338692754096160) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286731) (lf 3440955) (lf 118757993938976) (lf 286731)) (node (lf 127005875364007) (lf 963856088875843612) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906181) (lf 117661166649416) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500755045) (lf 1130514568553513002) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140957193) (lf 3441003) (lf 882809992917844030) (lf 1140957193)) (node (lf 16174817457) (lf 737320) (lf 16174817457) (lf 16174817457)) (node (lf 14430150867) (lf 9150548947436481200212) (lf 14430150867) (lf 14430150867)) (node (lf 62129856929895) (lf 91268592222216) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12416376969) (lf 12214255623) (lf 118760812511306) (lf 12416376969)) (node (lf 105015911211163) (lf 8855401025763917086774) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622509769) (lf 8855491120846208843872) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798647) (lf 108861046964236) (lf 7986798647) (lf 7986798647))) (node (node (lf 990878240020267148) (lf 16643981319) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161600707) (lf 8265042170506912530496) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315872) (lf 1130496974890811412) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178761) (lf 972878684648833046) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3162439) (lf 8560145025396877279270) (lf 1105927)) (node (lf 10994736881380318601226) (lf 8634112140179386712092) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 99740291179273090748661770) (lf 8855491107652069310536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642281) (lf 138001998348358) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1812127763) (lf 3408249) (lf 999907981276201030) (lf 1812127763)) (node (lf 34638307680295) (lf 7084387493895012302902) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307415701) (lf 8634112170965712289876) (lf 119311307415701) (lf 119311307415701)) (node (lf 1080995317645164718) (lf 107761266884616) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 972878684649324680) (lf 112159246467148) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691405495) (lf 12214632502) (lf 106115691405495) (lf 106115691405495)) (node (lf 51133398212635) (lf 128658296356966) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956185305) (lf 7305631310497920057364) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14966595743) (lf 819740900128636956) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289283) (lf 8486457142587358347328) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 1130512368188047382) (lf 6913040483) (lf 6913040483)) (node (lf 3326223) (lf 130851950936086) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13490069641) (lf 3424597) (lf 12349423658) (lf 13490069641)) (node (lf 3288719403) (lf 12482723880) (lf 3288719403) (lf 3288719403)) (node (lf 100344827939107644646129676) (lf 8265105227498765598796) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 59930565173291) (lf 1130514570298343492) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 10537312403) (lf 9060024331) (lf 107764890763326) (lf 10537312403)) (node (lf 105015642841255) (lf 864791190724673590) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610110882003) (lf 8634085150467459645526) (lf 122610110882003) (lf 122610110882003)) (node (lf 1153054011731837104) (lf 6125012663782550487052) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 102815008776339) (lf 14227767307) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356162593) (lf 105565599039546) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510321693) (lf 1130488177992351752) (lf 6510321693) (lf 6510321693)) (node (lf 893021) (lf 118757188632596) (lf 893021) (lf 893021))) (node (node (lf 106113677910173) (lf 7896071240443822080028) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217821735768159698950) (lf 9150593972437638709312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 1130525562596212762) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 999900282681540634) (lf 3391773) (lf 3391773)))) (node (node (node (lf 385055) (lf 3440993) (lf 1071957878195994672) (lf 385055)) (node (lf 16040452267) (lf 963882476215304232) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 1117004865827799116) (lf 7449731147) (lf 7449731147)) (node (lf 9224435015574619766954) (lf 16846094424) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 12282159251) (lf 116557292929064) (lf 8781650082664010203198) (lf 12282159251)) (node (lf 16711622839) (lf 918834386253217846) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 15033172058) (lf 1777753) (lf 1777753)) (node (lf 2023635) (lf 6494019602851450667020) (lf 2023635) (lf 2023635))) (node (node (lf 85837127663781805736280084) (lf 123152013983755) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 869299194036617376) (lf 963872581550260282) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 105784551419033653416149022) (lf 1130491476795719692) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17248821441) (lf 91269531746326) (lf 17248821441) (lf 17248821441))) (node (node (lf 2886000675) (lf 7896125283639350624284) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 8855355999663247949896) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608413863) (lf 1130500274633703462) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162411) (lf 8781415878990712094752) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548899) (lf 3277119) (lf 8191327234213792120864) (lf 548899)) (node (lf 1035927981531652230) (lf 1008892084881145884) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044953874296258756) (lf 13422510152) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129454243913) (lf 1130531061228175402) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3288473609) (lf 3244399) (lf 972881985465417790) (lf 3288473609)) (node (lf 3959873587) (lf 15033172008) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 1117009263874228308) (lf 14430134419) (lf 14430134419)) (node (lf 13503521126143666798638) (lf 855785093397463048) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12416458901) (lf 963872583899070522) (lf 127557845188696) (lf 12416458901)) (node (lf 1126002723126591642) (lf 1035927976699183158) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564384969) (lf 136354475212896) (lf 14564384969) (lf 14564384969)) (node (lf 16712130743) (lf 118756651761676) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214846487) (lf 900805692213231644) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 9150485886046581620800) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345490649) (lf 1130512368053829652) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293449) (lf 7305766419586253045782) (lf 3293449) (lf 3293449)))) (node (node (node (lf 581639) (lf 3293511) (lf 108862791794726) (lf 581639)) (node (lf 15772115115) (lf 131951865233436) (lf 15772115115) (lf 15772115115)) (node (lf 129206509478091) (lf 131954818023496) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789404873) (lf 2056376) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12013707411) (lf 3506553) (lf 999910180299456586) (lf 12013707411)) (node (lf 65425170161703) (lf 837769592289312822) (lf 65425170161703) (lf 65425170161703)) (node (lf 972894631594852500) (lf 9150639019429028773972) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 62129856913457) (lf 118756383326216) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 32437539397651) (lf 1080976069815566412) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691372703) (lf 8855491097756464660534) (lf 106115691372703) (lf 106115691372703)) (node (lf 104576584825608357357961290) (lf 9150666053121420951658) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315055288) (lf 6494019607249497178132) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12819095703) (lf 8855256896282189807644) (lf 12819095703) (lf 12819095703)) (node (lf 116561655931074) (lf 116561118134336) (lf 116561655931074) (lf 116561655931074)) (node (lf 15504007363) (lf 1130525562327777302) (lf 15504007363) (lf 15504007363)) (node (lf 3277077) (lf 7305631313796454940698) (lf 3277077) (lf 3277077)))) (node (node (node (lf 352267) (lf 3277145) (lf 108863060230186) (lf 352267)) (node (lf 3154468903) (lf 1080969471201902632) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849485) (lf 1008918473160212556) (lf 121509793849485) (lf 121509793849485)) (node (lf 61030076604459) (lf 1130522266879852612) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117108525670547) (lf 837755301658050588) (lf 8191246185913173721150) (lf 117108525670547)) (node (lf 135802505322647) (lf 7822320307239519846454) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415303) (lf 1053959967663226966) (lf 135804250415303) (lf 135804250415303)) (node (lf 958547) (lf 7231817308207136849932) (lf 958547) (lf 958547))) (node (node (lf 102265051635858) (lf 117656804687958) (lf 102265051635858) (lf 102265051635858)) (node (lf 11806208975238779502624) (lf 7822338323837052616762) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15101305045) (lf 1130500272620437512) (lf 15101305045) (lf 15101305045)) (node (lf 2105595) (lf 5903651740395191353366) (lf 2105595) (lf 2105595))) (node (node (lf 123708011454623) (lf 8633941003393546321948) (lf 123708011454623) (lf 123708011454623)) (node (lf 118211393167559) (lf 12885721152) (lf 118211393167559) (lf 118211393167559)) (node (lf 61029808136231) (lf 1130496975696117792) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178785) (lf 8560145018799807512602) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1187975) (lf 3375461) (lf 8191210149419573297200) (lf 1187975)) (node (lf 8781505959783715651750) (lf 1080976068271767592) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893198023) (lf 9150621000632472748108) (lf 13893198023) (lf 13893198023)) (node (lf 7315742821) (lf 1130534362850115672) (lf 7315742821) (lf 7315742821))) (node (node (lf 14429905047) (lf 6711214091) (lf 118760409858116) (lf 14429905047)) (node (lf 16711688377) (lf 7896161326730020814902) (lf 16711688377) (lf 16711688377)) (node (lf 53332287348809) (lf 15435874394) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056371) (lf 8781415867995595816972) (lf 2056371) (lf 2056371))) (node (node (lf 88521223397517) (lf 126452897726564) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027619828400288) (lf 1008908577824047162) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025162959) (lf 1130500272888872972) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195139) (lf 8560054944608236683286) (lf 3195139) (lf 3195139))) (node (node (lf 30239321546787) (lf 8633995046589074866204) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933166964745) (lf 954873078205808712) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726941383) (lf 1130512369261789222) (lf 135805726941383) (lf 135805726941383)) (node (lf 3309867) (lf 891813892027105312) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597587) (lf 3408193) (lf 891813892429758502) (lf 1597587)) (node (lf 57727112241161) (lf 10469720092) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874296258696) (lf 123158724870216) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 57731273269289) (lf 1130512369932877872) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 11879456909) (lf 3441009) (lf 891820490707484740) (lf 11879456909)) (node (lf 12550856883) (lf 819240) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 8855446078252865290324) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192090799) (lf 12349145096) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14564139157) (lf 963875882433953856) (lf 130857453863016) (lf 14564139157)) (node (lf 1564735) (lf 1008906378800791606) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 15435874404) (lf 14564368585) (lf 14564368585)) (node (lf 1117028512710705334) (lf 8781650055176219508748) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 4228112411) (lf 1116978477548240924) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 8265060184905422045248) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345441441) (lf 1130488178931875862) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260685) (lf 8560145016600784257046) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1630343) (lf 3244363) (lf 127554489745446) (lf 1630343)) (node (lf 11879669901) (lf 1035927976698888232) (lf 11879669901) (lf 11879669901)) (node (lf 128656552321218) (lf 8265096220299510841420) (lf 128656552321218) (lf 128656552321218)) (node (lf 136355549880550) (lf 1130511271360757822) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 12013756563) (lf 3375485) (lf 15570763880) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 8633913996089433210934) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775721031) (lf 136353669906516) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192107241) (lf 8191327221019652587528) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 50031738707987) (lf 963886877550231636) (lf 50031738707987) (lf 50031738707987)) (node (lf 864796144299327662) (lf 7379562422871689527354) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 104576584825607806998102042) (lf 137998776573974) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007723) (lf 8781442893991406600212) (lf 1007723) (lf 1007723))) (node (node (lf 1318945) (lf 7822257242551085383708) (lf 1318945) (lf 1318945)) (node (lf 47833655337027) (lf 8855401031261475225664) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731139264581) (lf 1130496975293464602) (lf 57731139264581) (lf 57731139264581)) (node (lf 3227927) (lf 93468823470106) (lf 3227927) (lf 3227927)))) (node (node (node (lf 81000833945388945089052676) (lf 3473755) (lf 127554758180906) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 954873077803057192) (lf 7449468967) (lf 7449468967)) (node (lf 990904631520952460) (lf 1008918473428697164) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 109412288176133265261412394) (lf 16845946950) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1745045) (lf 963856091224653852) (lf 7969903271426765963326) (lf 1745045)) (node (lf 9076626847213796245654) (lf 900819987743703094) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068439) (lf 126458199326806) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007715) (lf 8191048000041778364428) (lf 1007715) (lf 1007715))) (node (node (lf 18143888236557) (lf 1117010364392734806) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744825) (lf 8633995063081749282874) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832803997) (lf 1130514566271811592) (lf 14832803997) (lf 14832803997)) (node (lf 2105565) (lf 8559982887014198624278) (lf 2105565) (lf 2105565))) (node (node (lf 106113677893777) (lf 7822320292945868685340) (lf 106113677893777) (lf 106113677893777)) (node (lf 127008023044291) (lf 9150666030031676768320) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777123) (lf 1130512368859136032) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162407) (lf 118757591285786) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1302663) (lf 3506533) (lf 8781541988576371720240) (lf 1302663)) (node (lf 11215908654132681310224) (lf 1008922871206674472) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16040714439) (lf 128656551526476) (lf 16040714439) (lf 16040714439)) (node (lf 7315693645) (lf 76974940848136) (lf 7315693645) (lf 7315693645))) (node (node (lf 7896026205551422750854) (lf 1105960) (lf 111063962566726) (lf 7896026205551422750854)) (node (lf 34638576050203) (lf 8486457137089800208438) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769429) (lf 16107044954) (lf 66526963769429) (lf 66526963769429)) (node (lf 1126035161941164210) (lf 909828289194442764) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 121506572230797) (lf 1053968765702455398) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033746499) (lf 12483067962) (lf 5033746499) (lf 5033746499)) (node (lf 123160269340830) (lf 1130514566540247052) (lf 123160269340830) (lf 123160269340830)) (node (lf 3260675) (lf 96767089967126) (lf 3260675) (lf 3260675))) (node (node (lf 56628003266595) (lf 954848888949997596) (lf 56628003266595) (lf 56628003266595)) (node (lf 57729259970569) (lf 8634031099575349706824) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266394310) (lf 1130525563401519142) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309873) (lf 1044936279357980704) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 108862389141536) (lf 286725)) (node (lf 88859811120682653817520134) (lf 9150539909450900865052) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906183) (lf 963880278131654728) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076870067985174806694) (lf 1130507971483648042) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695919) (lf 3539303) (lf 130853695766576) (lf 1695919)) (node (lf 16174686383) (lf 1008923970718318632) (lf 16174686383) (lf 16174686383)) (node (lf 6107603027) (lf 963886875201421396) (lf 6107603027) (lf 6107603027)) (node (lf 1974509) (lf 828750301493461000) (lf 1974509) (lf 1974509))) (node (node (lf 10805764233) (lf 954863185621057590) (lf 8560289158177139441734) (lf 10805764233)) (node (lf 94905178124557991190806554) (lf 8265105215404137693238) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441764553) (lf 15033204832) (lf 119311441764553) (lf 119311441764553)) (node (lf 8121147495) (lf 8560145011103226118156) (lf 8121147495) (lf 8121147495))) (node (node (lf 720662262378037388) (lf 15704342539) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 136351925076026) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 1130488178797658132) (lf 53332690018337) (lf 53332690018337)) (node (lf 3482023) (lf 891813891356016662) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1044936279760633894) (lf 1409392645)) (node (lf 1400875) (lf 123155772080156) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 8855473093253559795784) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500738601) (lf 1130531061630828592) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1204243) (lf 3506547) (lf 1044942878038360132) (lf 1204243)) (node (lf 1515669) (lf 1117024657037197352) (lf 1515669) (lf 1515669)) (node (lf 119311307530437) (lf 1080980466318475348) (lf 119311307530437) (lf 119311307530437)) (node (lf 1080995317913796814) (lf 7305766411889671651336) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 828750302433935496) (lf 918844280247222283) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11732417495893935505438) (lf 1035927976699265078) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 16711885001) (lf 16107044964) (lf 16711885001) (lf 16711885001)) (node (lf 1693419988130267224) (lf 84672327663636) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10805829787) (lf 7527091322972686172188) (lf 10805829787) (lf 10805829787)) (node (lf 97926681079912863791333380) (lf 7896161332227578953792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564909216) (lf 138001058545686) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244303) (lf 118757322850326) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205138888510980100) (lf 3490125) (lf 7305703380186586021930) (lf 9740205138888510980100)) (node (lf 1941645) (lf 963872580610506792) (lf 1941645) (lf 1941645)) (node (lf 59928551661581) (lf 9150539935839179931724) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 1130525565012131902) (lf 1925227) (lf 1925227))) (node (node (lf 10182981046450943836164) (lf 3506557) (lf 1044957171689521246) (lf 10182981046450943836164)) (node (lf 105015777091735) (lf 7822284278442500816950) (lf 105015777091735) (lf 105015777091735)) (node (lf 65427317907479) (lf 14362034262) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153054011731837160) (lf 5682272791614206427148) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 87421711769747) (lf 1053958870097805396) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581121) (lf 864793389747929146) (lf 1581121) (lf 1581121)) (node (lf 6241869853) (lf 138004682154094) (lf 6241869853) (lf 6241869853)) (node (lf 1007725) (lf 107762072190996) (lf 1007725) (lf 1007725))) (node (node (lf 87046201075363972919820304) (lf 102265050841116) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217785703672605851654) (lf 12885639232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604255219359170628) (lf 1130512368456482842) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3195163) (lf 909828290133966874) (lf 3195163) (lf 3195163)))) (node (node (node (lf 112160656195725) (lf 3318163) (lf 972878686393663536) (lf 112160656195725)) (node (lf 16040468655) (lf 1117002666804314152) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 1035940071327170636) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234498250) (lf 1130525565817438282) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 10256777044238822162438) (lf 10470088732) (lf 130854635290686) (lf 10256777044238822162438)) (node (lf 16711622839) (lf 7896125297933001785398) (lf 16711622839) (lf 16711622839)) (node (lf 9076770979996205891734) (lf 123152013983834) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 111830139851395718072385586) (lf 7453232280287582666764) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129237069845) (lf 136348502523994) (lf 51129237069845) (lf 51129237069845)) (node (lf 141300197695665) (lf 8855392020763685584954) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690034767) (lf 1130484879725854732) (lf 53332690034767) (lf 53332690034767)) (node (lf 17249018049) (lf 8191075027137100775446) (lf 17249018049) (lf 17249018049))) (node (node (lf 15101075617) (lf 9150485866255372320796) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489772093574) (lf 8265060189303468556360) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407277777063) (lf 1130531060557086752) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408169) (lf 91270202834976) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 548875) (lf 3506491) (lf 122056528871456) (lf 548875)) (node (lf 100067236438150) (lf 8634040082585348653084) (lf 100067236438150) (lf 100067236438150)) (node (lf 119310502109321) (lf 109957874401352) (lf 119310502109321) (lf 119310502109321)) (node (lf 57731273498697) (lf 16845717546) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731789) (lf 3457387) (lf 891817192172601406) (lf 2214731789)) (node (lf 16174686353) (lf 123152013983784) (lf 16174686353) (lf 16174686353)) (node (lf 14295916739) (lf 117661971955796) (lf 14295916739) (lf 14295916739)) (node (lf 62129856929871) (lf 93467615510536) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14563860617) (lf 12214919222) (lf 122059347443786) (lf 14563860617)) (node (lf 1126004372998078634) (lf 117659958689846) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136904298930391) (lf 128657893703776) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986667575) (lf 8191246158425383026700) (lf 7986667575) (lf 7986667575))) (node (node (lf 990879889489035404) (lf 16644104312) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235342531) (lf 900825485301841984) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401323098144) (lf 1130500273425743892) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3211529) (lf 999900282413105174) (lf 3211529) (lf 3211529)))) (node (node (node (lf 73735) (lf 3211591) (lf 8781505954281794551846) (lf 73735)) (node (lf 90068884532267569981440010) (lf 126454307012636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385855918090) (lf 9150639012831959007304) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129453998121) (lf 138002266783818) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5570224147) (lf 3424633) (lf 1044943977549987910) (lf 5570224147)) (node (lf 34638307680279) (lf 7379535399074901999670) (lf 34638307680279) (lf 34638307680279)) (node (lf 121510330671253) (lf 9150621005030519259220) (lf 121510330671253) (lf 121510330671253)) (node (lf 1076488969238724782) (lf 108860778528776) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 972878685320429704) (lf 112156226453515) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691405487) (lf 8634112154473037873206) (lf 106115691405487) (lf 106115691405487)) (node (lf 52232909905947) (lf 9150666050922397696102) (lf 52232909905947) (lf 52232909905947)) (node (lf 136904835801273) (lf 87970862596116) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10671579287) (lf 8264961085922410414108) (lf 10671579287) (lf 10671579287)) (node (lf 117111747322053) (lf 8634031095177303195712) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181475939) (lf 1130514567211335702) (lf 7181475939) (lf 7181475939)) (node (lf 3178773) (lf 8560262110191096102934) (lf 3178773) (lf 3178773)))) (node (node (node (lf 109960827576454) (lf 3473749) (lf 999900283755282474) (lf 109960827576454)) (node (lf 3288719399) (lf 900825483422728232) (lf 3288719399) (lf 3288719399)) (node (lf 12249124504285601103884) (lf 963882477154910284) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 59930564976683) (lf 13154295876) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1220755) (lf 105562176487435) (lf 8560172060188781084734) (lf 1220755)) (node (lf 105015642841239) (lf 8486367065097252634678) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748167) (lf 8855446079352376918102) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153054011731804336) (lf 6272586616372495335436) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 837756402579759250) (lf 117656804606038) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738221944865) (lf 8486403096093294919738) (lf 35738221944865) (lf 35738221944865)) (node (lf 6241820749) (lf 1130491476527284232) (lf 6241820749) (lf 6241820749)) (node (lf 892989) (lf 127553281785876) (lf 892989) (lf 892989))) (node (node (lf 123705863954589) (lf 864776896402423836) (lf 123705863954589) (lf 123705863954589)) (node (lf 113812943986883) (lf 123158187999296) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029942616135) (lf 1130531060154433562) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440925) (lf 1044936278955327514) (lf 3440925) (lf 3440925)))) (node (node (node (lf 647199) (lf 3490145) (lf 7305766433879904206896) (lf 647199)) (node (lf 12819226791) (lf 1008918473160097832) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 13691027532) (lf 6375989319) (lf 6375989319)) (node (lf 9224444022773874507946) (lf 16846143582) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14429642899) (lf 117656804573224) (lf 8781695118660283990078) (lf 14429642899)) (node (lf 1581241) (lf 8486421108292781178934) (lf 1581241) (lf 1581241)) (node (lf 53332287348821) (lf 128649974808666) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023603) (lf 828755799320117260) (lf 2023603) (lf 2023603))) (node (node (lf 85837127663781805736280076) (lf 1117015861950873696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119024) (lf 117660227125306) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12913153249393756454942) (lf 1130494775330652172) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 1157561459784024256) (lf 8560036930209727168534) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 3422871587) (lf 918820091930968092) (lf 3422871587) (lf 3422871587)) (node (lf 57729259987013) (lf 9150503904843137646664) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526599) (lf 138001058676774) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195179) (lf 96767761055776) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309887) (lf 828759099599880230) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 85768618590236) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972888033719779464) (lf 8486511190180933402696) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129454243881) (lf 1130534359763107882) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3288604689) (lf 3285391) (lf 999903583229689918) (lf 3288604689)) (node (lf 1499315) (lf 126450683117608) (lf 1499315) (lf 1499315)) (node (lf 963886882651390098) (lf 14227816532) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 13503521126143398363182) (lf 882806691161735176) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14563942549) (lf 1053944576446644282) (lf 130856380121176) (lf 14563942549)) (node (lf 4362575931) (lf 1053942375477100598) (lf 4362575931) (lf 4362575931)) (node (lf 16711885015) (lf 1053968763756265572) (lf 16711885015) (lf 16711885015)) (node (lf 16577781975) (lf 122055186694156) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228128799) (lf 918820090991149084) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 109964048269376) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 1130514567077117972) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178765) (lf 104463671476246) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122439) (lf 3342663) (lf 8191246172719034187814) (lf 1122439)) (node (lf 129205167055019) (lf 136349911810076) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206375243971) (lf 136352864600136) (lf 129206375243971) (lf 129206375243971)) (node (lf 136904835915977) (lf 138003608961118) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161191059) (lf 3539321) (lf 1044946176573243466) (lf 14161191059)) (node (lf 65425170161687) (lf 8264979114614571089974) (lf 65425170161687) (lf 65425170161687)) (node (lf 990909030104334484) (lf 128657088397396) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1657386792662171752) (lf 122054918258696) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 50029725442067) (lf 1117004866834595916) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911309487) (lf 128655075131446) (lf 105015911309487) (lf 105015911309487)) (node (lf 104576584825608357357961242) (lf 131957099724906) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531562716496056) (lf 93468420816916) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14966579351) (lf 100066027552796) (lf 14966579351) (lf 14966579351)) (node (lf 116561924366530) (lf 8265105220901695832128) (lf 116561924366530) (lf 116561924366530)) (node (lf 15772442819) (lf 1130534358420930582) (lf 15772442819) (lf 15772442819)) (node (lf 3326229) (lf 87971265249306) (lf 3326229) (lf 3326229)))) (node (node (node (lf 614411) (lf 3359067) (lf 8781541985277836836906) (lf 614411)) (node (lf 4228243499) (lf 1116998268757737512) (lf 4228243499) (lf 4228243499)) (node (lf 121509793800333) (lf 112156897656908) (lf 121509793800333) (lf 121509793800333)) (node (lf 58830516477995) (lf 1130525565414785092) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14295408787) (lf 864776894657298439) (lf 8560181067388035842110) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 7896107283534492270646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 1080981565830103126) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007735) (lf 7305604284502109274124) (lf 1007735) (lf 1007735))) (node (node (lf 102265185853586) (lf 1035945571099918422) (lf 102265185853586) (lf 102265185853586)) (node (lf 1441187618913386528) (lf 7896125300132025040954) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101305037) (lf 138001058430984) (lf 15101305037) (lf 15101305037)) (node (lf 2056429) (lf 828747003898052630) (lf 2056429) (lf 2056429))) (node (node (lf 10805813393) (lf 9150449837458353291292) (lf 10805813393) (lf 10805813393)) (node (lf 127007486189767) (lf 8855473088855513284672) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798918) (lf 1130500274231050272) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211553) (lf 107762474844186) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1302673) (lf 3391845) (lf 107763951239216) (lf 1302673)) (node (lf 1450033) (lf 1117004865827602472) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 126457528238156) (lf 14966972619) (lf 14966972619)) (node (lf 7315742797) (lf 1130531064717836382) (lf 7315742797) (lf 7315742797))) (node (node (lf 118208171532435) (lf 126452897726504) (lf 122058944790596) (lf 118208171532435)) (node (lf 1531963) (lf 954863182601158710) (lf 1531963) (lf 1531963)) (node (lf 66526963769431) (lf 1080992560946430042) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859795) (lf 96766418878476) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682651) (lf 131950455947364) (lf 121506840682651) (lf 121506840682651)) (node (lf 1597507) (lf 8634085135074296856634) (lf 1597507) (lf 1597507)) (node (lf 123710025162911) (lf 138001058463756) (lf 123710025162911) (lf 123710025162911)) (node (lf 3219847) (lf 8781415873493153955862) (lf 3219847) (lf 3219847))) (node (node (lf 30239724216359) (lf 9150503880653881835548) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 8265096218100487585864) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805726941351) (lf 1130514568285077542) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178801) (lf 12349341728) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 13020315782) (lf 3440961) (lf 909828290939273254) (lf 13020315782)) (node (lf 57727649128457) (lf 1008892085149630492) (lf 57727649128457) (lf 57727649128457)) (node (lf 1044953874296242312) (lf 1053952271081832520) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 66528037642341) (lf 1130514568956166192) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715081) (lf 3457393) (lf 909834889216999492) (lf 10805715081)) (node (lf 12282388627) (lf 1080990361923141672) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 9150593983432754987092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192058063) (lf 972878683709308936) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12416458889) (lf 1053947873035026439) (lf 8781695136252470034526) (lf 12416458889)) (node (lf 35738356244535) (lf 8486511180285328752694) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885013) (lf 1080992560946430052) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 82473304375316) (lf 2039929) (lf 2039929))) (node (node (lf 6375596059) (lf 10469310492) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 918839883811356736) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564942040) (lf 1130491477466808342) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293453) (lf 107762206408726) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3260747) (lf 8191327237512327004198) (lf 1122313)) (node (lf 1400973) (lf 1053942375476805672) (lf 1400973) (lf 1400973)) (node (lf 128656686538946) (lf 954875277900152908) (lf 128656686538946) (lf 128656686538946)) (node (lf 131957033582792) (lf 1130512370872401982) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 14161240211) (lf 3391869) (lf 15973417070) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 8855274924974350483510) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232775720983) (lf 1008923970718351446) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303419363561) (lf 828743704692031500) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 85231410240267290920763402) (lf 1008922873824018516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299327646) (lf 7822284280641524072506) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810525) (lf 137999045009434) (lf 1810525) (lf 1810525)) (node (lf 1007707) (lf 855785094202769428) (lf 1007707) (lf 1007707))) (node (node (lf 53330676293661) (lf 7896044218846057807900) (lf 53330676293661) (lf 53330676293661)) (node (lf 47834058006599) (lf 9150548936441364922432) (lf 47834058006599) (lf 47834058006599)) (node (lf 59930162520133) (lf 1130500273828397082) (lf 59930162520133) (lf 59930162520133)) (node (lf 3277079) (lf 7010555466210603302938) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9887797105876965343236) (lf 3490139) (lf 130853293113386) (lf 9887797105876965343236)) (node (lf 7449600047) (lf 109957203165224) (lf 7449600047) (lf 7449600047)) (node (lf 1062962225558880396) (lf 8486511192379956658252) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 109412288167125515646877738) (lf 1130525565549002822) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 14295474325) (lf 1008892087498440732) (lf 8191264200311683235902) (lf 14295474325)) (node (lf 9076653869361651826838) (lf 8855337975369133785142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 128657222615126) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007699) (lf 828750301761896460) (lf 1007699) (lf 1007699))) (node (node (lf 33537319477275) (lf 14362402902) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115691323553) (lf 112162668904506) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832738461) (lf 16845438984) (lf 14832738461) (lf 14832738461)) (node (lf 1941725) (lf 6125039690877872898070) (lf 1941725) (lf 1941725))) (node (node (lf 123705863938193) (lf 900805693421453340) (lf 123705863938193) (lf 123705863938193)) (node (lf 127008023109831) (lf 131954281152576) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608643271) (lf 1130514567882424352) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211559) (lf 122056126218266) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1433735) (lf 3539301) (lf 111062486171696) (lf 1433735)) (node (lf 11216124826914795094032) (lf 116554944118824) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16040845519) (lf 9150666036628746534988) (lf 16040845519) (lf 16040845519)) (node (lf 16175177963) (lf 81372987424776) (lf 16175177963) (lf 16175177963))) (node (node (lf 10805764245) (lf 327691) (lf 118760544075846) (lf 10805764245)) (node (lf 94905178124558541550665770) (lf 8634031089679745056822) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426865737) (lf 16643981402) (lf 66526426865737) (lf 66526426865737)) (node (lf 991349) (lf 12349177868) (lf 991349) (lf 991349))) (node (node (lf 88521223348365) (lf 1117019160485757030) (lf 88521223348365) (lf 88521223348365)) (node (lf 5570617411) (lf 8634112156672061128762) (lf 5570617411) (lf 5570617411)) (node (lf 123160269275294) (lf 16845471756) (lf 123160269275294) (lf 123160269275294)) (node (lf 3285391) (lf 7969786155846221561878) (lf 3285391) (lf 3285391))) (node (node (lf 56628540137507) (lf 8265096193911231774748) (lf 56628540137507) (lf 56628540137507)) (node (lf 57730333745161) (lf 8855392028460266979400) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266394278) (lf 1130531060959739942) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326257) (lf 1071957877122252832) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 8560181050895361425440) (lf 548869)) (node (lf 88859811120685952419553286) (lf 116558702215196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119310502125705) (lf 8634040106774604464200) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 1130511270018580522) (lf 1908841) (lf 1908841))) (node (node (lf 927837191354318982) (lf 3359083) (lf 8191327243009885143088) (lf 927837191354318982)) (node (lf 132504104607919) (lf 1080981565829988392) (lf 132504104607919) (lf 132504104607919)) (node (lf 5704933395) (lf 8634040113371674230868) (lf 5704933395) (lf 5704933395)) (node (lf 1941709) (lf 87970057289736) (lf 1941709) (lf 1941709))) (node (node (lf 12416458903) (lf 963870384875814966) (lf 8781650087062056714310) (lf 12416458903)) (node (lf 105015911276715) (lf 963870382527004726) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762043093) (lf 8634112177562782056544) (lf 136903762043093) (lf 136903762043093)) (node (lf 8121147479) (lf 107761535320076) (lf 8121147479) (lf 8121147479))) (node (node (lf 990879889489084564) (lf 16107233392) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235326147) (lf 7822320312737077985344) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457348696) (lf 1130491477332590612) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3514795) (lf 909828289865531414) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 1071957877524906022) (lf 4630618117)) (node (lf 10994520702000933650442) (lf 1053928081826021404) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 58829979607107) (lf 9150620998433449492552) (lf 58829979607107) (lf 58829979607107)) (node (lf 57731139051561) (lf 1130534360165761072) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1543675923) (lf 3252619) (lf 13289062470) (lf 1543675923)) (node (lf 12349489300) (lf 16107044904) (lf 12349489300) (lf 12349489300)) (node (lf 117112149942421) (lf 1117009263874310228) (lf 117112149942421) (lf 117112149942421)) (node (lf 1080995317913796782) (lf 104462731952136) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 972865490509791368) (lf 13422878792) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11732417495893667069982) (lf 1053942375477182518) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9150593986187843240136) (lf 16643981412) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 141303956300009) (lf 828750302298767380) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10805829783) (lf 7822239228152575868956) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342723) (lf 8265096213702441074752) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214430691488) (lf 1130507970141470742) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3260687) (lf 122055857782806) (lf 3260687) (lf 3260687)))) (node (node (node (lf 79791760605864921497911300) (lf 3375445) (lf 7969786166841337839658) (lf 79791760605864921497911300)) (node (lf 129754184630412) (lf 102261292744744) (lf 129754184630412) (lf 129754184630412)) (node (lf 12249124504285601153092) (lf 116561923440716) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 61030211084363) (lf 1130531062570352702) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1243039678052057092) (lf 3539325) (lf 1071978769453793374) (lf 1243039678052057092)) (node (lf 135802505339063) (lf 7896071254737473241142) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 1008923970986836054) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445818464107210014896) (lf 82472767504396) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 102815008792731) (lf 1117009264881107028) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356260913) (lf 8633941019886220738618) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321749) (lf 1130484879457419272) (lf 6510321749) (lf 6510321749)) (node (lf 1007709) (lf 108861583835156) (lf 1007709) (lf 1007709))) (node (node (lf 10625756967207516225552) (lf 7527136358968959959068) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821732469624815622) (lf 1008911876358930496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13134604257418382426180) (lf 1130514567479771162) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244315) (lf 12349292570) (lf 3244315) (lf 3244315)))) (node (node (node (lf 139275) (lf 3375457) (lf 999900284157935664) (lf 139275)) (node (lf 11745452199) (lf 13422362664) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 1053954470105088076) (lf 5302214727) (lf 5302214727)) (node (lf 9224444023324234498218) (lf 1130531063375659082) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10256777044239291965446) (lf 10469212171) (lf 8191327250706466537534) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 918834385582129206) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061472918) (lf 1053965465221333082) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056439) (lf 91268860657676) (lf 2056439) (lf 2056439))) (node (node (lf 18143888187405) (lf 1106010) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197695649) (lf 116560715481146) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332690034719) (lf 1130485979237498892) (lf 53332690034719) (lf 53332690034719)) (node (lf 17248952545) (lf 8560009908611962896406) (lf 17248952545) (lf 17248952545))) (node (node (lf 123708011454609) (lf 109961632350236) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486466157489704943750) (lf 918844281857867848) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288199) (lf 1130534359092019232) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457321) (lf 8191102054232423186464) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 286739) (lf 3522875) (lf 127554087092256) (lf 286739)) (node (lf 126455515504774) (lf 9150548916650155622428) (lf 126455515504774) (lf 126455515504774)) (node (lf 128106595131529) (lf 1053952271081750600) (lf 128106595131529) (lf 128106595131529)) (node (lf 57731273498665) (lf 1130522265135022122) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288473613) (lf 3506539) (lf 909831590682116158) (lf 3288473613)) (node (lf 132504104607889) (lf 1035951066443415592) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 1008922871206723668) (lf 14295916691) (lf 14295916691)) (node (lf 62129856897103) (lf 828759097586614280) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14564139159) (lf 12214255627) (lf 130855440597066) (lf 14564139159)) (node (lf 1126004372998078618) (lf 1008906378532306998) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272279) (lf 9150666047623862812768) (lf 15101272279) (lf 15101272279)) (node (lf 16712130791) (lf 111060070252556) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302559) (lf 16643981323) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 8486403099391829803072) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212121) (lf 138001058529300) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227913) (lf 1044936278686892054) (lf 3227913) (lf 3227913)))) (node (node (node (lf 188423) (lf 3227975) (lf 107763280150566) (lf 188423)) (node (lf 12550791339) (lf 9150638988642703196188) (lf 12550791339) (lf 12550791339)) (node (lf 99740291233317385788735498) (lf 128656283091016) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500509225) (lf 1507445) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10134659219) (lf 3449251) (lf 1071965575314260038) (lf 10134659219)) (node (lf 30239992635415) (lf 7527109351664846848054) (lf 30239992635415) (lf 30239992635415)) (node (lf 990910679573217476) (lf 126458065109076) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1974385) (lf 7969885227341442498568) (lf 1974385) (lf 1974385))) (node (node (lf 972878685320413320) (lf 112159246549068) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691405471) (lf 8855473083357955145782) (lf 106115691405471) (lf 106115691405471)) (node (lf 52232909840411) (lf 131956831289446) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153058410315186392) (lf 828753600833699860) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12819095707) (lf 819740900799725596) (lf 12819095707) (lf 12819095707)) (node (lf 954875284611965122) (lf 8855392024062220468288) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7181492323) (lf 16845553686) (lf 7181492323) (lf 7181492323)) (node (lf 3195157) (lf 828750302701420570) (lf 3195157) (lf 3195157)))) (node (node (node (lf 106507) (lf 3490133) (lf 104465013653546) (lf 106507)) (node (lf 4228259887) (lf 918839882200645672) (lf 4228259887) (lf 4228259887)) (node (lf 121509793849541) (lf 9150548943038434689100) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030076801099) (lf 13154345028) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 14295408787) (lf 131950455947275) (lf 108864402407486) (lf 14295408787)) (node (lf 105015642742935) (lf 105565330604086) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881991) (lf 9150593984532266614870) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153054011597586608) (lf 828747003226963980) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 86871888846994) (lf 1008923973335646294) (lf 86871888846994) (lf 86871888846994)) (node (lf 1441187619047702576) (lf 9150485882748046737466) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820701) (lf 1130494775062216712) (lf 6241820701) (lf 6241820701)) (node (lf 761917) (lf 130851816718356) (lf 761917) (lf 761917))) (node (node (lf 12953329823) (lf 8265006121918684200988) (lf 12953329823) (lf 12953329823)) (node (lf 118210990497987) (lf 1053947873035321408) (lf 118210990497987) (lf 118210990497987)) (node (lf 61029942616103) (lf 1130534358689366042) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490077) (lf 104463939911706) (lf 3490077) (lf 3490077)))) (node (node (node (lf 647215) (lf 3514795) (lf 7453340386469849055280) (lf 647215)) (node (lf 16040452263) (lf 112156897542184) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 8634112166567665778764) (lf 7449731143) (lf 7449731143)) (node (lf 1941613) (lf 16846225512) (lf 1941613) (lf 1941613))) (node (node (lf 12282224791) (lf 123154362794024) (lf 108864805060676) (lf 12282224791)) (node (lf 16711688377) (lf 8855355989767643299894) (lf 16711688377) (lf 16711688377)) (node (lf 48934106603593) (lf 819290) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056419) (lf 7453250294686092181516) (lf 2056419) (lf 2056419))) (node (node (lf 85837127663780156267462668) (lf 15033491552) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231119008) (lf 1053944574500356154) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12913153249393488019486) (lf 765688910721662988) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162371) (lf 6494019608349008805910) (lf 3162371) (lf 3162371))) (node (node (lf 6644097059) (lf 8265060165114212745244) (lf 6644097059) (lf 6644097059)) (node (lf 40136939708425) (lf 112163608428616) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526567) (lf 1130507971215212582) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244331) (lf 8781442900588476366880) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 96768163708966) (lf 1204359)) (node (lf 26940786663433) (lf 1053928081825939484) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044945627757707400) (lf 8634085142770878251080) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66527500755017) (lf 1130507971886301232) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9731940489) (lf 3309935) (lf 1044939579503476798) (lf 9731940489)) (node (lf 1532083) (lf 131948912345128) (lf 1532083) (lf 1532083)) (node (lf 1744981) (lf 1008922871475208276) (lf 1744981) (lf 1744981)) (node (lf 132507192090855) (lf 891813890416492552) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12416360585) (lf 12483354682) (lf 127558247841886) (lf 12416360585)) (node (lf 4094124061) (lf 1080963973643976758) (lf 4094124061) (lf 4094124061)) (node (lf 123709622493385) (lf 1080990361923141732) (lf 123709622493385) (lf 123709622493385)) (node (lf 16577781943) (lf 127552744914956) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375612447) (lf 1008892084880736284) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021443) (lf 7822338327135587500096) (lf 55531042021443) (lf 55531042021443)) (node (lf 141302345490593) (lf 16845537300) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195149) (lf 7969849206241004863510) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 3162443) (lf 118758396592166) (lf 1237127)) (node (lf 128655344124075) (lf 963870381587218472) (lf 128655344124075) (lf 128655344124075)) (node (lf 113263389532354) (lf 7896161338824648720460) (lf 113263389532354) (lf 113263389532354)) (node (lf 136905372803273) (lf 138004280049768) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403111059) (lf 3187075) (lf 14497022040) (lf 10403111059)) (node (lf 65424633159703) (lf 837769592960401462) (lf 65424633159703) (lf 65424633159703)) (node (lf 990910679573102740) (lf 9150666041026793046100) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 13577312605488510992432) (lf 127552476479496) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50031738724379) (lf 13691314252) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911309471) (lf 131953610063926) (lf 105015911309471) (lf 105015911309471)) (node (lf 104576584825608357357895706) (lf 136355146301546) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058409375531192) (lf 8781415872393642328084) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14966841503) (lf 7084387479601361141788) (lf 14966841503) (lf 14966841503)) (node (lf 116561924391109) (lf 963875880085143616) (lf 116561924391109) (lf 116561924391109)) (node (lf 128658297348290) (lf 1130491477735243802) (lf 128658297348290) (lf 128658297348290)) (node (lf 3162391) (lf 8191075029336124031002) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1155085) (lf 3391835) (lf 111062083518506) (lf 1155085)) (node (lf 7449468971) (lf 12885426216) (lf 7449468971) (lf 7449468971)) (node (lf 130305886822541) (lf 1053954470105006156) (lf 130305886822541) (lf 130305886822541)) (node (lf 109412288176133265261609034) (lf 1130534361507938372) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1286293) (lf 918820094950866972) (lf 8781541996272953114686) (lf 1286293)) (node (lf 9076653869361651925158) (lf 900819987072614454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631495) (lf 1117010363385938006) (lf 122609976631495) (lf 122609976631495)) (node (lf 974947) (lf 7453178237092054122508) (lf 974947) (lf 974947))) (node (node (lf 1286173) (lf 1035945568885194763) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 918836585276473402) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101304989) (lf 1130507969201946632) (lf 15101304989) (lf 15101304989)) (node (lf 2056413) (lf 7010456384819777716246) (lf 2056413) (lf 2056413))) (node (node (lf 12953329821) (lf 105563585773596) (lf 12953329821) (lf 12953329821)) (node (lf 127008023060679) (lf 126456722931776) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798886) (lf 138001058627616) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244321) (lf 108861986488346) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1433745) (lf 3424613) (lf 8560172052492199690288) (lf 1433745)) (node (lf 35737416572945) (lf 13690830888) (lf 35737416572945) (lf 35737416572945)) (node (lf 16040714443) (lf 8855491109851092566092) (lf 16040714443) (lf 16040714443)) (node (lf 7584194661) (lf 1130534363252768862) (lf 7584194661) (lf 7584194661))) (node (node (lf 118209782145171) (lf 131950455947304) (lf 127556503011396) (lf 118209782145171)) (node (lf 34638710399003) (lf 8265096208204882935862) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426882121) (lf 1117021358502264922) (lf 66526426882121) (lf 66526426882121)) (node (lf 1859763) (lf 8781442889593360089100) (lf 1859763) (lf 1859763))) (node (node (lf 86322065875085) (lf 819207) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 123157785346106) (lf 4765294659) (lf 4765294659)) (node (lf 123160269340878) (lf 1130507969470382092) (lf 123160269340878) (lf 123160269340878)) (node (lf 3227907) (lf 828759098526138390) (lf 3227907) (lf 3227907))) (node (node (lf 56628540153895) (lf 112160655638556) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745221) (lf 954873078876897352) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143297191) (lf 16845684774) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211569) (lf 972878685319921696) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 872488965) (lf 3473729) (lf 12349390886) (lf 872488965)) (node (lf 1333122667527872550) (lf 8486511165991677591580) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 1663051) (lf 1080973869248708680) (lf 1663051) (lf 1663051)) (node (lf 62129454227529) (lf 16845766704) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11879456905) (lf 3482023) (lf 13154844740) (lf 11879456905)) (node (lf 12550824083) (lf 1117019159478976552) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632852) (lf 123159530176596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192058031) (lf 999900281473581064) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14563942537) (lf 1116998269764829248) (lf 14563942537) (lf 14563942537)) (node (lf 35738356244527) (lf 8634085132875273601078) (lf 35738356244527) (lf 35738356244527)) (node (lf 136904298930377) (lf 1117021358502264932) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466164312) (lf 828747003763834900) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228112407) (lf 6863008536317934354460) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 8633995066380284166208) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714764448) (lf 1130494776001740822) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326221) (lf 108861718052886) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40134925950981) (lf 3342667) (lf 8560289140584953397286) (lf 40134925950981)) (node (lf 1941675) (lf 12214255656) (lf 1941675) (lf 1941675)) (node (lf 1679437) (lf 8486457149184428113996) (lf 1679437) (lf 1679437)) (node (lf 136355080093896) (lf 1130514569895690302) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 999917876880851032) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 102266795671606) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106488855) (lf 117654455795798) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074417) (lf 7010429357724455305228) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85232590831888008332066826) (lf 116557293060180) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144299262110) (lf 7896071256936496496698) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510321755) (lf 138000118751274) (lf 6510321755) (lf 6510321755)) (node (lf 1007675) (lf 12349243412) (lf 1007675) (lf 1007675))) (node (node (lf 53330676293649) (lf 837755299309240348) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687899719) (lf 117660629778496) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930430971973) (lf 138001058578458) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293463) (lf 96767358402586) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10537279629) (lf 3539291) (lf 8781623050071129653290) (lf 10537279629)) (node (lf 11879702699) (lf 109957874253864) (lf 11879702699) (lf 11879702699)) (node (lf 1062970472097464460) (lf 8634085144969901506636) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131407546245323) (lf 1130534361642156102) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1237015) (lf 85770967482396) (lf 118760007204926) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9150485880549023481910) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 9150666042126304673878) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 811091) (lf 7010483400919983849484) (lf 811091) (lf 811091))) (node (node (lf 51129505521691) (lf 14362001419) (lf 51129505521691) (lf 51129505521691)) (node (lf 141300197744817) (lf 954865382295502906) (lf 141300197744817) (lf 141300197744817)) (node (lf 1008927826794610844) (lf 1130525561388253192) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 140754267504860) (lf 828750302432985110) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 123708011454621) (lf 8265042150715703230492) (lf 123708011454621) (lf 123708011454621)) (node (lf 7896134315035445444742) (lf 136352327729216) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608643239) (lf 16845635616) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227943) (lf 130852219371546) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1695879) (lf 3359079) (lf 118759067680816) (lf 1695879)) (node (lf 11216124835161333678096) (lf 1035944469373550632) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1071978770998051014) (lf 131955086458956) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 15906726093) (lf 82472499068936) (lf 15906726093) (lf 15906726093))) (node (node (lf 10134659209) (lf 837769590141796359) (lf 122059079008326) (lf 10134659209)) (node (lf 94905178124558541550665754) (lf 9150539923744552026166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769417) (lf 1035951066443448416) (lf 66526963769417) (lf 66526963769417)) (node (lf 958565) (lf 972878683977744396) (lf 958565) (lf 958565))) (node (node (lf 121506840682645) (lf 15436144742) (lf 121506840682645) (lf 121506840682645)) (node (lf 6644359235) (lf 126456320278586) (lf 6644359235) (lf 6644359235)) (node (lf 1008928926440472734) (lf 1130525561656688652) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3318163) (lf 8560081966206000955414) (lf 3318163) (lf 3318163))) (node (node (lf 56628540203047) (lf 954848889621086236) (lf 56628540203047) (lf 56628540203047)) (node (lf 119310502125765) (lf 9150539933640156676168) (lf 119310502125765) (lf 119310502125765)) (node (lf 8781695141208057757862) (lf 1130534359494672422) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359031) (lf 104464342564896) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p40991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29c6c252c385c60cea960c22900e248b43f647eb916e1faa909c74305c6484a95fc2e1067d4af63a08e0b2332382291fc1eb247d4aee13492b98e861d0411b52b783d6174c10452b581c23682959c7d72563229c3c752918062085c94852a7812a4a9c6e852afa4ae37da956cdf5233237ca955c1d90af94aa6017807124a203a2953c093023a353a952c4b9098616046fd52a39192201a950c38308c54a7e0418342a53b1d0494dd1991cb54a6604a80931a994a5e3a08bd8a52b064c0cc8db68fef1fb43fb827ca5271d0459a52918042010a947c7430de61b9c0d4921d05b60d0a946cdf50ba63962945c8b90f2d4a268fd827ca50f1d046dc8dc70ba646646e251438dca1d448a188a0a50b396c9328e6ca50735e49328d7ea417170c372920b10e51f76029803103d649b411487dd250322e43f647fb8ff61f7a93fc1df06e549f6018926ca4cb11e4932527b8322056c038805b24f31e8445b8794a4ef1d0c5bf52758eae041407f8186a4e711ac2378e588f0320d403887810f551de63bc924f8f4a01c23b8c0710f421e943b887790f1620bc9278046a4e301c41e287a524df229c417526d83d6080a935c5d306f60f2a934c37b09860f2a933d2391ba9499626c8580a4c71d04235846f1c3a466470d52618ca60dec297842ea4bf466472e525d9b8a46646e3525b81561df292cc043000603823fbc8b90fed491613680392489495e1368039248a38ca92ad25100e11df63be8070a4a7229c3dd52518f761fee45387a48efb1df43d3477f8efe1fea927c007078949363298daca49701440298dbaa49322dc3db521b805e486a923c04323ef01c48fb878aa48b0b0c10652438b960f2a920c74306ae0b0c19d477d8efa1ef4070523f849a00c43a1807123fa1e941a2877906761f7c1548200a47b0d14154833aa4770664070523982e6488291bc111054d1f6e45b87daa46b22e43e252338eaa1d0c3a08247246309a411b522f916e20aa916c8b90f4548ae0d4874304c648a61ae833e8eeb02ac0178774a44f025491251eb8ea61d0c8f55225838201c4911d1f70fa548863a18150a43f1dc43c58042a43b1d0c0d48359067d486e05580710eeb1e843d187a50ee21dd43bc87d30f8a1eec0e1813f0ac6038a90cc1af23d1485e3de88950fc1485607080430f6e22dc3c5521385da0cea908c1c101861f54907c8b90f5d483690682ed1c7148363a1833b05c638e2905c8c91141222645f8888a4131f8c038877f0f51481e3a191fea40b1e64901c7790f62030a900c1eb040147fe05b8154a3fb09ec8fdc07123f31fd48fbc8b70f4147d63a0846d08d247ce72f91991cd147c603a8077068547be01c826d041947b61728730913b00e4136820e8f0b1e1444e51eb80ee027c1b9833ea3d31d0c0aa433d88f2160219dc33d01020cea402c3ad0ab212ba3c4c7891009479e28387328e5f18d439747878f0e22ca8f2c81906a1478e07982daa3c304dc0b551afa35e201a3c1c8ad0f0620741a751df852a0a9a8eec71305ca1cca8edc7130eca0ba439951ad8ec246b28ecc74f06a1475e07984e4a3ab1624380848310d6212c24f51bb8916141c8dd51d381ae47228e8c3510576473e40c87ff91921ffa8e6c0850afd472e0db8340a3930a5c8e3c2f1054d471631b86c4a38706f41a851c181b2061a8dfc48b0a1246f62ad91bb81b212c28dcc29701b60a9a391c6fd0e4546de3888515236b1d9442ac2ef0e65212e457884a8f93215446487c8901b2174437880ca367211c8d8c8c910a946be46488a8a35b18c439751ab8c6e1cba428c8c910a146a61478287010d469e35d875ea34b006c2db51a38ea223043c188770b85468638f919f8b0e467645688af10d5466e38084ef09061272273c38909cd466623983890879465e80583f12009464e8c98eb2a32b1d8c39b51939d6e0fc475651918ec61d9c321518f8fb622dc3fa43138e860c4a8c6c075231701e42be518980760f8438a83dea30f20c42f3c8950f7917761f085dd0bce1bea8c2c1ab0af9460e03f801ca3031bfc2e4917f8ea221dc45788c0a2fb00ec23983dea2f711d421e51798e2215da8bbc47d010d45d605a8494a2e7155422f51718dd21bd4271516f835615e28b6c7650e6d45ae3878734a2d30e141c382a30df5459e2aa8462a2cb01cc03d81e8a2c71d0c5c251618a3e1cda8afd13b19014576343875ea2b702040f451598e821d0c5c051578c8618f438787330ea61bea8aac035013e01328a9c40f0099454605083630521453e066801ca29b099435544e788e610da270c4e70dd613828a5c7530eae169a2bdcd5b0a5e357a2bbc57b010615da8a4c751069e22f445f881aa28f15743af51458ea221548a1c8c91175196e39e86750846196a8a0c6fd0e42170c89fc8ab10eb22fc43a513d8de244ee34391398aaa1d7a89bc6f90dd606b40d782d8a26b1cf42a184230a7144ce29f8534a26302d405e8186a25f1d8c175912d8a461cca666c0bd029d326e37a86eb0c0217ec137820c9913322464d84f11999322627a84fb191144ae37e862f09fe1c92894c6fd0e121c8a893c48d091e0072892c73f05260c7418a82fca247099c10a51218a7e1cf42b184890a652e265c484f509ee2e2a5c4cb8909fe2ed256ad12115aa13fc582512189ea13dc56c511f83ee087a38fc6fd0e3d) (ReplayFast.packedGroup 6 0x4da612e8e14a4870d2c14042158106020403d87411c7e466421e8e3d06ea130c9218214a6cf130c5b6536585524d8e040807b04194d861f783c49ceb172c1074de5a40e36ba480c08301021d042f286ac884304c46b481a5036206bc903818f005a1d0c6f28d9d1b4e36cc048825926c624049b2824100e2359c3d087a3003e22dc45c87950ee64ccc6d081eb0841240690381af1bca369c12c81a51b3a02449b386f30dce07c416f802d0ea60dc46d18217069624049b44de5834a00f46f28e7501224a646ea4e759bca4d9c90381af0de61b9c0f882df026235a40d281b1031e020c040802d26c2085c7118dd5269e39d49ac5361a6ce063c9b0825924294de604087410e86480411b8dd2a42b00b492c88650fc6080400780052429496601687930f7e49629b5c47123e937966f29367240e06bc37986e703e20b7c51f47fb8ff6081a9b0d367240e06bc37986e703e20b7c0d281b1005a36446ec8e450122010c3c88e75912a4dbc58c4de5826235a40d7821b26c237949b58e469bcb020403a93610522069410d937126ce481c0d786f30dce07c416f81311ad206c40c78083005a4dd49ac88951632379412093789bcb06940d88de526de39dc35f8e749bcb379435f8de6a6f300b40d29371026235a40408083031e06c49b3937526b222540f580530eae1d543a0865326f24a84732537984b24d9c90381af0de61b9c0f882df034a063c016874108e201c458c87a5114e1f7c10485d326de4dde6ee91991bb54dbe3ec87bd031e00b43a180e101ce02942b1815302ae070a9b0c1a526e20d149b0936f26eb4ccc7065373a666374a9b8c0911bbd4dbe12c9367026235a40d8818f010602040169359112a204c1935361a6ce04c46b481a5036206bc0c78083010200b43a18dd901224ccc7029359112a1ef43ec80e1038202949b05367835e4d9c9b6c2b11c81488e0389223038d4dae9998e05010601d404087570eaa1d0414882410d7e39243298e3f254310e4950843ca6cf06940d79207005a1d4c6ce8da7012209649b3837126b6085c1a5892326d3481c0d28d9d035e369c1a581b11b664d8c0c791fca6cf481c1208d67003e06c46d99363035e369c12c81a51b3a02440c7802d26ca01c43d188b90ee61e8445b878b0f2a04c46b48743008607cc210c42102a6055c02c4421a40e06946ce80830e82006c05280b1087a00546c18dad0842059c02d536580a6013c6d0823b1acd4d8e3a0846908da36b48cc8daaa6c3055c0a9535f88d201c29aec46908da4b729adce170562368a9acc25303d6014c3a087a70fc201c410485cb0d221ab48fa8e76a6af1d0c13192d8a6ab02ac0cc805305f60ac409e932926a7494c3e35351a5c22d1a916c01500e248b43b9534f8e821d0c11b8e00a69b0b1442b534b84ca1ab29a4cdcf05f638529a3c43d1c39209e4538826a68b205c41a53438d7e1aa293cd27900e14d063d18070a67f0994362533d804200b40488159008a1ebe3d780c2a58b1d0c96280e1014a054a99dc18f24424a5299cce0105f6385a99bd30106a94cd60ad8d75848235d2999c7410e864c52998d2b303814cbe17d813ca65b00b40458059008a4cae9588798a65302ac070532785f6089a992c53f0912158c29a53238ac6341298fc743263d4c8601c92eaa63f06bc98ec263067d4c6e0298226a633087c98bc7e711614c0e98180709ad34c2440386f30e8635a40d2815102e20b8c153531584be08da989c7410e864ba26b4c807261200f417192070de61b9c0928d6905b1202645f8808a62300b404881930382038492987d6a61f09b419f530d8eae1d4c985c5a70aed1fce17082d88f3b1fcc432879ca613201c1718dbea60f1d5c0c38741145e09046b25301915a2072974c267046d4a4e1f78dc2900f201c949875325c24b9418d81bb25d14bf639092f58ea222ac45f88bc8fcf227c3f35293900e4bf497092e506361d4c94992f506e236dc9038d9d05624bac6e852f5900e4b84972874325ea4c02982c4e90212137a981c8950f4d4c0640392e125ca0bb46df52fd8e82260a97dc75302024bde07e836e8f0f1e1c42752eb84c208326a0d19d0b11215e3a183570675201e4039158903322fc42b4807900e1d045ec82ed0de64bac7144807a5ee1ce43a18345062a0cec6a08e2925260a4c17f88071016232445788191152200c97d82f125f94bfe13c834ea5fb1d0469b52fb8e121c8415c8219069d4be692987eea5ef1d0455151e5900e23248f252f5834a075c0a848ad915e22b2979c7a900e14bc66e092071b4d4bbe06082a6909322fc42452ed81ae0a9a975c2a71ad236fa974c2ed06dd4b9e11b8e04a5c30d149709158a5cb1d043a192e1168d4b8e11b8dbaa5c31d04949831d17b14b7e3a987550d954b7694e8e3ea5b738fc2358e48a5b306bc1a152d78162055296ac60b2281481e0d69206a5a71d0c9684d918e86007c0108d771b224b46058817702a51ebe3d788b90f194b3e6dd86531b8d47ae03a809d23d515ee2bd8d4aa427484c71952cd8ea61d543a0847d0d9e1aa2965c47d0af94ab62368469255935a605892189acb4b2c9668d6502b235a2966c16702b63612965cd871b6e05846b552bf8e864afa179c74305e60bac19d52c9854a351a963cddd032636b295fd2bf06854a5694a8d9b03223672962c0e10156)) (q (ReplayFast.packedGroup 6 0xac458b831b01be10842b081b916321e3c09b81c913691e3e3a18abe840b000406f842101021bcc37387410e861bc46dc8dd1251e06ac16f8def1bf608143ba852f1bea46646f984e9098608dc6f482fb16d91dd63a18b19063a2dc2102c0011ba2020406f928f1bde10846dc8743009237a417d81cf1695012604092b880032c543cb92af036e0244210818f010600b43a082050eea35d43eb87d9114e22543bb878f0f761f7c3d387f90002010c10b81f503e636f47118051015601c400a846906ea4d1a000c091031e00b4000800301c6012410b81f51c4601c426184690d1f4a7470e404989720244041808100f600b402483e90d1e4d3c711825324da130c2e583e51c351a3e00280010122063c0418081005a1d04126828100e2080c357868f0d5239c26bac775012235d43db88b70fea362470f824d04f5362610b8e1e9aeb063c04881c1038e1d4c3a1820505520cec0dd877506e606dc2108d75042e36f471181590b0a363408d8e209aeb063c04881c70ea61d0c10282a9067606ec3ba8373036e10840168d890156038c6ba8e6c9b13372c6ba80e3014e0a946c24d758ac62a2a3bac205055206dc42b8e35084236fc0288091031e00b499993351c061dd4129807108d211b494e8e2c840b06dc0488421031e020c040802d0d2235d46b48dbd266636ec9ac88950fb236fc0e0835702ae08126bac18f0d220244016805101564ca498887bd02ae056c44a82050f4e1f849c083571ae92c563cb8421031e36249c48691162a370470b80ab26224e1e0ad82411aed2c5e2108dc8962b4e240c78d890d22037c37986e705be1e5c0dd8421010602043ab86ef0e822c546b48dbd266609046dd8189040a0a2c3548dcf259e194c8cc92870c0a2cc258ac18f012209640dd8083010200b43a9874100a202ac99493110f7a1eec0ab8895114e08143d3881106e20a2c03883230d520bec09b9387162a1a3458b53899b1210843cb818f005a36e46f7932927121eec6b688a7102208f46f4825526db0bec1914d898376037c21081b926da36e46f7938d02b236241528deca71b10846dc8091031e020401687410e86373417d937ea71310846dc80510f2e02440c7815b03821f6444a879b003e01626e6c0ab00a24cb409e47978e860d143cb82a906764db46e6537b81021d043a181eb25cd4cb63e387c5114e22e43dd87d501c64a860e184b90b0615da6e6c3450e861e5c154833b012206ec210818f005a1d5c6dc8def00a202ac18e8ded1b9a055c0c3813d01b2046c3e387c516ce37e445388b90f761f5407184ed038537362108db903761d5c3a98743138a05640de8d8916ee046c2d34797868a1e5c6fb8205812210840c7808300ea02043ab87550e824cb434882051b7a35a49998dbb04a6485410d82911b9a1afc6e792a1259d08160c78691012200b402893290f7a22543d387e1040a4e02348c091042e093490a4205805a063c99487bd112a1f843db88b70f161e549968091010602043a0937b0d224854021825b000a4e1c10285cb0d591a460488075010200b410d829127121a4412d93870d7e4ccc709538980a202043a08743000a08dc6b8815b00b11a463d38051031e01c43f0808301021d043a182090b961ab49c3869119f22e0409b8a30a70f4ccc70a537b805a063c99487bd112a1fc43f087a700a2024404180810e8207ac12980710412172c3568229044e4d6434882fb036e3922996c091031e00b4996805126521edc3de88b7112a1e2c3d387e126f6085c1209381831e020c0408741269e07ac12980710412498c2e586ad1c4d1e5e0dd84210eae06246fb932d00a21d5c0dd8421031200b40c7932d26521edc45b878b0f7a22543f0937b042e1eec45387c70156055c0408797027e04f42978241269e388c11281b726714dee048818f010602040168741242a010c126825304b600149a782050476172c3568e14a65b0244210818f265a485412682531b7a08ec6dd532d8842085c9bd479782ae0244210818f005a1d043cb88950f7a1f6499480e70386371c25c8583233215dc6e284c31b951e5e0dd80910f224cb43cb537b848236f2996c7e10eae06ec210818901061d04011932d08721144728532d800a4dec10b932ca6f702440c78083010200b43a09215040a096412d85cb1c7e1ab490647978eae10840c4802d0086085c3cb932d848238723cbc0830e82018c21c44218842020c040874126264e1c6f2937b0f2d37960298e0c8f2f1e5c6c8d3131c191e5e99693811bca06bc0c7802d0f2e000c6c880e104aa49523cbd32d270e4e046f281af031e020c040807b005a1d043a1879702a6006c052843d01c21ef444a87a7106201c412a8257041e38fc72485cb0bee49a471e536f84aa092c70b4797a70e06bc0c7802d0f2e4cb49b7807104aa39029b7d3811bca06940d79207031e00b437986e70f4a1e9c45388950f760384053938926de2c649c5c2e305b14e266b592d31b0d4cb60d293708f2f055c0459387270237940d7818f010601ec0168059265a1e643cb83e9114e22e43dd87a301ce01c425c84c304aa095c71e8e490bee0f929c3c1b11cd94e1604180810e82119c2358e5d1cee4e0e2fb86aca7034d94210537f846e37a2210c4211bed4df600f80211ada4b4c6c452ad8e824ab29bdc47108da47d435685f71cb5) (q (ReplayFast.packedGroup 6 0x10840dc8d89a4823692294c02d0ee10ad600082b50a52495c70b47718986038c8c383c88a53000415a808301021d4c3aa87410ee2498c2948e26962b194c5c047978e824e0a009c25505f600440098143084e08b23b8c42100024c4c92582b51c0209540c7802d00e21e9c44a881308420ad46de8001031e020403d93131c020954327c2fb0652191e154820c856b000404180810ea61d543a082b50a5347e435444c5843a0fd4016877089830bec5a5432788d6130215ac0012626495c02483270842492c0c78083005a1d0429482b51b9e379c9a481a7035636d473b80ab23ea01c43d187a51172229c3e2882f028614bc7349199087a397c1ba838309860f0c1f78e56856b00b42108001064e495c98980490a52492c0c780830e8236247068653098201c43d288a7105e0ad46db87971b8e069c8cc843d1b3637141ba838309864a4c1e144c18e824a5c2388b14856b0bec21080012626492c0c7802d00e21e9c44a881326ca0ca2156c2b5055a450a17cc0ab0a5e193c3238143027e15b42b882f90a96131426091429b134c2470682fb22b12c5623781ab1b111a368cc8e648a534c4c9258741040a37646e08e491c0a39140d38da701564dcc10ac18f26ba01c43d288a7105e1d0471f821523320aa471e84c325510c9e0009313010602043a0925f0d52495c02492dd064e0d2c7248e290d66391c00084211b824c4c925818f010201ec016820f041a17ac15482c91c7a369c237925a864f497c00080830e82020435492570ea606ec1b892dd26260124294832700024c4c21093491b9e063c040807b005a083471c82a905920c8c6da8b1510210c9e000936308420004989924b031e00b434680710f4e225440982a9064d14a621080012626492c0c7802d1b823924294868d8e821a345ec52dd80024c4c04187410102497c354925700921d4c0dd837117ba0d2c724933508d611bc96e5335869610846e080012626492c0c7802d0a5301c43d28529114e4d8c6d387bb05524ca292fc7530eaa497c3655273a4e6397c2338e68a5e339140da8da6a5c7056c1a589d6a4bf00043a9875523f149763d08070a3f3240436745299c520b249b14049a6de093c70240019bee4cd47368529010602043a080490d5a172c9bb81a70842063c016874325c600046db80911caa08dc9258dbb03d6482272ac74108d211b492e4001a6ee069c6ef805125c614a404180810e82012435685cb031e00b437786e70e86024400086070c020ee48cc8e55000a07ac11b92bd08d2491a72ad20908d23982000c09100a24b8c000852901061d0404080490d521abc0c7802d1caa4bc492f8071069647e414052f1810602043a086ad0e8611a42368e25069635d40f582372579389671285e31c354b8e10b821b24bf012470f8e55a68639ba000c529010602043a080490d5a172c9bb81a703664cd4000818f005a4bc46ec937b1c8a0144048935d2412085c10d8e172686391a294d377036614a412c8e408a534ddc0d98def04aa093c6f493331bd501269bb81b300920806100825b04ba37ba100cdff04b23922024ce7127024ddc0d9933508421d041008dfb1c8a372c0248e1105f614a4235846f1b13497c7324529809238440f584211b9601440c78083005a1d0403887a30f4a22e445387ed105e08b43298e65233210f472e83750706174c9b08e5484034e049bb81a70366063c016875308e24e441b8852925c6014403887a5114e20bc9c482011ba237bc6fa8d891bd54b9e1a58bc4840302049738201042e4d3a973c7530366069c1b880810e821d0c9bd8237269e374c7058d89869614bc5e2420188e2063c016805100e21e9445387df0ea606cc0d3837104020aa497393931b1237742978774a5cf02043a0874325cd4e4e6c4834b27261dd26c4c05108e22f146c493938a5e3872971c42101021d043a192e28a531d4c9bb81b3034e4e441b884710842063c02985291b7237046db8dbd03d6085c1a58d88a72311c49c08421031e020c0168741272235a4999924b1b764b3c0388653233210f43d292871b8a0dd41c188a71b8620bc9b053918a524dd29c7ce0b0a5e33ca9c4c083010200b43a08743083e10f41ba8383046e381c6f4938d257914a62389381031e00b402880710f4e22544099377034e06cc37786e70e8214a48cc860527114e362e99360a7134ddc0d381b308e2063c016805100e21e9c44a88130a521d0c72082fb16fe4a74296c5d31bed14a60c7874126f214a49b98e3e8a531ce43a0874305f60c945b8832917020d24297852d0a5219443248df51a860acc1559142a6f31d043a193791bb14e069bb81a726e14de66ee82fb0ca614bc5b75209a412080a9bbc0011b5d4dce29793478ca633e29a1c08301021d049a15335800206d46d7518f831e463a94bc74108d611bc9bb4b17962e081a8c7c7df114e20441934dd585f62afa6c4c25b005a024c03887a10f4a22dc45387f50fbe0a04101868b252d35d6126808301021d0435686a90b961abc1018b17a31e0a02102c1ab036e3762000c20500023902451c0dd09691e3e45f88a30dc9000600080df01024a3c6ef4205840a000406f84210de61b9c18d82df0f1e1e5c7368051056209640c7802d03564ca43de88950fc21fc49bc82171baa4dcc0f59326962b229c3dd93288f2f372c0d58db68f1f) (ReplayFast.packedGroup 6 0xaa42bb8583038e193432a86490ca2194c71f8d43055919569708e408c9b0aa439c8d451c92362497086550c9a0ab2703c2411acd36de21080012626492c0c7802d00e21e9445387bb0f4222dc3e98205056a381495e824124bd363e10282b50002020c04087971af3376c0ad82411af1168e102842100024c4c925818f005a1d0c10a868d1b1e06e4703920d04ae01c43d087a5116e229c3e987bb0b4636dc6d991591bc536de2d180012626081410a84211b1e06e4703920d04ae1a34925818f0e8214bc6db91991bba486c6d64db7840a108400093132496063c6ed921b1b55168e21080012626492c102868d031e00b410a8d8f0372381c906825700e21e8c45c87ed0e8204dc2d18db71cb9168e21080012626492c15a82050d1a063c01682151b1e06e4703920d04ae01c43d288a70f761d0429785a3233237740ad91f3848235ea2d1c135026e063c3ab87530e8636ac9a485630b462dda703c2b5000210840dc9241040a020c04087971c55363e00082050d1a4c4c10a84212496063c01681b305920bec12a80711b1e1e8c45c87c50fda4d82346c08301021d042b8936b1cba4e143464d8f80024c4c102821503660b2412a82fb0842492c0c7802d0e8201c43d187a7117222543f688131202363c72e8e771b6f46647328da98ca608aa6c7c2c904aa0bec3a0852f1b120c946c78ddb23324de26c7c7570ea61d0c0ac81bd16ee168408781031b1d36263a091f2920308140008083010215c63cb8e5a85931d0471e8e45233214bc71f4215a57a14bc708420588420004989924b031e00b41648901040a373c6dd936504ae01c2102cd89042a1d0c5b88d89042a49842b8818f005a36dc6d481b7040a37346d34da99b12498448082c908420004989924b031e00b40dc920d1b5201c412b8e07247b02ac6d04da99b6e36246d44db79b12498448082c9026a4d0c0db8e0726d13626930857105920ee400093130dce1d0437881bb035206ac6db8e051c924dec6d384e9098638fc329852f1981085610a92610ae22404164842100024c4c925818f005a48f46c4807125e20ee437386f109d206e49bb920c9b1349842b882b508420004989924b031e1e8c45c87c5027e02ac6c48da6a47b0854930857112020b2421080012626492c0c7802d027648f40388e0725e306dc950ce0504ae3922703c001262610840c78083005a1d040dc920d04ae368470884c30a5e4d2470587bd087a22541ba838310620f0c1f78e06a47b15c40c787a10f4a22dc45387d30f7636a42b081b7040a375e97892a1269136a63d288a70f761e8445b87d324c20ad40008421031e00b43a181b92482375c6d49159838248f49944da9a4c224040008083010201ec3a08db30a5e36b421e9159070636a2930c57112020b2421080012626492c0c7802d01be06cc9788e051c92095c03887a3117220e49bd92611c7d4dee21080012626492c480818f005a15c41648e491c0a095c0388083010201ec3a0843d22b20e0c71d42158ae20b241dc842100024c4c925802d0dce1d04378813702664dec0dd81a7035206ac6db8da709d2381472484c304ae33043298214a6f74d0c0db82c9268648340d983b900024c4c37386f109d24da49bbc2571b4238449b9c4c319894da69a181b3056a0004920890108424c4c925818f005a01c43d288a70f7636949a484c31c694d0e2b882b5270e37622b8c90105920ad421080012626492c0c7807b005a0c6c8fc80710f461e9c45c88950f8a218c9b29343034e06ac2b8937326ee04f405480ab26d2360a9bbc00126260bec70645718e862dc417d8da11c22130c2b8537388420004989924b1202063c01682c923f201c49b287a7112a204c15a807b026e4c4c8fc92eb05520ca29b4c6f30dce4bac15282d8a6cb240416480010842020c040807b0e824cd421e91590706370a9a1c001262638349a1842100024c4c9258901031e00b416491f900e21e8c45c87ed0f8a0bec9b0c13d26bb003c113534f9ba605646c55343a6860ad29a4c02d01c535fe04180750e8210e40328d7b0a5e35fa9a1c00106361084040807b0de61b9c120820d1aca0a9407782d8a66b0004989842125bb35a4967d2cf1b9d10be329842ea527108400093131b76063c0169292a4bf00049898dd3084236ec0c7802d0eae35c40c4815b24be3844949c1b51b424ca46e69263863a070292fc52f143547e612a9368a2b31e94453882f06ea00b41f78e7507892406164852988de39c2164c2b501061d5c3aa87410592119c7308439087a0e0c1208462859300044808e6f0a52020c3a080810d5a172c2108001262600b41fa82c922b247e41e483c509860dd41bd843d1b5a069c6ee51f9a496063c41788a70f4a01c412a8e0ca2b345648fac1ab1cd945661648dde9c2f12e46dfc0ab01c50b261648529056a10840009313031e00b47368e0d1b9206d417d8daf1b9a056c3b8c2411af90b260dd8001084214a418d82b500f615840dc8e3305924baa294c2b5000210842948dc1248236fa294c001120239bc041874101021ab42e5818f005a0fd42948db71c2e37640d38da701561dc270bc2b5000249040d48dd69b6f081472281a91bc514a629481b71c8114a615a80010a5239149208e348a530fd4041874101021ab42e5818f1c8206cc6db80ab0a5136de0dd82b50002)))) (q (q (ReplayFast.packedGroup 6 0x193601c8e74808302249b5802d0dde1b9c3a18b7f0bf6292c0208b51079218cc2b1829103ca2dda192c25526d600b403887a7112a204c32683250ea61d543a186cb1c3e2e0c13c8a4a8c9b4dac01680710f4e2254409832986520aa4990442d80f20a42164c6b1084204d46a28d770592024c72082631c3d0b2609a84210d6235146bb87ab0e82021421e838306ea09248cc936b033a014401680710f4a229c41782c904c6193421685d3255d0b2609a87ab005a0b246f7938d1c7535de3a086e723321bbc302874305f64a74738852d16fd35166a28d771b1302440498e411c3e35e69158dde8c9b38f46f9864d1c3535de09a936b00a206743588d450f56095c01680710f4a229c3ef87410842466472d8257000200b43a18df71c8207ac2e98343055208226a2c1350dce1d0421091990dde1814358874305f639c46a28b7e9ae70e0c04d84629a8b37dc69fc5d31cb51eae9068e488d6336443d580850492383412f86b11203024c70f46b1826a1b9c3a0842123321bbc302843d070610e49b5819d00a200b403887a1116e1e2c44b87570ea61d543a0874308c61b2c03186b1026e2e045bf868b17051ac63a086b0912f00b46ff8e5f1c4e395c10b802307de011a3d5c7410e861ea611b8e0c8ef3007c02e46b1946628c4346c68b1459193e03887a910ca225c3d288a70fbe4824103869503de0acc35891428c9b085c91f44c58126119c2624135826a39b2216c02d08da1de421646498126022c6b9442d805a20bc3ef83c507de37c470c81eb042e080a09ac42d04de099412480850a5e0674028802d0e8239848cc843d070637dc70f8e5b1ca2085c049846d00460fbc09a80708adb07ac10b9208885f0fbc728442d80021d5c3aa8741084211dc21c843d00320e0c043806108c510862978e6085f309c472042b58e861d0410242ad84d63832116c7410e86382c102c26b046d04d63d292b1008d00062108dc9026a1d0c0008b70800f12e40714001800e06a43d58d91000104d609a929d1cc2001c29791f4828339dc2618db4826b1bc400381ab0dce069c1dc84e9035200049898e0d1b5e390417d8e6d0e864d9a003d3710002108404180810e8208140038dc523321e5c99a4007840a108400093132496063c0418081005a04d400381a7035206ac116868d00e21e8c3d388b9112a1f143f6883910c60ad43cb82ad027e050491e42ad8e820ad48cc82f9055a10bc055814305f64d1c71f42ad9b6a0ab472442f98e721d0469f8e05257a36847088e150156050c67c831705f10ad66d58e091c7a0ab605582fb0285001e09a820508420004989924b031e020c040802d0e821d0c00381b7036a08b421682b50c92466415681410f8a22e43d1890100e1050609f814101560bec6d342ad8102020c0008205036e08b421093132496063c01682ad0c9a01c215ac42d000e06dc09a82050e821d0c2b682b50c9e4664480c65125b5193e94e9272856b15b42168081010600041028007036e08b40da8135056a1084989924b031e00b43a080710f4622e43e287ed1072193c6bc9199085e02ac0a187ab85f63902217cda71b5a004c217456d885a02040418001040a001c0db822d26260ab46db442d8102020c00080070f2e363c324400780024c4c00389010102020c102822d241a095c15a92411c05001e4808001056a0814346813508424c4c925818f005a01c421692410366483421080012626492c0c7802d00e21e8c45c8839026a1d042b687ab2332001c00880ab085e36b2003c7ab0ada1d048cc842100024c4c925818f005a01c43d288a70f761e8c45c88390f4222dc3c581351b4a4d2425c8007085e38b2003c08300f600b41ba800707be0fa402247ab840a38aa2b6c0012626380a216c7a7112a218c3d188b910721fb43e2924b031e1d040dc842d028204fc0088e0d05f638f47249199085e38fa216c18f00ea1d040ab856d0c9e195471e8dd92332056c71f8d770ca610b421f80648cab1d0c328c2fb16e1193e72482fb26ba050a2b6cdd3269e38442b681bd25f62f1209dc7ab00e104d6102842100024c4c925818f0106020403d802d026a06a40d582c9045a1a3403887a7112a204c09d45a385f61d043a18b14864f36cc2978dac82774c4c3278214826b0814000818f010602043a085a3036e06d409a822d0276194432491990f2e4b6c17d8d430caa0c9a6a1cdb508d636b232ac02d1b9919260da81b7040a108400093132496063c0168ddb1b561924055932c8ca34c4c7048797055908b6116825504ae38f43cb8e48845b4c4c7028e090f2e47e209dc1350b4606d40db820508420004989924b031e020c040802d0e8201c43d188b90f8a1fb432491990f2e193409d813d001e02ac116924d1b6904ee2d181350c9a1e9445387bb0f4222dc3e981b70ac2063c09d82fb1bae3762326c7a5114e1eec3d088b70fa606dc00093131c0a4a4c6e946499b56382471e80ab265d04d609a8d8f0c920c9e1938de68c93081415a815b1ce211ac94e91f2855b4af42358e14826b168c0db80012626363c09a91f9254104d62d181b71b1e04dc10282b508420004989924b031e00b43a080710f421e8c3d288b71172229c3e987ed0f7636dc6bc9199026a379c6d48ddc826b04d42a281b5036e081415a818f005a1ce40ae815b1c0e4d2499484b90912) (q (ReplayFast.packedGroup 6 0xee437786051bee174c93b4281864a225c3a088350ffa119c14083ef1cc210f41c18e508503225c19280410002160425c822d05f220d4000802d0e821d0c35486ad0d5e172c7208df71c3e381c19f8217078e0d1414048359bee093470f47fd864a010400088970b0212e4116802d0e821d0c7208271067e1aa435683450d5e172c7038df71c3e0f2c10b8281906a0a0440b87fc864b08b419283b9112e08b40208051005a14a43d5846f1b7e14b441788a70f4a01c40c88e171af2376270bd22b1c8114b62968e0786ea0dec7308df18e8210f26dfc25b1bed14b623780010b0212e4016852d0795225e0208897045a010423e87ab08f21bbc3738e411b7e387c92b8df70c0a174c6ebc217154136fe00080850e8608b47208d45867e0d5c719453184a2096c6f5442fa666382a116c041000208b404480930116387c35882fb085e225c480929d0a6134ee1588b4d8ca62aea298c8970636158437986e70e821d0c72d8e61250a37346fb803b05be0ac42988abb0ca639c244bc4791cb510be020822d0122022c6be80931c3e1ac417d8089000200f437786e70e821d0c1dc842f0afa240429488971ce2181421c8ddf1bee11442ca85d3122a10545a6490180720984043442f808211d42174897877214a4164ce611ce2194c16446b19afa08ec70645298dde1b9c3a086b0885f08b4045809300821d043a183471cc2387c6be823b1c1a0bec58a42c987721bbc37387410e860b246fb422d8a524a742178041000214a423a857d045a1d4c3aa874108de39c4480826f112e3512480c74108ea10f41c18375003200042988900922b0fcc1f78e52920301440168df71c3e39440f5821700460fbc023878b116e1dbc00a80a90156365c6d781011c6510be02080010a5211d42c084b90e8210f41c18375045a09540cd8051005a01c43d288a7105e10bc94e48978e8210f41c1801908721d5413080870136459a217c02d085e0f0a294c5291cc11e5e13787968ae30ac455f4529808208b4294890108ca0bec2358425112e39c41378570912f1d043a18915000211942be831b0de61b9c69d853124e6225c6ff926505620b7c55d4d3b8636000437986e70ea61d043a18e5b24ca0b7c9708b4703ca0dc2327c34b168d14c637786e70e82099435486ad0c9a14c2294c22d04aa066c0208051000200b403887a5114e1eec2948d3b0b46396493284790c9e36b269dc529045a0954028819b005a01c43d288a70f7601042958dbf1a761d0413786ad1bae17949664dbf800214ac2c084b9005a36fc44b4dd784c215c269dc041000214ac2c084b9045a0954028819b005a01c43d288a70f76158469d84211b9b4a146d74db7805a172c90482170436389244bce5f24ca36d2210c19b00a21082295c47908fa397a294c22d0a52168c730452980821d4c3aa87410a5614a444b8e6908fa36a61378d458d521ab42f286ce912f225c1378e708a5314ac11682fb0e8614a46fa8e1d042e292a294c22d04aa01440cd802d00e21e94453882f0f4622e43f687c50f4222dc3fa822506360104000874100260d1c29485810afa09cc25c83c307960fcc2e586a50d5e37dc70f8e6b042e16549218dde8a5714ac1308e61112f08b412a8051033600b403887a5114e20bc3d188b90fda1f1402080130a5114ae1dc80410dde1b9c3a0852b1cd211f4358c2650d521ab4298c6bf0c0114ae116825500a2066c01680710f4a229c41787a311721fb43e28041002614a41328e708a5300040168741068e160425c83cb0b961ab4738434788fa39c2116c19b0082014411683471c1a0ad4294929c868f000423a858109721d0421e838306ea466418d802d0e86383498982b5046e080412f80710f421e9445b88a70f1620bc44b8e5b005a0f0c1e583ef0ba637c2116c22d068e11ac73043479b2208b412e8051033600b403887a5114e1eec02080011c1a4ccc6a28d3b068e396493284790d6236b21a3c04103360974028802d00e21e9445387bb1a7614c429583469a7700040168df324ca11e46cf864f9c2e16021a3c25d005a01c43d288a70fbe1eec3d088b70fea0c6c00086f30dce1ce495c80850b0212e472d926505be36a410b827b04fa0d1c970868b2412081c0f682b11a76193a6d4c02d26b6039c6d14d4584ba01440cd802d00e21e9445387df0f4222dc3c583b91a8a37d49468e1d042e080c00280429a8b01446fb837b005a01c43d288a7105e00043a087430ba60f2c25c8581010a08da326c7570ea611e42c0864d0af908b6020822d1ce11ac62c080ab056212e4954422d9b22000423e819b0d620ab41168d4524ca20446f48e011b42363e10b8d77856248526a2ce5b1203119c73042ad849e09646f5422d80021ac40cd8051005a01c43d288a7105e08b4156847d0b0212e40cd805124ca20446f484211b4120463a987550e8209ac35486ad0bc61b3a156c7410e860814704422d800211f42c084b9005a1d04116837b0796172c15686ac8d6311f42c0857d0eae1bbc37387530e82099435486ad0d7e180401d864d899e169c0508086884302ac15892a88083010473642c98c0a04d62e98b7c80831ac409a842105920104194d2571c810c9672092411c6501060ce805105f6010413089010649010612a874123320c9404880931c3e396c6ef864d008220bc45388110651) (ReplayFast.packedGroup 6 0x36fc2968465005a0ab46ec805300e21e8445b878b041314b46fb8d972522387a072ce41084e00043ab87550e8214c4072931304c21ac43d48439087a35cc48040e58a62010400087410e860aac0729199087a371400d815481cb0aac21382010a6201046b48001005a1bcc373874323e6481c91081550d620b7c0ab801700360294058825f1056160425c8833162e194c6fa8e591b5a36540f584cf0562008473180e50f6e1ef445b88950f5a1f8406282090936172c2e78e4b07c210047334b17a40e382c6d0819f104920ce0008581005a36d46cc8e151bfe397c0cf82b1004207ac2678e751ce61edc3de88b7112a1eb43f080c50412480424d85cb0436395c1f084011cf120ae12f8743000205540529207008235a40168dbf090e209495e8df51b5a07ac15880e10f7a225414287e1166e1a2c10448258e8600040aa80a5240e01046b4802d00aa11ac3298de91b420ac407087bd112a1e9c03880910116374c91c8d70890f01046df8743000205540529207005a385473b8e7500a64dac3de88950f4e2c5c03842b38d162a9a155c427040214c40208001005a1d043a18e170b0212e491e841f087210f421f801b06ea0e0c8f48dc31b9e36e4943802307de11bc1e5882b105a20cc45b88b910ca20943b987e3074a0e8c98a80411ad219cc2d68d3d005a1ce49258dbb03d649b495b801504360acc1558487241548f629880011c2e16042be83b9084e1b9c37891f3240e485628784e4a3e74ccc3d44e178dce109c37783b90c0a08042988041000200b43a08dbf1c2e107c21e801b06ea0e0c8f48dc31b9e4a1c1f7846f078a260441788a70f4a14b40384e178dce109c37783b90c0a080429880411ad2000437986f124e647d490386b105be13a412f8e1700a638ec329928d1cca47cc6d64e3b8e8600040aa80a5240e01046df8db5028237fc15892a9162f02440458e3a8d631d5c3a186b08f53010496e4531884e01046b48741068e36fc3d4931323f2485458b8e0d0ca614c290ac07f262647d4903874300020554052834708ca4bac154852d1cda36bc70684c300a64aa28fac0411b911ea602083471b7e021421380010e821d0c10091f51b92481c0aa80a5046e4a6c2969158868f02140208d690e821d0c1a384751cc2194c3d451f58dce109c37783b90c0a01043788e711b9237dc73685d3240e36bc27491f38986336a70bc6e70dde0ee43028e2b1c2d456623280411ad200b46ec805300e21e9445387bb1cea194c6fa8e511b5939d60168db51ca237fa6ecc465010a00b46ec8de91b420154158807124a24ad272ec19f1b6a36b4729c6531b41394615880e09c77379c91c8d809c5738542e98de89c2f37a46d082b11661109e7208265008200043ab87431c56109c02086e70de211f423d8e171b92225c9038e511b5d385e020847d1b7e11ec232807f0a5a0994000802d0e86385c6e2805304aa481c0aa80711b5602943d288a70f76038471d82b11be5394627493729c9309646f444279c8214b4132804100021d5c3a184271c573724358d22102aa005c0588e2b010d14b602080010122022c6ef8d7d24723722213c04108fa36fc23d846500fe1ac412a8053000200b43a180710f4a229c3dd84271c76372444b920702aa14b46d74e3b8082000401687431b8a481c0aa8dab014a038415492ea8a5b029441a44278d62014c12a804108fa36fc232802d00e21e8c45c877308f611dc2138df70a5a3982213c053008235a4000802d0e8637146f98e5902aa07ac21380a5016200540108d928d6336443584e2b813602840c64e198786381e917878a8d63099400087410d6214a4354803b05011ac63588265008211dc23e847b1c0e385c6ec8dbf04b214b2358c08b0d6114b602a846504ca010401680710f4a229c4178dc9112e14b490392691b5d385e3a08743046e3822703c7410e864dfa6ecc7410e8608dc7054dbf833e068c6d992071b9533c66f787ab0dde1b9c3a086051c7a174c6784da99c3a11a47114d7986962d0232ac775178914c672d91991cc1010602085310caa35e454546559c8219546c88df70a62010410b8a8a8a6314c470f4d8985f60ac45594d79842e4aba6a2ce230986368a58bce7108f6396a44bc47d1cd919463a18e410ca2383241cc74316e120d626180e28ffb066c0ce8e448cab010432a45318a621d0c13180011a891fee3fd80708a633904020874316e20bec9ba452d8e82172c2e886a70d7e39ba192c8b910710a061468086845b37a411d8d6c808308b46c4804124ae20d2020c28100821584192852d0a62014400087411bee387c72d8dcd042e46640cc8e6108d648fc95d8e0c8a6314b40208001112e14c2296c3250d120a0411687411c7a14b48cc92da864b0a040208001112e15f42c0822d0f561ff441a8df71c3e09341924835845a39023fec7570ea614a470b84cf0b4d14b6100852c8a6315f42c087570de61b9c3a9874304c648ac19f83430b4e0d5c26882da8a5b0a040208001112e160425c822d00a200b471e92651b4e02ac0cc832980e249440714325800200b43a987550e821d0c138833f06861aa4356834505521abc36785cb0c0e178c7128df3042e2c5a140c22d06520a0217cc7530eaa1d046d44281864a225c116804100a200b414087ab08de14b4298882f114e1e9403881390dce))) (q (ReplayFast.packedGroup 6 0x82412a82531bdd08267248e04840338b4072c52f1c690006909800080db22543d9404788fa14a2020d31f26ae0d5c16d400788fa0be2000ce4101ca01043a080072332011c9898049000236fc23a8647240e3722000c7412332396c3a08001005a1d0c03691f502aa14c400d80a5087a119423a82011bca01c2100c02d0f4a229c3dd8daf106a39b2036d20723e9011e3a08007233203940208001005a0804034806d1b7e11d42c08df10c8e12e41ba8383240e13446e18dbd1b8a36e448a8023042e3864023420181ca0ab43a080072332107c02082010d1e37146f98093240e1f82100c0070e82466400086f30dce1d0c37891f5240e055416f801b087a11d46d78df71cda13a4158814189862c32003c0411ad208240a093130f52481c72e8e610412050498987a90e8600040aa80b1014a006c0728531240e01046b484cf23f2001c01680550402121c0384201808235a4989852d007200b43d087a5116e229c3c587bb0402194c7048d8b256a0084154804501c60fa425c820d010a0f7a100c7a5114e1eec3d088b70f1600e40168d991cbe0084021804501c608741f484b91cf217ac1f14141800e08240728041000208040a0920724420aac0cf81951b7e36ac6ce847925550aae0728209000e08040a08531240e0aac324868e8557082410080e5000e050490385310e8600040aa80a5084e1bcc37382df05560d1c243c46b1ce10d1e02a874300020554052922102ae14c4903802d00e21e843d288b7114e1e543dd8e75068e121c9be8059047a35b2243c055005a01c43d288a70fbe1e8445b87f50f2a01046b4821704fa47f434587752412081c21180050562017411e8d66868f00b46d18e511bd50aae3a1800102aa02c4052801b002e48840ab9207104a20cc2434141808200046e78dbd1b8e37146dc805508d605040cf8dbf24ca366a0a0c217012601046b4802d00e21e8445b878b0282366c15887fb0d164a220a0c217012601040a080af252236120a0c03b008200b40218023003a0e046e14007841203940208d6905564c4c3d492070a6239743d491f9077249cc0a08e610e8600040aa80a5240e47e40208d69005a015429680710f4a229c3dd8347000e160226cc34b038105063d48743000205540529207077249cc0208d69005a136402a80710f4a229c3dd852d0ada194c0a080e28adb00b441a8e108a5b394c6da44d9805a382c6d68e6500a6130c19444cf9c3a38043298e2685570ee410480e500820aac90384cf1b7e0d1c32344cf81ca082410082ab0e8600040aa80a50dce481c29883b90de2109c26282090402039415592070a621d0c0008155014a109c1dc9273005a14b403887a5114e1eec2b6820901ca080415592070a5a1d0c0008155014a14c41dc927309b2133a296c6f10dce0ee427486ef0c0a01547348dad1cca4a34261895689b3085c1dc86e70dde18140168e3b23fa174c93b831d0ff5133e70e935b1b46351402a92a8884f1d043a18085046e4562155c3b90dce1bbc30280411b9e36e42e980411bae36f2104c0e505560be421380010412067c0d18dcc84130394155842709b2481c000874302aa02c4052802d0a5a160425c84cf1b3e038c3db88b70f160822267c2ab000214b42c0857d01ca109c26c92070a62204413582ad0eae1d4c3aa8e1f042e28dc26785a72472091a104c0e5041114b607282ab084e136490380010a621d0c0aa8017102209ac00d82ad005a14b46f58de91be64df46fd805310564ab42f180711bfa1e8410e921e8a5b0394155842709b2481c00085310e86055400b881104d6029400d82ad0a5a085c3588a3710561f8c6bb8dac90571d0441586a4946f35dc6d5482b8dce1d4c3aa86f107c20f9c27184050d9d1f8e0f58053005a172c6db926d08d21f8c6d9886505624962296c0e51c3a386c9ad8da31b520154954852d09720f9a408c2ad0ea61d543a086ad0d521b3c30385e31c4a37cc32387e19b1e36aa358cd771b4114b67008da903d636da26cc2ad008200046de8dc71b8a36e404982170a5a160426c8d9b033e35da296c0411b8a20446dd81eb00aa36f410b8093005a1d046df8dcb1caa36dc35286af2511109e15580e505f20aac1dc91f5240e191c07285310de61b9c15682df084e09ac2968e1d0c9337d46c78dac8c8f010400086e70de2067c0ca8dbf1b3a16042be85958b2a1392298c0010122024c93386488a5b0dec2338055055a1d0c0008155014a481c01680710f421e8c3d288b71172229c3c587730f761f7c29685310adb367c95280e28a631d0c000815501620294903802d03d600540108d8d1b06085c15892008a5b1d0c0008155016238046c592911bd1109e3a1800102aa005c90383b90dce1d0437886ad010e08dc2e58089084e13162c092150af9109e15683b900821b9c3788dbf09d2109c70e8df51b5a399410b84c3056228da213c02d00aa119c7068df70ada387a155c0e50082000401687410e8601fc042846508fa11ec2968dbf23ea481c0aa80a5016208dc02482ab1c3639646d58d9300aa01c43d087a5116e229c3c587bb252203843238df2855703943a180850e8208dc024804108fa36fc03f82ab041e172c2f2842680934dbc0248e00884f39bc7068e611c3e014c26242ab8e8602143a0800101ca47d40aa823701620294903804108fa) (q (ReplayFast.packedGroup 6 0x1d4c0238371040e09cc21782270c9200d40dc8097010e11e470682fb059106e602382070ea60dc4217875703121dd411386f30dce06e417d847905930b2472d47759ba64b8c6b8464f82b6275a324c0010e821d0c6b18d511a9a194c17d864e844f011c70682ad044e14c46fd442f8e821d0c26793391701081e15a80470de61b9c21782071bea382c3ba81a705be19246d647759c1607ac0188e1d0002356c3a0808301021aa4356807500f637741a580951aea1ea410c8e66840f1d04217808301021aa4356807500f6011c37986e70ea61d543d981a703560b7c10387ab0fbd081e0d581a70b9601d403d82ad000235447008de91c2236843d480310a5e0ac47098775231e086410347b38e8210bc04180810d521ab403a807b008e1bcc37387530eaa0dc43d981b505be383417d87ab00021d0c6a78d531a9a35241a582b115551ece3a9804706e21d542b887ab8d9e1ea6319804c885f011c000842f1ab61ac408e8e2c8d63382c17d8e1d0ea60dc46ee834b0e862d2a347c753023a0db20e2c1c513a627343ec8425260519463d380708c9b1bcc3738e230c8f14bc323865502160b7a2b8c0010e8635446a98d4d0af60bec6bc442f868e15c4217811d1bd910be2b88de905f6011c6f587570ea61d0c1b88dd106962d04297842f1bf515c61a38571023a38ca323c6f30dce1d4c16b836d0ca915c602382ad0eae1d4c113842f88fa0c9e2be85810a1e169a113c0310336014470682fb03d60aac3d188b90fda089a155ce1f1bbe39b404a935e837315f42c085a709a20b7c1934047808e37220a0c07500f61d5c3aa8646826b355c08e8e28808f390437986e7008e37d409a82df1b5a0ac42b8842e826b011c00087a91ab5011e99980470de61b9c15582df0372050409a44c58ca64d42116c03126a90506262807500f61d043a181411c1a0bec58a86ef0dce17f43a987550d8a1d5c3a18dff1b6a39e41588ab9045a2af422c861308062ab20dcc1b91cc1192615885718e8637520dcd3330de61b9c15582df008e04d40dc8e0d05f615c46fb46478c9201922b8c1ab0102020c3a086ad00ea01ec00087570ea615c41588d491b4a013409183d7261515c63ab8755045a11641a3840322a915b629085a6864f1d5c3aa845f1c1a0bec1168daf042b0ac46fb41b98de61b9c15582df026a0ee4023808300f600043ab87550de206e42b686550af6085419382fb045a11642018381023e138c1ef456d81061d04040842785161aa2155d333008e383417d8427036a1ac2116c7410e862aec5598423155d04d602380830a5204d471f87ab045a194c9998e04845b1b9c6f780830a521eac71e85d30002355c37786050eae1d043a18cf116fa14bc09b8e45145638a40d58139822e061a09ace61008e020c29486e70dde181437982ab05be04e402b823b1ce215b409a85a3045904d6158813505f636822b6c7410e8615b4295c2fb169913160008d5105f6193209cc6e70dde18147388df70eaa1d5c22f87e11a7e04e2155c047010614a40da87b326660aac70841418812013209cc74116262cb42118aec808f4ccc02340e9a4f20172023c6ef0dce1d043a180e9008e1a3c0cd81990ffa38fc6f78e050f56369c93286530c0a38f467885d302722df2023c1411b82067c6df80471b3505060cd81990ffa369c023d265008d03a6925864702821a3c70684c51c821bcc37382df0e860bec0748df50ae236b2074c6f30dce0b7c10483b90fc603a2193c52f064e0ac46fd40e985f61d043a188ff15662aec297852d0ca602ac6ff8e770a5607ac2c084b901d21ef444a87f1044d131670681410d1e1b9c32380010de213146ab8e3f0f56194c678852f1c8a38a4091811d09ca4c32262c6e702821bbc3028e0d0d1e1bcc32382df0e860bec2628df51b5a39a494682b11571131670681410d1e1bcc373864705be1ecc32886e70de2131209ac7410e860ac46d58db50a5a04d2328c2fb0e821d0c3288b6f1566194c3f08dfe8ca30bec32686510fc71f842d18dfe8fc30ac46d7465180f201fc37386ef0c0a1d5c3aa87410e862aec55c8653084637fc72f8aaf0ba211648a98e788c9b00043a087431a9e352469d8d628c931164201804c8adb1bbc3738e090c0a38ac59841418de61b9c32382df000209942b68dc11a9600d404f87b71b72366c15886e70de2011c6e284e90282372a2b6c2650c8e19442b6803b08f6193413286490fbd15b6720856d0a511f7e37986e705be00043a18d4f1a92355c2bd8d888ca3099437986e705be00046a88e051c1637a46d08035013e0ac432887b788f6021a328cda10dce1bc40238e0909d23844261852f1605191e32386510d1d1ece17d87410e862c542988e768d1f4b3c98446519c1a191c34786510f53042c71646518dce191c3778e0d0d1e194493286050ac21d043a187a91bde38f43d585d30ca633c45be813724ea28aa3d4c0df05f60b246e646519cc2194472285a31ced194629786508d1f000437786e70e821d0c6a78d571ab6358c17d865316de15ec9328605026a3562323cdc91c1a191c34785288d6300046af810b1c691a3e9328265006e000434786490af51a3e1328037000220e417d8d570c93027c04346479c1a39042b6ce61112e14c617d84278a5e20e21a3c0011ab90aae37786e71c121814715938e8413) (ReplayFast.packedGroup 6 0x39043a9800706e2001490380010eae1b9c37880491ab638746ee8dad022e02541a581231cc601c40d88e650b42138c25e8585176901c673192071b5a3654053802f1bba4b1c910815703821f5c45387bb01c612e425e930d1cc9012600382ad262601243a98371000a01c408b8123084200bc0cf8487010206c426782151b0e37846f180a7097a14c210ac6e7240e1bc427187530eae16840cf8215012a0d2c26244cf88d24e12262c02f00aa1d0c262815302ae489210ace21042a388a262c02f0072029410682a9098a0382243c005000e1d4c1b89313009201c4210819f005e1d5c3a1922102aa06340528097090e133c2968531898a038a296cde1097212f49868de2890f00e4232808704de121a267c0052442055c0039313009210840cf802f00aa133c04a834b2449133e0038e1e898b1ef444a87a70ae1108602a8007262601243a98371000a481c6ce8da30696131426784671a8610846d544c5a6261d04019891d1b561084296407180aa481c0008d53253235246a6802f033e0d2c2628d47014e14c40d88d5f08d201c43d087a5116e229c3e987bb038e038407182a90ac61952298c001240e352401780552442055c0e087d70fb2229c44a87bb0f4e038c03884b908ca11a42c08d5e898b1d549698246855b39047308005000e481c37986e705be1d4c1b886550262201c21284c5022e048c9038047055a0154267819f0ae21e9445387bb0b4606c432381570a62029c6cb4647833e481c023874302a64b1405282b101c637e425e8dfa8b47481c0238743244205540ab80a50a6115c602a80711c3e02546ef4531833e1e843d288b7114e1f4c3dd80e1056237ac6e892a709b1133e9038d9d1b46065404a834b00e21e8445b87d3038e07046d8858502ae36cc0d89220898b19540988807084a01541569207008e00046a78d5325323524158819f00e21e9445387bb259210be05380e0800f001c01c8005240e1bcc373842f05b24baa217c00700720b8c97542158b0a12f4668413580360ed2003c005000e481c37986e705be000409a81a5244205c491c8131100e481c3798215054d07160e286548027004c6d242c98002355210ac363023a195400087570eaa353c6ad8d490562108c22f8af0800f001c720420184021952104ce030ca638e2003c7410e864c540034201884636940098af0838b108c5784013856237b2003c005240e1bcc37382df041238340298131100e1d4c009836f048238b43238655008e10942118da5033e001c00180e91af9004e1a38131100e481c3ab8743022e0bb432a8241031a054c0528e61008e10940094047805e00c46cf40138c8e1d5c0c6933b1b5e001e03887a5114e1eec10a80e0800b37240038e29000e0b240024007800e004c00280470de61b9c1a3842f023a041416c8201038a38e2100c26f00721bcc37382d90caa084c2f292cd040110be002834700261a3a193c4070bf507160e28e2c8027011c0028347023a004a139c1a7010d004e01c86f30dce4bac08282d8800f011c00280012626354408e8e02800b39043a9800506e2011c9898743000e38746ee8e0b06961302003c047000a1d4c1b880072626004c13980390eae0c9c02684c5085e11e42d385770afa0f5c040820e864f1d5c3a9807500f20c9a262d3130ea60dc4706827300721d5c37386f1009a10bc2d3857709ca042c07981c51c7110be29085130aed09ce706853105f6388c6f1834b04e50aae07884e48027011c210826f000a1d4c1b8800703364c4c024924b00720be403c847d1c1a10bc15587a30f4a22e445387c50fda20bc009820f084210bc01c85cb098a0fa402644c5899e0f1472d4007a62600046a98571000e1922002ce411cc200140238d910b4639c20a1c3d709c900167208e61008e1314210931324960d1c04f8d910c9a00146ef808d0ee1001617d8255099e066c03887a311721f143f6822b264e003c0028143084603a43b8464d884211f401780331b5606d448046479bbe14ae0468d7c899f119c72d44c59c82398402393131cda14c4706442f8066396a210c47b0f2d011e0238dc88593000408e8d56808f011c720422784d61ab2103c0350099011e71981b9008d07163a0874305f613120dcc11d068d011e1038047055a1bcc373875306e206e41138df51c3a3774018834b012a071473281b505be10bc6d64227837202040238207044e06d495c86f30dce0b7c3a98371055a1d043a182c9084237446e98de71b3a0ac429544218caa066c028834b012a4b94212852d005e01c43d38895102610843298de9085f0ac45674421833637fc70a82b126d90b263a08743099e4ce49a842278ea6011c1b88001044e19346a942738e821d0c5a08b470a5e194c73b41b98ea6011c1b881b91c3a37741a586b1047a37743ab8d7b0312193a0e2cddd033601443a1936b00e22f145a587a1026e22dc3e981c083731d4c0238371040e06e470f8227047a1584156819b00a21d5c0c492b9010a15f42c08583097207146e88de7252e35ac018808f00e210843d28d9d114e4994417926b1bb507160cd8051069602541398d6d02b623540e242738336014401881c502b63604235842100e2359c3d29283114e0dec2e9882f079507163a081c4844f1d4c0238371044e00046a6857b25cd089e3a983711cda1bcc37386468373))))) (q (q (q (ReplayFast.packedGroup 6 0x9c0744b418aae0632596c02307de0f147038044962f3c442e98f08962b06b405b814c96271a1c23045a58a42167e2d2875b0b3d2af602c88a703852aee05d829702992ae68b6919503d10c9e1a58195064d2ace0cf82b101c12ab607d84d1025d28de2088206945706dc2bf45f3a21a11b487d45ed8bda17cc37d49d38ab61d7a4abc38d07161bea48ec55508b10106020908e922b0da43af49018ab606221b2c3650ebd23fe01b81b3010d2356361875e91931b0c3958642918f19fc3274273806e09ca462c5590ebd230e17d819b02791f1e09e92030f8d23061978086917f090c32786f7054d22860db88a0917b1aac35485b10c9d22ee282848b100922e61bb83c2916f1a6404348af815e03ea453d28b0fa9229641a83b285a70b4c16686fa914309c48bb489f8b62180244bd20f0189225633e864e91234acc0e1487990f2030a446c5590961221e03b8075067d220e122875e90ff0e041d74879a4921eb243bc2710d5521be0719353027d21b61c0813890cb0aa495447b784e21eda3fbc24b0fee08a2431c6770eed2176138833e90af0e0420083b290a719fc3af484f8f5a030a422c0ab03221e643ca879b24a6004c3cb80e1027a070415482f5068a0ce2421d20500b121061c083b2907f1d4441cc7ed06a120de2aa81e8906b0e1c1c286fa906709c41a0482f8ec21cda16ec409040d0b5616a86ed05b920ae0ce921a81d3013c0744829811a49ea2eec03b0bb920960299326904711a4934482181524cf240bc607232510be0c9842e8f5300d43d4481583264d22348c1930d211de602787788fbb094c3ee457b800215ea021c02d0085011601680448cbb1cec32e46598e76196232bc73b0cad14ee39e853a8a6f1cf429b45338e7a14ca2e2c6ff0b89171e37f85c6827b014409e405d809e0172114c053045104fe028813e878f00cc1e343c580660f1202cc04f00b110ae02a842a878700cc1e143cb80660f2a1e4c0330791080e018820281c700bc07140e7805e039a070c02f01c110a602a842880b7013c02d44a38e02128a250c7010941127e380849e8e431bf439042fd8e7e0bf229cc73d0a7114d639e853490271cf489943058e7e0c12181c73f06050c0639f830085ff1cfc17f47258dfa1c9224ec701093908ae029822a8b931bfc2e445c18dfe17022e1c6ff0b85200e4578802902322bc43b4777917e1dda407c8bf10811f2e45f87ca8e73229c39c47b1914e1ec23fec8b724b91a3e45b868e8ff722dc44847f1916e20da3f6c82310411fa6411880e8fc7208c3f447d190461f423f0c86f10d91f7e437885c8fb321bc42747cf90de21123e2c86f0f9d1f0e44f888c8f7b227c44147bb913e210a3d9c89f10f11dbe464876e8f57232444347a7919221fa3d2c81710511e8e44a88628f4322544294797912a1f62358c8b90d611d4646387508ef723143a84777917a1d423bac8bb0ea11dce46187508ee323043a846e5914a1b923b7c8a10dc900563bd80148e731ddc00a46b18ee60052347c76f00290c9e048802d064d19b6055802f247519ae39e93248cd3156c8dd46678e22479a332c7612355083601c820c8cab1d04333421180720842107c039041d084e01c8212861f1d0c187464f8e8219aa1f0c03b07c103ee01b80fa8c9b1d0433446498e8219b2323c7410cc90c463a18310861b1d0c18643e380760f8a1f2c03b07c90f7e01d83de800f107c00345a38e1e46b22b8c38922f914c601c91228a5b00046af452b8002356a294c0011ab1133e0008d52898b00046a7448780023522221c0011a8d109e0008d4a884300046ab43e780023582193d33100850bce2da801c855b024c3d79290842b024c94842098ed644e2100c76b227507163f788a70f7605020dcc68708b105060cd803105624ca209cc03b07cd0396340824680e3219440a40478eb60db2020d01d05623e1a003c0050de61b9c00392070081001e999804726120014131800710ae1d0467c80050e860d0c0db80e4808f001c002885704c61d0c1a1808306761d047018653084e4832003c0470dce1bcc00382db0de603fc153404d902e20fa023c2c9000f0aa400383470482011a024c3a708b1011e3a1800504c60d5c19f9309036e48ac13a831b0eae1ce43a086f1031208541798123022e4c1c2588d650dfa280c4e989c1142e27cc2a083151afe110c8a44007a666001a009c8b70f85001e3a1800504c60d5c19f922b269a0d1c00381b70106004c329920d0a5201240238dde80931d0c002826306ae0cfc915875702720502023c083252a011c3ab81890a56045c96287bd112a4d646fb40138eae1d4c6dd8dd31c2214bc09181170b42383c0c3934f0b0a284a003c005269a36ba002c0491c5a00140248e28800b00149038049009a069409886f30dce0b64403800726261d0c0aa8017041a09bc1044007800a04c437986e7240e012416c88070ea6001c1b6804d034a48e43ab87550026117c0e2404d809238a4002800700920b24038803502621bcc373920705b2201c3a9836d040201348f480810419013601a92070dde1b9c058820d042204a403b826f009a10441934071800a00d402492070eae1d540dc8075009a08549698071025108563ab875508bd06e600280350092481c3ab87550e8648840aa80b1031a04a404b804d00e3103422c40498372) (q (ReplayFast.packedGroup 6 0xa94939528589fe13e4279895b128e1c5488352838ed2480292fd25f0c060fd47a6460380763d1a2ffc6030dd217fa92fc03b233e3d1a8fdc5591b09467e93983e924be441401c8037005600641f783f31e3a3cc47a28f4b250612a41d886430d0e1abc3af86c30d7a048479c8f4f1e5a024c10b824d04fa11bc0c988cb23f523a647c88e90e4a15248cf528387d20fbc9308f44a4e73cfc9398115216e00ec93dc3f3214d49ce01b8035025a49cc1f491050a4e12ac93cc03b24ef429c93ac3ef213d49ce1f485091f660fbc936d261213d49ae00683ca9f6700ec8534ee1809e007c02d87990f2a4ac492987fd008607d40704ed59daa3ecc0b08ee09dab059c0ac8ed4a4d30ac412c8dd6a4cf12e42bf52658d0e018c23148a38ab6228a711c1991c45498600c83b2a4bf01fc03d80350afa14b292ec1bb024949661458372a4ab01fc03d857e92b3064c3fe495592b218c44aa42e98e260ba48bb525189061272926c71305ca490288ec27906a92cb61bb8b2ca20f00ec01b848b09c944161789067217125564aa890703ee23b2833c07f00f615f2820c0351d3540fe10b9066a06b441481f90350b9a4102882d11d220a173c883511d8ba2174c88e50aba156174c8635243807600e41fa821b2065490601c8037052a0b6a91fc6610cc617ea191c195064547460cc819b23a148f61bb83eb078548ee50584f51439209e413883a87c3460c1f0523988f60f82915c5eb041d489603c80770d594886228921f870610da366c05300a23a341858e8287230e4437d46c98d921d64366521b82ae0bd409b81511d05485615482b106863a9a437c199015605644375213812e081a905cd610e494826285859ca40f062496b8b408f871f0c42d5205806e00d40f28126a40722ac43a85c08f931f240b652018e861d7a8fec7050e3d47e624683b0a3eb16b42e051f385c6477a8f3c1a91bed475633b854709f2187c1ce8d92a377226435c51ad8f9e21ea8d5c75b0eb210cc22f51958d0e018c123518f8a4a18f244dc811113545f638791778eca1cc28accf77202a0ac483048538aaa1dac42951538182127a899cec708823e72891c70f0e6137e66fc85888a1b1434722501d83ca04a27c3c5190b4d3ca60f283729e4f07941b746e58dca3c863ec849c9e231f643724f098846448276fc55d08bd3b2e28984e29d7b3c9c78f815b1d793b166b285889d7f145c2574e798e12450273bc75d048d39d638a81428a07154c2818d849ce73b1476582b11da139be6a287709cd31bf47344e6d8b5a170a734d2f51ccf18ac3904e65884614ca731c485093d3986211865c9cbf1d740c44e5d8ee61ecc2e04e398f86196245ec8bd0c9938d671a8e389cb31c2472c4e359c6a3ca40b08ede900320244004e399c723ec272cc2bb0e46395e3c488b49cab45541b94e538fb222cc8944e51803e011499587789c97035c0c24e498f0e127a722c7110e6539060b381591db135ae6b587709b33366424e4e3f8dfa1c7c4558e3b90ea1ddc36d85c29c733c840b38ed09c6b05640ad8ebe9c5b099c1074e2b84c2083a713ca7d14d20e6c52d4e258ba60f22711c0ab065138860d7830b0299387e0508e1d8352021a70dc0a10356021a70cc47b07c937fe0d48dfe9c2f19dc6e14e158b5a4502709c61d1c231724707d13f0e41380e01b8e029c1716b42e34e098e121c7a703c6b71c0b1e144584e0380761382214c52f08511e760f580590f3a4c6a700c653085537fe13183389bfb098c1a04dfb8e0245226fcc7e10ef537de13480869beb19fc32a4df386120cea6f7c0bb02a90ca601783289bdb029c0b08199027a4d4c0714deb83d64c6a6f4c5b30e2e1bea6f3c07900ee1aa26f1c2890d0e378603082469bbb11bc2e683c49bb713546ecc1ad016e03ea6d1c4731b45375e0c9925501cd3756195829b0619374e2ae80630319374613183429b9b148c8ca49bb93760c6459e4dcb8e9e13b48ea4dc38b56170a6e0c48309da127a3d3c7a710e536fe178836e9b7b0bc49764db78eca1d7a6dac5530ebd36ce2a98d3e9b63154c2574daf8ec21cc26d6c0b1029936ae37691c69b5309a41a04da78cfa1d7a6d2c47d0d55368e1c483e09b4320444454d9f8ec21d7a6cec7730f0a1ae26ccc7d90ef5365e3b1875e9b2b14fc2c44d438ce6350a6c9c84910ea170436f849c9b2303cc6c7c71909d1363638c82d89b17122c2594d898ece169a6c3c7730f8619726c2c48b0961360e38c80f305b1360614b8d7f84660c4a6bcc7670ebd1f163e2877a9aeb21a42c34d738e3203cc28484e29adb1f6445987229ad7212c24f4d6984d20cfa6b3c7690ebd3596434886b109222b424f86d90e45112633c84489a9b152c6a64d6389f612741ca846285030a141404d3d8a8234f26b0d30106a107760ee81cd010d197e32f875e9abf0bb41b94d5d846619526adc11b030d356697a871e9aaf08cc1864d558f76216a6a9c2331aa30a5c1864d4f80aa013c2244d4380aa014c6a14d4d80a2013c6a5c3191a9306f40b64d478cd621646a2c8ad0e45350e2d6865c9a7f1dac3af4d3d890a14e2101c26906164b62005d24f0016080a69dc38107fe0f7a453c1c1114e0162678c025005e02345be842f24921e525bec16700b10c8e127834b06452dbe2d88646969b093c1a592f300e20c8a5a3c08f0882) (ReplayFast.packedGroup 6 0x253482087630b4e37b490282eb1236255447686af04f2454474850418182256c6f6c50324c125361f4822d1f660fac01a8eab1e9207bc25f80c109fa25342818948929b030403f807b00e600dc01a80171276253409381d90962236c0a7921b1d0637b473d922100ca3ac4297913d0b2e3ad2819c2f112b53ece01a8eb28c07180c1b248c9806a232474d4f45804a013c053819300b602343cc879524a61ce43fe81f901c13cc692980e29d5f006422a906c919308b41fa81ef006a0b241f4803b00723abc8209277203e42ec10a906324c212a412188c90ebd3abe93c81ef006e3e24053878d241e00841f488368edf431c8598653209915a601b812a8887068426180e2845b08b47d94357818204aa116c22d1e8a00ec1ab9079088607bc7a28569014e00841f4876f108b08543c6920f106f498424b80c68ad300ec01b8f9e888708b47a2803b0242110a1abc35707d201f401d86030ad21e7687783fb220115a600c868707610d5e1ab812107d200ec00c83b1088743f41fc90ee86af0d8c01d80350a5209641b2803b02420dfa12cc07b00e6157441b422d845a00ec802422d807600dc12c822d06ae064c7cf43579e8a07bc048802107d200ec01c803720663e7c83c80a7042a085c126878b088649242c188151e6243f44658568845b211412c8f4503de00ec01c8037214e40cc7cf80a7045a0d141ab8eaf262108b601d822d1fae030401b803b1f3e029c048802107d201f403980190522374c3ce910107f6490c8778043075e1e3424b88968f3b00e401d903300f6005c35f910304b6055417a879c9bd7156c1d7484584b23d140f7803b1bd63f5c116c021006e00ec7cf80392066024403e807b048208e4785905300b208b442290ce9bd701ec00b814e9aef1cb41be479d807600e481980910042090411c8f0b0f3a414a2b4c193014e0244010802b0f161e343c892490ffa483c3cb8815018a070c25c84970b0615a4882852684b33d140f78091007600dc0ab816702b23e7c7858fd70326090400b807b029a0bd401b803b1f3e00e4819907904b2085410b8d770f16433c3f58e211bd6414a836c4a9075d096601d8017049a0964129906d1c424112950d253014e10bc0f98738a52b4cac10a405b82ce016a943c05303d61ac28c9c02500b7023402d42df8e320b7a7a4c0190aa64a527a2c03500763ab2798c4bd09e613dc882896c9dc3156424584b49cfb00d474346c1807600d475692851d6d180e360915083df07bc01a86031d35224601b80351cfd180e0f79193023639f22bdc56100fe01ec01d8037006a006400b86f10dce121c6f891e909d2130c2bd894c8887224402141ef888607bc954860291ab22c439241ef83de49e2221c3ef03de464c01d8ee11e8907be1f4801907624a848c9811b03dd0df6943836483df4aac1be803703de130c78e41ef806a110c1be92ab08da4a848c98039006e39f41fa8f4d1e3a3cc40d081ef1d86115422884571e920d9479c80550056000a1b2c36511aa49b20f7c03508860fa4396843f003e022c95a8f39250e07bc1b280391e6200ac93686bf1e9e096c07441ef80723cc401b8f1d087e01ec01580170aba04840a78f2d03de3c9295ac08b003e00e4798802b049a03a2957c12103194aae01d92ab1e8d4ab61ab86bf24d94aae95092a98236464a953c7870e4907be04881eea54b158c4ae52a1a3264a842558f3ea5430fa4930509b8df21bb42744e959d2a3a5c1fc909a9d2b0fcc1f58e94a53b1c1c391529b8f0e127294bc1bd0b1907be05581eea327410415291928007024c10b824d0ffa0ca43c5800300854876261821711d9467e90e8004a32700ec73e8f4707e63d2a820c03b2082429c1f990b68d7700ec01a91930d230fcc1fa911286fb0fa41be86bb233e4a8494e83ef07e61a4494b90f28d234a8494e837d0d76467c34883f3253642da94ec37d0d76467c950869107d200ec95283f921de4a7485352a5807643f293ec25324f91a463b587670d224a9401d926d20f14a963b3876b07e649b483f469180724a941f9903722221dac03e807b006e165c8058fa50d220aa4158834121bd4a963b7821711f54a861be82a520814a7694b929b8226169a94bc019095a4a562aa83aea5271a143af44cf806a001c26752898326071a936c07d00e60a42003c07f007200d400c8df1000e14aa8cfd19f006a4a241be525f8a82398a8cfc37d233e0e5401d8ee0a33f1aec1be83e9023614649364ee1823649da35dc6bb12dd3abe15890ce8edf00ec01c903286ff43f41fe910086fb00ec7a38e7d07ea3d3473e919f07d239f41f783f31e8a3d2c15bc51924c107be0ad8ee083db07bc0f6876e855f174c12d924f24de0f2c008837f06fa4aa415b82af0e3e1dbc4544e7d806a39f235dc0350b06497c35d8e7c801320c493785e7249e002407146bba526160c92f803b006a1aec74b811b1d5d4a4e2c1910500fe01ec01d803709d613fc279895b252315f4270528587da3aaa90ac5ad0ce6170a35dd25f0d75441e37a86e909c9247e47181bd123d1aee882807f00fa01ec01d8039006e00d47458e7f251a205c7598eb709fe13e4279928507d6251c4ad897d1d5612b488385d30e323ae448486ab0d7a485435d9200a51b00d4944c11b1d354a1e3608642905309440288828a4e716ac2e0525fa4be))) (q (ReplayFast.packedGroup 6 0x64c0b3808d038e10fc1d784970a32147406281f30f5a492434781f9085d071e012804f014e064c04681c700b501c603883e90242029c01c80351d623a2c7438e7b08ce0dec0c98eaf057e3a4415780e30f824d141e585d11aee3ada157c035055d0afe1f480351d62119c02a80391d16029c12681fb055f12e42618eb5056e4952101c07f0032080c21b423b8d2e17fa101c2ad000e002c464812103de029c1168039006a00ac21f8451040608ec7458e870326059c0469193038f1e649459253038e038c03783bb1e8908ee00580351cf5080e01a804f1cf507ee0c98095065101c603e807b257e0012003c22d001607ec01a80071d22093415688c9024239f404a819303de029c01580711d560ddc014823b04060abc0e381c1250e059c746823d1cf5080e01a805300a223347468e830ed20b9c1018370847707ec126809500fa01ec01a834506963a9c11d86cd067d08ee01a8eab00520ddc0c981fb014e00ac0e3920f250e3a3425480c2838f1ee411d934080e308b40058035000e3a4415688c903de0ef40fd824d024239f404a8193014e01ec01a8017038e2acc15887bf24a601c43eb832303820bd40ab8159029a3a0a0e3c0351d5600a41bb86c1024239f40fd8ea705da064c05380350056233415781c70382160c25482bf1d1a4a1c9a043bd806a002c003822d1d221b0415688c9024239f403f807d068a0d2c1de846f08da119c75c83471d4e3ad475882bf0b26163c32f86a8877b00d40058007045a3a4415688c903de048473e834b03f6093404a86c10e5a064c05383e9006a00ac7558ea706ee00a41de82af26824a1c74684a90386160c0f944a9806a005c0ab81591c423a0a1dec8cf04f2232a0f9c0a706521ff425c87ad03e50afe01a834700fe01f403d846f08da3ae475a8da5106617842ed82bf0afe132c37d42af8fae1f4c92987fd04770ef4071400780160ab4464812103de00d473e8193000e49b41a282411cf600940b3808d114d001e01a800b1d5608b401a800b03de232415686c10d7e3ae423781fb0ba61abc3969285024239f400380a707d20ddc1be823b055e130c221918707950abe00582ad09d600d475a858f055e23bc47888e9073a1564475423b806a014c0278e8d047639ea157c1ef045a00ac12d85d308de0ddc01492a111261a520fdc039006a3a2a0f9c6bb0189002e11683f507de07bc0108001055a232409080a707d201fc03d80390b1607ec15780910952002c81d902f0e5a07cc021837d202e180c41b85090f5a4924221857f207107ce01c80a700fe01ec3c59249088620549339038801700ac00583f503e60904841400b832602440538215042e09343c592b124921f6c40a83bf077a002a0f9c19301220fa41f78001014e00ac39681f306fa41d410a8217049a1e2c95888cb249e49241de881483e702441f480210002029c0158019106e09143d6806d06ca0ec4924879108a2010c10a907d00aa07ca254c3e907de0fd40108001014e00e42548f071dce3c5c41b872d00da1e441be82151de912a61f780a707d200e435884a9205d1ac60b3804f01220084053802b0d62010c43c81f38326024401080a7085e20540fa81f307760ef491646bb892e149a358c1670042029c3d742af87d20fbc1fa80a72002403c1578ee30953022c0108019106e0ec43d8843f0f321de2157c0391fca00840008837048a01b41b28791042a3fb20fdc1ef045a2324156858b07de04841f481fb055e40020fdc2ad07d207ec157c4a924c107ee29e822d07ea0fbc15684eb119207bc1f4807b002e43dc39681fb0aba15640a785271faa12e4437815911c623643928485253507ee15688c9045a0fbc1fa90f70e5a00e48178193012214f40f78021014e0fa403f802b00320abc2ad84370a4e43c425c805508ce0dec40a83290f721f04358934503f60f2a157c2ad119208b41f783f521ee1cb47268e4f007240bc0c9809109d607bc039802b00ca3c1c027816711ba238c39288b30fc2161c23684c324d2000c15790cb20ea4ab487c458b87de04841f4807f00f6006400b858b0aaa3d242ab858f029e10dc80090f51faa43c4261852f10dd162e29185190b060fa41f783f5000204842c586bb112e211487b489787d20fd40008019075e10fc422900f112e059c1208f16912f064c048802103861f54120928b00b63c5a422c3e906f91aee93090748b1714641f783e90b16180e01c821724c240ba2c5c0930042010c3c6920f0f16143c1f78121014e0fa401c802b106e232c476902f20020ef41268958855b07bc05388c9045a03041f48039006e00d448d83f300420fbc15686bb206e43cc7a481270b16211483f458b800201f430142ad845a23242c582ad0ac2130c7019032855b08b42c583e912360fcc1f781ef0042000405388c9018201ec0398039006e00d488281270d7640dc879894d03d2225c0ab837d055a41fa4a6c039206e0d8c83f821711f1225e03d8073003207a412c8dea8b172554116891b07e601fc03d858b098615e4888458b83de246c11683f500420fcc05380c1006e00d44a78725024e22cc0dd87e10b16163422185470a96225c3dc491b845a3ecc25f891b12aa253c27f894c92ab01fc03d803b006e4a424a6d0331191246e1168fb307d600d475580391d161aec0f784bf119203041f4807d1e92) (q (ReplayFast.packedGroup 6 0x450e10686048b7716ec8a152e18a82151c67352dd8cf60e7c6cc52db89f20e7424e52d98a82151c50952d78e86451a96ac5410a9a3162969c4851b314b3e1cf8d9298a715042a6854718a54b362a0854719d54b263b086370e6d4b1e27d8b1aa58b0a6c1899205029d4afe2aa859ca57b09d434486c8a57718dc95cc5250e6d4ade1df861709ee1c8c45887bd0ba94ad62d5870525a94ac699f86cea55b4d2c36752ab85364aa638b82da9b331c046cc52a18e3203cc271529b8c621cc294cc71507ae137a94ac6330d894a3e38586ff0c164bf22e3c44b235a171a925c70524954a2e34486caa50b4a143b84391871e0e42943c4f109f6331a942c8110d4949e614d832b061d49de93b927913d215244fe52798a96154461d52778a9a151c2a789eea4db28142a88c4493932e5c2a889c8a4d306f441f4d498cea19cc5ce43538fa21fb40de831906260c34098831b1a920d4c02b8275048d499e33a867318d5499633a867313e1498631985fea4ab11dc365524b8c161c82921c67b038d340e3188e4c99af340c2768cd6a45b1c542fd52218e860a6c6f4521b8ce61dda65fc485090632fa903c4f11411481614d83370619480e39d85ad0ce6468a8fec2710d9547863878604a3671c54302519d826e27828cdc0830681464e2c4919d0e3d458630e861f18594546445881123e9451627f84f7199543c618e8dc6924f001c49349ed8e0e27b2836c01b046e021421e504d810208da820c269035e0cfa743c6771d0d358e27d8d630e4940e63718538a067124400e502fa66e1c8a80bc0f310f13dae3128aa29e930e542bd4f178e121c82783c1c9010d358e2ae88ab1092358a464c71509bd1b4e25086d18fb221ea32ec8c90da21b4c32e87c30a7123263ba8d872362232277ad1451a793b9e01280e89d7f124c00e4eb985b23ad60d680b7029d3ac689091b3099d3abe2788e6e9d231f842c64e8d8c3a1ada745c8ab0e413a1e30e8e838eee22ac3924e7f911239f644c86b49cf71c4428884de9c9f0cdc16c4e4d8e1e17ea5f8c4f509fe2fc2712c01d053e162e24986fa86ff0dfc2c54e1f9b2622aa70bc4fb09451de63bc812c9c1719cc70a4da58ce616b46d24e038d1632ba6f6c39d233537ae40d91c29baf13e42768c069b9f06f46e3cd61225137160d280869b830a2c1be4dbb805e375a6c3c73b1b0d36e633b87509b4b19746d085c29aef19c46914d4f84f23672656c39d0a5531de455871e98e706f40b54c0989e6321a5bec4f909f613b46044abd9a6619dc68f4aad84d61aa24f6c4f51cdd272e2ab92069377023455e4959836a2ab241bc029106d071e30581c6902f028440b46a58ce61a92264c70709910ebe18b83ae92ab00c4943494f87ea4a124a6c46f1c4924f61318e1e925b00945be491b8cf2353a477c7670d9d209634186ce84ab095441248238066208a453c5531d7d21960d882b68ddf140c4aa457b8aba4992296c76924b114ae3398e0a8a53182470b44cf8a8e3702217c02f085d13163b19160856b01443a080551b8e46646e280531b764c4c6dc82b51b9e1bbc37388a6890f1d0c0a9801b0e820544041843d035e0012213c7430e8201f411b801700f647a49258037006a121c21380ab007614a400c807f087a14ac23384cf00721314126857b0a5a160425c8199000a4a3c94c8865068523b60d882be91d3177c715450d8ec6143246ec0d723e5233e0d88ccc919b14fc2a4892c919716bc32e48c98dbe14e2457c47d04d6021a453c5d30c0a260244bc30b06e1224e28b859c912322b439048798a261382422c261042520de24d80c6902f0d8c0f448158cee17023edc8b323f91efe37b86008f5f1be416d4783852e0c3a1e3c377078d1de6457812e8d9b11f4360c1b70af91aee4dd8315062e2722358c315062e272a353ca11062e2db2348c5410d211a961cf8e0a8d2b1a5435286790cee319a352c6951a3a19ec63b46958ce219d43398c68899313c424184c88d23153c2a689ec8cbf154c25844cb8c3e132a301c61f0c2618a468c45e198521a2c61745db8bb618443158a608bb7299430a8c2686ff0dfc40b4593813e0a422c7c2390625162e75b837f8d220dfa26bc4cb184218ac52f44cb8c5a18a454c44a9873e0e7452c43bd995a0e7c639433d89ae0cf21ddc09700c90ebe2a291e086fb1da4365436586260d0a191c5e324710afe05e8154856f11d42be42af8ec20bc439842ad8cfe16d421a8646845b155c3b3929284070084049804283f306cc1a041f38d4a021435341ef8cf617020e3c7050b56480c390405b80b624f427a893a80b713ec278894e805719ec8a04007806e08b4003802b11220fcc7d2402b800e2324015803702423d8a015c1f3006e00d40038487119208b40f783e9007207e401083f5040610fc01581c71ed63ea4763872d06fa016c94a8f7a838f15641f49261038d00ae10183e900563abc0e3402b81220fd401b8035090e01fc03d80390056071c7b58fa908ae11441b28fa31ef60154233824d042a1e2c3fe81970afa3e9a101c3e900320ec40e341f9806a001c01b8e7e83e70fa41168007056e071e01b889107de3e72038c5590969002e2a084850939001e15681ef119208b40058007040601c2062c7830e4901c609080a707d200e401a802b003201c402780251d623a2c743846706f6) (ReplayFast.packedGroup 6 0x4d9467e4df19be200125f8c38f086d2b665f884ff15b150ce74e9065042e40829eec07527b950c606b812aa85f125405a82a69b1b03cc590889d1b1950b613886aca8572e1418e8b38a8531bf47415013a026439c1a59086a84f157421a8458998748e43644c939916330c6495425829202fc084818695b32b4c56c84fb15bd508e38b94150df5508618e8b80a83f30a430c8a66a83b0e04a0b53a1947e292c18e8a56a59b4e84966541b8e32162aa0cc0d10039505e14c801ca82b0a7400e54138d5a1b22a08c26f041d000e0188002a81f15242c653658cea4d92a06c31d062a371a952c96f254a259a9accea120d2085c81240d38ab6449c00e80d3096135e62ab8d78a3c706340c581c902a93066a07940d26b12c8638c91e295ff2c8457f4bcb98322e4c5d884f91795306660c84fd09f62e2aa07cc35197613e4689540d89fa13ec60d540b83021d7a76fc0631dbd03e607c8d8ea55f0c5418150158aae365a059c0b3016a1bea783c55b255e12c2747c1d51e0d3a260d4833e984b3a2480a821b1d1d298e2ae8b128bb7176c5318c250c3230c2a04c75b030d501e17582d6a80b263447d861912fd272e0ee808700be272a744c219043a3a22a01c6791cd1230619688c0a603017c1448246a5ab4b549804019803200d401d83b508295006a0084fd09e2301aa00cbfb09ee321a9ffc39d20754ff6242854126e54fee38a85fca7f31c2459b53f79bb2061a402c557075a201425b848d27ee1d64231845902fa45ec2cf53f78aae169c2ce817d22f6116a9fac11108294fce03b807506814fc61c083e2a7df183469653ed8c46189430e8a62a7d318cc9f452858ce6153494253eb866e021a9f4c50b27714f9e39d8cb4a7cb189452953e38a4236229b9d3730ee9454e4249152a7c31d9c2ab9200907320e443e53df8e1e4f7a973c39d0c3e4b9a9efc7630a3e1cba9eec0790b01322e242848919154f6e2ad84b0a7b313d464249ed8dfa27b29ebc76923520dca9eac6570f8614da9e9c54318bd4f4638a86fb279f16cc00e53cd89e233429e5c62515254f261d584b491ab23542e153c78ce64ec29e2c62515114f0e3128a509a8f13d46a353c18a56108c43991b10a6d4efe2828d84a77b0e549a3484f8d1e213a9ddc34104e209b42ff53b987ae104a9dbc4910b664c329dac4911bd14b5e3b492d6a76746c440948d58f66235273cc5ad1cf145468a88658a75f4ebc39243a38f4a0e8a547c60b0c4a2a3a193c217064d4a1637f873b25094ec638f93af915639b643a8e6ca5af1a0c96b53ad873e0e745f546a58da21a929d5c39f073a2f929d4cd55088d4e9e172863522d54b369668c9ea74b327c69e8cea8ccb149433253a3902214a29b6d36d1a214e862a3853f19294e662ae9398a73f0e74623529b8ec21c4c172929aa73709e49cd539d8a221cd29cdc6210d6d4e663418d9e8cb316b432c503b8e7645fc8fa481f903e0d3a44dc89b0d7133d639e873b19e939f60fb903a9c73475473e47738ee616b471c539783ee175a9cac3ad268d240e06e818c857b00c415e8902a727108c2235391a36219aa9c7c83507614bae27c92eaa71b46c4439538992ae04e2901c6ff24054e1e1cf800b270b1b442e4538389c6139423c857c903f1e1440f4d478e0e351a9c0c41f26ff12441e78392a6fb0a5c9bdc2ed25d94de624886faa6ef107c69e537585ca477a9b9d1b10a694dc61758734a6df323c5e24da9862636a41874d5b8242356a9b6c68b1a114dae3ac8372a67704c499d4c538e2a314a9b4c26f04194d9e1eb922c9d5f1c1c7574c5387ae180261ccc5318714d96242842309f20e6424e84470f7621329b0c3990015204e242881285bf03cc16f4c8f890a44d261ccc8f0a9214fc61c4c8f9876150c647535f8db2366299ec73b26791f6e3ec87daa6b71c243828afaa6b3327c27f8c0096432c8427c8ade99d3151c2a08ce898332e9c27f8b8697e32bdc27e8ad896fb30645be8bf126b1385e2a38e1699074d441864c1999064d6c60c535d8a7e324a641cc83193a13dc5fa535b89e213f46014ccf87be17fa60ccc1909de333a9accc8b09e62ffa9abc7090e0a2cc2737c6fd1cdd4d569a8830ea6a701e42bc50e1a1c216147ff5351853e00729a7c1d5031a025c093534d8e121c1c5634cf78e7a1cec67b534b8a9214fc57353498e0e1c24582525b805e496a9a3c55b01b2146c25b534388f60f7a587cb0f0a862ba299fc1310a714cf639e8cf8a67706ec0c353398a4a45aa969c73d25a54cde3bb881b06a934762a3853f192118a668e861d0c52307268ecd1d0c4630aa99ac5490a7e315a999c54b0a7e285a998c685240131ce2a58c72a65f1224299532d8ac62c32995c5490a7e3152962c29b258a02c418949cf98b6150c67249cd939a14fc4e74d598dfa3562994c3f707e243ba993c6f706194c966a08722a63f0e5470753158c4a267289fd13f0e3d4c463828c74a61b1c5437d530b85360cd418653098a3612c2983d3070a92152c4f8530798b6154450e5303a606318c2a88a24a60715242a589f6a60332542a18c46a5f719d43398c3c9b831a146e052f3a5e614fc2a289fca5e7323c2a589faa5e31a2413a86ca9c1f19cc70791f4a5d70e74973d1f51e433c8443d52e5829e0c4a971c4851987120c66152d98a9e4b627a2c0311e89)))) (q (q (ReplayFast.packedGroup 6 0x47b209ec0ab0f321e543cd925300261e5c3369263027953ae29185150aed113e22794eaaa7b06f41d7530d89164c329f1c55703b24f8aa9dc48309e2127aa9cd129235e44926dac7671b6954de28b865eaa6b142406d91faa52b1a0c94a55338d0e451aa98c1371f8954be37686f70bf51e7630383f50f393b562a583170e7e06f499b4daf8e2636ba760ced51d811efe37687be9047066405584c3293e208a6cfc6851b3d54b606780ed0a1204aaa95c73b0cea15443bb53d38c461c1c89fd13f23a14cd62a5854713fd2f0650d854b19d527364e6854b0a8a2f0244bc897048d339e99a93d319cd4cce9998a210a8a339aa94c59d0eba1b12a93c39f23a13a3633b8e8caa4b0f4c2724e138cee384a8d6c67b089a46b42e448858f122212a91c6891ab954860cf9436a07719cc81d551f8e123582a8ec05b12b548262b99208aa3751c436253d58cea108c2a193d4a7f713a42718505247146ce9fd91b307ae190aa8cc681272f16c432a50258e164e5a7c7d0251f1e0ac484b5517863a1cfc18a9148aa2b0e3c21e551381660072a88cd9318ed543e37d860504da0b2c106550d8e7e3562a0ad415003951c623e94709137226c2e454438362510aa49c1f729253d960cc8191033a3d92a85c02d0126092c32855098916475e38c91d6a3431c1c2b191a0a98b155c0a748278ab65312215c3790856209c1d255079be20e0c0024d73891635caa82c4891cc953fe3848e66a5e711f4a794edd8b624bca696d4ff1a5a3b72a81c55b0969540634b8b6ea9ff059c76e54fd859e47baa41c4bf290553ee38581f7291953e62ac84b69e570e6c0f74f238e02153c3bb4ec19e463b0244fc6a9113e1aaa791cf2b02b63c8a76ecedd02b23b3a696c1611f5d2a7654e8d2d15322a943048a9e9c0b381435c4a9da9f22a7454b861115292a76305861d153953e630c86250c56345a696cd2d1a46185468c4d2d8c1e188469654f78c4e348aa7ac2a506e553ce13886a8a783150c9e054f185da04b2a77c0ab01c553b63d880c8a9d711d490f52b383264acaa74c71d0c85488e12792229eaf06547ab54e7803e01127c3c5531f0d0bfe14982fe9d9b014c0288ecca9cb11bc78554e380360ec23d2d01b056242323cfc7a50f3d43863b185a6943f438486f4997935a265c0fb8a1e84cf099c1064ca199fe328427d8d18827311cc1c48138a9c30994216914ca9bf11c42c354dd8c161762a6dcca90a323412a6cc26f0425535e079812c9b2b158c6ca54d58f0e4a726fcc54b1bf14e76388939ca9a7505ca69801c9127154c3b38892a9a7033415352b985e21d8495c4daf85ca36baa68c5b307b61802a67c2951b1938fe30e86770dfe38fc36b86d52345533606d851b0965532e06e91de90c311d421b456b8df21bb4271413f8ad604fc91a8860a9931d0433f8db6a98f16c42fe54c5a24e12baa61d2550d32191aa60c31b03e20b5aa5fc49309c952f617091dea9770c5c3bb54b98b5a1ecc2e154b785163a0e3b483709cff1bf42a883191d05195e73f86569b1b0b8c6c6480d901a14d23b9c6ff0ee54a0e3429282a96b11a4238910ea967174c2e790aca963347c33d8c78a95f06940a65229835248a2a56c177029d52ae0d084bd286d48f6236923ca953099c04354a788ce0dec1e154a586c21d7a71cc6771c71528e81082b1212552862d88d5ca93f20c42f380e2a93b1c644ae549ba132174c8465499883e191a46bc54b0a92235aa4bc5490b0d525609b866aa613156c06c9308815b02b4053849ea9270a4c15c52b3812207049598044a9230fbc87b517fa2fe07ba992c54709f64c92702ce050e41523e01d80392036130c8114e499c921c7aa46c293063a0ae2a45c29b1aad5226342876905161b1aa43c717248135763408d5ca90b0e5420a496d8972016c4a384ed12d951162fb941098e70c6463945f38ac217ca979c67d2889298e0318a628cb319cc32c51f5a5b24bca330c6610409474633991f4925b0234496491b8a92246a897c713225d1df6017877c969b06448e848bf832a2d32415c239117d1176028882a801300bc004445b88ba1d7422d5483832650da711c0511c455206a0b8dbca8ff0f5c289841a9c771bfc71d428985120a0c04351c182624702a3ec5430ee151ee43a85c8a8f309e48a4547781f60a641535475845e0c42a39c5190cbd35866b08720a8e3099470d546f837a152c2c452ada55a1b12a0dc08101061aa2a0ad415283551b607582daa8d71bac37680bea8a74d4400e80cb0292124ca29546999c630d42778cbaa5a7150496954678e321392a32c6f70dd20b62a31c5f50df5518624284a0a8bf06dc19f4aff8e2e180256ccad915fd517605a818aa8b715dc23f542ba8562f7aa2cc1a90309515e21c8004a8ab00740a49354a8a703b405f53798e324de2a28c783035236a2a27d4190319513614a8de884bf1a6c12f86caa8970efc67154498e7e1cec5c054478e7a1cfc5b854458d2e1952a12c4ab2849162e38a858a90cb15f44329443836e0c3a068c14901a2062a2c6c5470b1951062ff93fb0ae150fe31786171541333e9fd8cce84bf097c1328654a87b0a5c976543b852e0a9a843c3590f0540f60d781549d773aec81e8217210d50e61c1801ca6cb32ec9b28d12a86f029c07154358de64dea2f9c4690be54d9669b8c351902) (q (ReplayFast.packedGroup 6 0x352a42ac76510a955ce2aa9572ab3b0bacad742cf859e5712aa4c7152b3954263189548a79315649e4491d8d062472a73c08b29cd53462849508a453098c91454a98e2a534291ec4bb24794fbe01c94a8999f1a0c667417d82fa2a520b8c17127dd540633e95009d9b013c76651ff835a47fa71ece3d000a1d048cc557fa20a26329c3c03500393abe3808eae8dcb1c04372465d8e7a1972432c47510c94b9e33992e6857b00bc15e52eb8a8e4baa95bc707256d171e33d85c6917f025445f51c58cf64e1a12fc67d04bd15b62aa856c8893152422451518ce64542667c761238917762b8845e899b11cc6d18571099a55b42ee8ccea9df0664a7755598aaa55fc2d3554d836202c40bc814eaa230fb4aa647af8dd61eba95fd2bf2ab20fcc1f58eaaa57f43f487783f91d59387e3b392be8ef32ae43bc4d858a920e7c27d951093a7036cac446679c3e1c92283c5071b0a199a386c68513a51766313870d077e16ac0fb85d8ac0b1dd495182feac071c2ca495601837635066a0929cabff19ac0ae8d94abfb012c02f80a2abf719e435a55f98e0235aaafbd12f01f557d63b585570b4d57ce1d484aeabe314648de55ef8a8a04dc9b94e079c0e1c82967c54d259d4d8627e936090ab1c3c42a55ed8d0e4802812c5ab204951e618c9478ab1b0c643b853398c6a4ce2923c7692b1907fe67d81371465007e6988d390d1634da008c08b003e010c3c59249245e013c01681a108da110c26192470022039c0ff83caabd71c5427255e98dfe1c045fb55e78b6208daaf2c64f2bc7191c13586aaaa37546c36752c180a64b02788c4831e22133aaf0c2d9113a0b6aaefc2671aa20c4c13681af0681577609b82fe82d31f7c40c877b10d205a42c44d858916361425783b10702040427251cfa39e0ae26c1c32b0536360aaedc31b05fd576606b812eabaf1cfc149878eabab0bacae9c5151c894ec627a93b0aba313d494e4f0789da3c1aae7cc35183613d46054e83a3523a0aae6c2f311294eb630f861d18692ff69d68bfd0736310aae5c7691b4d536624187071c914ffe33993fe9b7f1d946df541d8bca536252fc03b28390de62358378895312a452f8a6e9c4f255c1ef4a5f9c4e12a41cc8a5e895312a471354bb8e7e52eaae4c76b2401571e176943aab8b06cc1368338ab870c745ca44298936032212ac469085107160f581c504a957063b886db0b8140ce05a9032ab7f15cc2cf52598ece0bb40f29258910b524c4429024ab7b089ca16830cab77513400e55b98cf619d469043af862e1f141d755b78162053a804d00908823b8a9f7c0b1034a053a54ac09900c90f8e4ab83e294c3299c3128c228c2f1d9c6d34613a82e37c437d41438a26050a301c6030c12184c52f460394c2187c54a45db8bb6180c9f786230c2e345a9f7c60327de348aab9c6e72ae54fbe30193eeab6b13ec6ac55b38e7e0c5c73751398d061d9c89c47738ce61dcaad8c67d2a023b74273923e9b4f1d046d353198c56399c13c9318ab5f149438987349c9f03bc14d8e4eab5b1a5ca5055ab8ed21a1414586cea62f18ac7339317044122de34d88b6ab530e7c0f755a78db6450294ac67f0d2e4a543ad8462ab4b0a541718d82818b18ac13c80c4ab4733acad0c70519e61c2458c8707198a259c381959f81e6143cacd849107b61392acec5b307b617eaacdc01d164303348f9481f852a0b8c59046b7903e1adaaccc1e30b4927762a789dcab2f1acc84055958ac63382ac9cd050cee3442ac8c6eb0df20b62ac7d4110ca95636145836ca753150c33a842327525412ac5c0392ac156262848d84ab0b0eb4a7c55838c865102a44c633291156063128a84aa0713c47835409a8120dca783c483073e153424e4e638dd61c5466895812b0622ac4248e632b0a540c1ca86ed054e21d47838c632612306c682867b2b0f188c2e44f078dd6018c7835585ab061bac38a8cd12b0222ac42492cd193e49441ca8d05073e15ec6314e6399d6030406e92cd1cc6327aac1c71519a21c5c59186eb2b054f2e9e58d04ab0744a4ac0c4eb09e246f464f535d8d0208cc327435b858e0d6c1a04ce9803a449c1d59502993b33a49ae8c9caaff1d6422c53fd8e7a1c049fe4edf8d0e3b7aabec6f70dd20b5a70ec2711c3952b605894ac8ff702543fd54598eb60632700c1af28b10de61bc8e00aaf7466422d557983e61aac23b864eaaef10cc33f8b6eaaeb01dc10655738d0e34fa159c2b315451fee128924e8feb1fec3fa456f8b0a15baaaec3812ab955c623e8580aadf02ec05e956d8be217e437d54638bde518aab5c09100890f0e476950e801300241e15569897e551aab3c7c1268a0f223d1d18701cd15be25d923d0ade1e8c418556589860f22ab1c1b301f5558641a801caabf01dc03c86aaaa2b11d4a8a45958b2a13a2aaec4010645556e02f818caab343cc1f78eb2aaaf05647e453fb89164fea75ecbc709f62ea2696cd2d1d7955565eb8b7f063a2cc2aa9cb2b17a60c745bd5551a2522caaa6ec5ab29b9553eaa18152aa9b0ddc6ee554b832612fc0734e5181163942aa4c70f298f1a5ca6355478652002400883c2aa8b21141338edcaa870c4c0d7830caa8307442cf5359984a4d62a9fc1b102a1498e05d814ca3db2c045b3831d176526e65b68b0d063a2efa3cdcb9506320c544dc47958e26) (ReplayFast.packedGroup 6 0x15c48584203a50208ac32990b1233250e4853909f08de2cb20b2c0930042092c7178e31212247bc80f81eb042a085c3c5878d0f261fac907877f263608a4061827d04f60c5c3388165107d023e79f8efd004a010c7c480a7001e50ec1538299295e3f1c0b0809b20c6023c421409b8086003ca1d82a7053252bc7e391df1f1208e4990904b203e48a40e2909080873cfc7c48ff5001e010c77e803f216e031c0924043814e00940b3808d1085003ea1d8f3f02ae477c00782a71fea0a6404d8f8900863bf40a08025011a0954848404381363e24021800f1e7e031c094409b80860a9c14c800f1fea477ca1d9387059e484c10183e9212247bc12095630366026c80f906309720f3c19c8031049a0254853826904e237cc82590bd1f8e014c4a6846f03221e02167d1ff0309080e0078ff506360a9c02186f90dda50ec909810d261242dc8ff8fc7030e1d6c2ab836f0e6608f4120904b20c60bec1a58b49167a2d0a021c00f1fea477c0ab943b1e7e3a6c01080910406424412a8f8923fe010a12ac195014e030c90887ad069649248318ab32642407a101c00f054e0a64a1d81410136004a0a0d03d0309004ea1d91df0675003e009800e8137090415382992876075c1b9875b207a061a04bd43b1e7e01dc03a809b0132025c8318ff51d3600840a0815723be083480f8327068642420a0c0991fea3cfc04b8e9b0042026c8318089287605047c48b151f8e02a40ac819101864844036834506961e448488215059e407a0a0c0991fea3cfc04b8e9b0042026c831808900ea01dc0c98f3f014e50ec8ef82a715763f1c0ac9211068a0d2c19c9090818f03048ef9213012e047c7fa8069146e42ec01a80a7081a101c84f90a70052030c3d6922f2492544422190bd217222848488ab326d2407a034c0c12876055c0ac8fc701760a9a01fc0a7007e00d490983bb07d210fca698375074e427c014883709360e8c3da403f89d6037c1ab4013806a3cfc0ab91df054e04147c4811f014e42dc0098efd004a030c3d687b124921e64a558059217201a4047943720c612fc99090a7203e11e4559893d2121004e08f90b7020a3e24053802f013a081c1f4829902ae00d40b9801d1f8e0dd411e904b0026427ca1c8a5f2162429c25f94a7230e53ba009c051005220dc3d680130d1e080c0f5901e801f3a6c0638f3f00420a9c14c91df02ae00dc0218dd902e6042425c8efd216e00fca73878b0f1a48bc9078429213e50e452f800f2161031e79f8e9b0042477c0ab943b1f12029c06381d701863f1c3d6806d2492004c3c88203203e050410a90911bfe418a101d1ef04ce4244461904a818f3cfc0108157014e030c3d8879902e63bf404580588087010c04580931dfa090483140439e7e00840ab8fc70152030c0368791000e0112007d4a7214d001e8ef82a705320fa4a1d800f092e001c79f80c71d36484cb11810d1dfa3fd485b802502ce126c27c909f137650e41db81911dbe010a063c007054e477ca1d941706ea0a641f4800f092e3cfc01e8021007e42dc06390a707de427ca1c83b7216210fc76f8b151f8e080c0848ff484073cfc05481bb02b2256406190b90f5a1fc412a40c7807e42dc0108007282e0dd414c84d514be376c1c480fb0212427c7e390b1036a3fd41cc80a92172056412a80c300da20f201fc3f307f2429c52f909e801f3cfc1f4803f1d36008400780c9018e055c05380a91f12010e58a8fc6801f0fa401f8e9b00421ec403687990f22010c7fa800f1dfa022c02c815702c252bc7e3400f87d200fc74d823d0482412c831800f0405010e03687910f621e641f4803f1d360084048892d00863bf411e82412096003c831403fa426588c77e8ff5125a059c01294ed0f31003e003803f043a085c85d901f23de50741089091217a17ac85383f307de11bc85b909f287242c4329800f0336068c0cf8fc721723e242688dd8801f024c016824b2a164b04036800f018d02d637d82a7016a5582253c29523be1bec25388a498e700e4133829523be558406a88a48b5f34dc67e8d310b5e32023e2cc730a961f12b18c4bb097a3e4a9c6d38d226958be23b921eac5b18342d58f2aac57389c30256298a3656128e7d1cf06a1589e37f867729752006b0b880129f540ee37f903a9ad7121409b873f27fa35ac2c283ae9c73187c71c558d8cee56328f2c31d23ca585aac4c48b2b121424a6895af070212bab12c4fb24bd588e04e8206a7ab1c1430c8720a62b289427d8a06a5b74c5451452a78c464a9c96d496788ee10da48bc917121a25244728967063a20328fec33f04c647f22d7c5af27a9588633c867718d9586e38c961aac3f089476e561d97ba2b3ca7f8a56901b153c09b8485101a0bfab0dc4e52b2209b43d75613ac26275a59ec4fb167949a62a59268ac3334e4554827917bd0176046805cac2f0c7417f56158a96327ab09c31d13693fb67f686b320215846537867714e5583e64b8673193103a6012808f01d1583669a86731a492cce5948673166549f633b86711a41485e33186fa85fb0bfc17e94ef242e49f2b05c0b92ac502ee05d8152ac131c2458656078ac64ea2ae2c707198956be067801ca59f19ec96741438e2a050aab2c46d2ac94b6e2a392daaa0b150ca8254dd8e0a5372a85c0532a15530e33e94c2900b145c4024d4b8a96))) (q (ReplayFast.packedGroup 6 0xb64105863500961ea40618035085e1db492b855f0ebd10be199879328b6021a0d1c2e3052a0b6446e804b0b4a452c0db86fb0902233c0d18239048609042c983132a32459c1af95150d2a10bc206d15f13ee51245ae86fd062e57bc62c41a3a296237401a959b010e1e042329559077610bc7b18fab1ef63e7c7ce8f591d8e00cc0138828807f1e2c2f2804b146e030c0fd8035041a47bc04080850f2600fc08881a303821e3201fc1fb0f1617948f7804b146e030c206803f0bd6068e7ca81a31ec63eac7d28f9f1f3a11c42b7403f854200fa17dcf951f4a3d647ce8f711e3a126c17d8b668f33449ca66440d806a1e2c1068793010a02042f282672a32177c0258a37018607ec3cc840d023a0702206c20d010a04a415394d30df21bcc1c98439081a155444185971f4d1e6601a878b041a1e4c04280810f191e4e0a184911d7d1e460ec8557030d1e362bc8fa68f1703fc08580068f030e3ca26477f87a237c41e8956f003913463aa9313048d110e00d80bd0c2510be8998fa2881b1a1c8b3427d81be064c7b281a11f6d07ee207827d03f638ac10894110d92567454e43a3913a38b46a84025a01600947a543578c32294a19cc9e913ea27ac3488eae86530ce407041fb806a103c20181fb059e17bc38b91f305460b8c71980b4859f1c5c2fd85b32b3507ee2078403006a083413782cf28724f3c72681fa859f099c8f78d51041a09bc99082cf085d07ee201840f041a09bca9785eb059e103401a8c9b2bd6172c0fd801d06ea0ca20fdc2cf081e03340fd80be86534c848f78739081e099c6a8820d04de1b240428081059e09f4206840307d207c401e8035003a0ea4194811701ae05340e0857f08863fb41d18357210241f47df882320f10d5e268909086534c848f78739081e083413786c9049202140408267059e09f4206840307d207c401e81fb038215fc2218fed07460ca479c86b31e9d0ca61ab80a709a20ca2221c4430406404c8858fdb0a5e33ea39cc2ed06d517ae08e9236885f100c207952f010200d464d80cd017e10bc09a8687048e1144040842f026a3b7c0a8442fa6120542167c40f080603fc16741c18b02169209ed16b2b3a084202cd4ef2a423f3a012c1bb0212437c7d28fdb014e05640128f13048241fc1a5809503821f5c3ea9253246a10bc46182a904ce4162012c159011a009409e8058864f17ac25f834b20f107ee1f481fb064e3c742018f47081a3d2c25f91f304ce4c8410691ef1e6a3ce4124826f1e82014c7a7819f08de551c04a8f2d023a3cfa347c46f2ace039a2f5cf95097e433a0fdc1fb064e09f42068403006a47cc990820d0422326c13781430d9254bc15391c7023a3d8c80590051fda12fc66a8a870c4a337a0fdd1f3064e09f4206840307d2099c990820d23de08446a88081049209bc2e5951906ae07ec2f58f95014e0ca20fdcfab20ba445488180a700a612fc0fd846d08ce4464887838322f517ae1a58195012a1acc13f87f90f2e07040ab815086af3dec83f9079210a520c25f835689a30d2c22186b31f56445488184bf04f5110e5e893e517b50ca67ca9071219e439482790df032602542378053097e0ca21d1cf9f1ee23dec7ca8fab00663774029819508de49bc3fd432788060b3e085832684fb09f41678fa8864f477c153820d042209bca9742cf821642ea13ec27d081a100c1f48327059e08348f7821104de0e8c803811d21590e8e2e583a28853047486043a39e9a444c871911b097e54841abc46f2acd0ce625f9566864f064c13e840d08063d348899101014e12fc16782672642083482d9083049209bc0298095065211bc88d42cfa3e609f608b90ba84f70d2c5288bbd17764d3498b42558b4e06ac2ce4253a7ea3622126c7b30b8908ae9ae84771ab908a60f180a2842b1cfc5c242039912343c66f84ed196d07161df8ec082cb07ac1298228821304240cc8193033e3ec2084c1090322066c7b041099eae3d4a072c23301c9032e9b68d0a818f1bf497e40c3881217ac1038077041d026e0d7830924c5025eb0989c4808f011c1b981e11c39023e2b18c0a80d301a48074031805e00c47b6408baaea081a036c0352a2501a62c29112808b032c0c24043a4da153c2a689f4802b4454359907e801f0cec9a88da8800f3cfc007943b007e2c547e380a900a2477c153800720c6090411c93211dfa412c80f816103d600c40128037282e0dd439c879900b224b40458044800f0a9c01f943b23be003c58a8fc7006e3cfc003909123de505c80f8375008600540498095008b011474d4043801e3cfc012802100523bf474d909f012e01941d38206802b00c4054805100863bf411e904b03d6255400a878d00da08540618e9b00d201160828ff4808702a40b08842800f0a9c007943b007e3cfc0038b151f8e066c18d82750152010c74d81051fea0dac0ac8095069626dc90882fb004a412c11e8efc8087066c12780a900a200b40108093104201147fa878b0f1a1ff490780c30212058485b8efd106e026484f806514be11448538467216100fe007943b1e7e3e2401780a7008606ec047809b20c6477c15386f7053208f412280bb007e412c7e390b700a6092c0cc80c71d3600840498165038a0bec80f8039042208342e5826f217a1954101878d0f724d0402280e308de11ac1f484b9214e) (q (ReplayFast.packedGroup 6 0x17cc2e581a1005e0fa41e280e10276019e05584c304f901360128069001222742f285df23de0b2c168826d001a1584061804b006a4c4c11e8239047e09840e0847f27d500260348025022200342b080c3007e037c43c8117001218cc3c5932106d6418c85384c304dd002603480c3007e003401281170bf204440fd83e91c560844a0882a9217a418c85384710342130c00480e700ce02543e0925320164d1409e400d80d2030c01281170bf2044401f83e903320134715889d001a418c04a8ff4801b023485390b708de12fc004d547001a0022046c193033e3ffa026c199009a10fc03480c3004a17e4088803f03f60fa42e585e90bbe035c15183bb01190f2602780551dad0f1e028925a84c31bec1c7806c811b10fc0468ddf2002403437d8261201102360c9808d1e16539478a8f131afa12fc13e86fb0156233c76c408d8326013c04683c721e643bc2379568878f013c21f844100b243fc72d90fb0df6098623a8bf08333013421f8069018617e40128111007e07ec1f481990bd2177c2f280d705460eec73891152206404487c8f190df612fc0c98377011a1104004910f08ca2fc20ccc025022e0f1a026c0690186009408b85f9022200fc0fd8035009a066413083c5078f504485e43c587d2179473891152206404484290f90f1a12fc0c9809506ee443c233800884c301a40128117007e037c01a941d041a084404080850f26160486341c18c8e15ba0ccc069004a045c01f80df03f600d4715932104c223a499c85e90c6617942c982390482090c6ea80d705461e2ca8c920d06be1bec3c6848108b61a54206842e819744dcadb404d804a01a406582a301ae03342ef85e90b961a24061804b0bf2044401f80df03f60fa401a804d262608e4133823f047a01b4154878b0f1a191c1ba8e2125d20cdc9f7846502760f1441885e70cda3f6caa58fb4827717dc87740e19faa3efc76c8b471fb101362e586892a320134aa7814e809b07040708199009903867ed8fbb1fae3f546e484bf08de1bec1e49515105a0f1c7ec404d805e0144055840720a643bc8028e5b0df6545487d846b06f220ec02692530276038404a82a9264241e2203c46f04fa12fc73590f320b21bec1bb9515078a442c41683c7864a0de213ed56701c5070687f911121ea3f7413e84bf078e02aca4f40cb8bf2009408b8211007e037c03480c3041e586c04280810222032c2c0859e827b00bc23784bf11721fec80040cb8afe42e2034c025022e17e4088803f01be07ec0f8803d027a1dfc1088e2d041e2274a088081010a51941518d8d10421c0c3eb8413027219240e0857f153a446c0658069222d032e00f80cb26da101c68347d78efe1f5a3cccff91e02056c7e5477f804a07ec06685f9006a00741e884128d674f742cf45f9823200922fbc02f20f23c2c87d900504a211ac0c98b468bd7440c1e390f889831c6427291070de21be417d4025804a17da221c6ff0e02329a208c7072c110e8e34288ee86af145c1a5c553096d09ee89384b484df33845df8279151101661bb85f0804b00d40fd827b000e0b8c1068799007e037c3c9826f010a4d8c99082f105da048c922811d03e200f420986c90efe00942c080590b4a12f410191172b2e446213dd1f304f50bee9bc941484f7001c2ef86330c6a17a40619245023a00fc06f81fb03e200f401a8267264208349b18d510e7202143c9858106ae0d2c17d805980b21ee490783a3014e20dc83a900104f6432a1d1cf391e8209ec796405980b253bc7924357888605521a5c007248a00fc06f811d082200920d1c1a305f712fc25e90fe834743f42619110817302e426184bd21a102e686984bf21cd00fe01a803f034603fc08587f1054e02e414a820d29a60204137954901f5068e01f85eb05f638ac1088e2d041e2274a0883a32b3a02042fc8111022e23746d68f9106d6068c7cd8f731eb60d2c26041a386d6068c1ab8f768347068c7af45f985f617de8f9821086973d9c7cd834b1efd0d5e3598bd506ae2f6a203d3170d162a8a17dc1fb007e101c17d84128be300cc237927085f707ec2fb878b006a08343cc808504ce354420385f90be20f443bf8df100da0bea2fbc5f7007e00d492291ef059e0f44a6945f7880e07ec01f85f70825101e01f84070232048c41145eb807e17ac203811902461f5c411c2a723e61fe69b4952e8faf38aca0886c88f171c5c41045eb807e07ec01a8413288a1b24715932107a2566a01fc04b146e00fc108820f010202143c585830ff2208c37687190afe17ac3eb8fa690471fe401f889d0422208614a938a8ff300fc3f8c2110f5303fc8f9478b807e08448f9803f282222747168e2b0186044407f81171f0a3d7c01981a31f563dec7b88f9508de025402981952445068e7c1834b1eed00fe0258a37018600d42f487a90c6a17943c5803f041647cc08880cd01b6068c2b088790b4a1f5c7d282031a261584171829505b20c6c46e86fd2b3647d43f58cbd14122a14663873d0cee1fc4a3c8bb48fe332f41958333207a2da4043813708fe366c3c047eb89763e123ebcfa50b0a3d8a0d1c03f0f1617a48f98111041617942ef863500961ea451b80c303f600d40d187930aee3e9a3eac70727611ed618b8d6a8f5b0c64901478d8f02566a2b7d2e9048d10be2f288dd23e6036c17185e9052a) (ReplayFast.packedGroup 6 0x3d7c7f98fe11d0a0c6490e902e87db13ec2a3803b006e144c43c80e10ac2030476243cb86f6248449381bb037a0f141e3c037006a144c09643c5806e00d446d83c381ae04921bdc4fb0a8e00dc01a929d090622ac424849f018249742a384fb253a0de674888b286ef06449924329a9463e2a193c943256a24fa192d29d0f0e54ea188c54f2a750b3e92682cf124d0be63878732859f01f4167863700e60a44490807b007200dc1a08987121a23ec13c9158859f249c9ce807b00e600dc01a852528621de2165c7a51f2509be3b386ca84c3154c2ce42578ce639b2125c039006a3aea0fdc5452975070e2158d3c834713c4928419f81723e5a0ccc5ab0c1217020c9c2331afe0c4437b829b036e20cc6ae41918e0e1c24483413da29a195209dc13b027a34643138c26827b186c3078c208277299454c860d153d045e75b94912201039e37b86ed0ff21802070c0350ad102d60428342814b0bb406d80068117156c25b406f863a524c72b93d480db143caa0406b80d605840ad8f2c80d73b0c0ac8ee2809b18a468f91611a6500fe2938b7d218100be01793ed09ae307c3178a96805f00bc61894f7154900be26584d70c422992012c47317e10036238846b221900260048207011601dc107800d0e2e00d48f9829505c603fc3c5959b23d6255a006c0090116081c03b820f0e2e172c154807922aa00d400685e50bde0be4012829505c60bec01f93dd005e0134a1d80b5023201ac854911101c23e92035d113214201661f690fc805f0024103803522aa01e400682f9011601dc10785ef052a0bec38b93dd00ea1bec89382e3004a1794b119213297a0ba408c806d22d209849eb859f08b601640178d2517fa43ca02cc45b222230d4609808f1a0a2fd45f293ed2389013610388870f1500be2659112804b00248aa820700f2003417c8077041e17bc2f2808b2c4613ac38b8035052a0b8c17d86fb22d60092006c0090116081c03b820f0e2e4554b119213006a0b3c2ef800d027601bc01f802f09d6130438b85cb0552022403c8075009a3d8c8008ee32022377c25f837707d6013c23780e10be2388c806808d1f6a15fca87912f00d623b2026c4eb09821c5c2e582a9011201e403a80a5009a15fc897914b00d6016425f954b0f824d14073846f24d636ea073d0f907d617aa02cc5cb1f563b1c7ce804f07d601640ca81911f2a0f0c7ac404d89d6167c02684bb08da300c4a883eb1b763e72052c2a90b0616142bf804d9f4e446478a84bf08de013c6dd402f806a0024045820700de13ac01f84c100f201d4b119005005e160c2c2857f21fd00be0048207220600d4045806f007e13ac260807900ea00bc238858121fd00be01a8009040e01dc107808b059e01bc01f8f9f2c4640140c992131e16013c017800d0bbe1c5c154808922aa36ec3fe877d078e1f4c05280a71fae070c9448f4702ae0c9c08b804c80df01bc073800901160aa4b1192131e1643f4802811919e23d1a037c00901160b8c00492132c460034073813d1dfa01bc6ef8009040e01dc107803501160b3cb1180890552177c00680e7027a013c0378f2d2022029c237877d0342023480682cb05f64f72037c04f0012588c04582a9040e0224909819908de01ba0ccc1930efa029c79f413d822e046485b413ba3e60a9426884a681cf066401f8009011647cc08b8f8a801b00248aa800d040e01dc10780350116588c90980e7027a4c4c38b91f3054a31cc3c6813b2205039e0068009011645548f980ff1f4209447bc406b89d60a6c37d82fb004b449c3598b7c801b00d4004820700ee083c04585cb004a00340358009011647cc08b8119218501be88a90111e3204646788f4e80d701bc03582a9097e039c3e0934507960dd4acd400d804a00241038077041e022c006931300d61c5c2e582a922aa0974128819f097e1a3c1f5907120ea4914639419f84a200248aa907f03330024045811923e500960128251001245547bd825104ba00248aa94fd20e100960049155004a3e04085906a804b093c7d594fd02164262006c009040e01dc107808b05524554b1192132a3200340cf80250332042c08690c2833f067c12b82511fd23bac8238cf102323cca0cfc19f0496417c7798feb023233c479b419fa1123bdc7f7811919e23cea0ccc00922aa00940cc400d8012081c03b820f0116172c03c9155001a009401f81999eea092c7c0403f80121ea404540258012455412e825704a23dbca7e9042801b01bc03582a9097e039c3e0934507960dd41bd843d221e095c82b400987d200fc06f80250bf2045c03480c300120924107820d0bd2177c2f280d7001a1e2a09ec13d20f6095c822413d8496094482a404da432032ca87400d8552172c037806b001a543c065819904ae094409e823920f241fc0268fbe83333f7c88a804d220504f682c8fbb20a601360558328801b4c4c90682571c19002603480c3007e0fa401a800d001247bc44e82a90b9603840268e5b0f19013601f800d001247bc44e802500d201341218241022215842d280df03f6116c21740e18342130c3d19564809b013401280690012227406b85e50bbe045c2e591ef05520b2c1688111001a1584061803f034217e40fd83e9006a495ca878261019603841dd843f0346039c3dc87c1064a4d14ab290fb078a43bc1bc905281c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15fc2b485e70ed217a41f4803b0c76172c1af8377121a4564a198217022a3da4797901b014e0684a47846d04f90dde01a803900b6019c00c836706d24d6401b836105aa164c1f6807b00fe15fc3ac8569037617a44b7824b08161164472841f0a961624434886b103222b41bb895b224225921bbc1910e3d0d7e0dd896f11ae4a941af957e8033016c1768067084e1d7c3438019022a001a1afc1912325019e02d82ed00cd042602d834511c6236446d87070e4a120c1bb88ab1152212442884cf098e008495940678bce164c2b485eb0be2086c10b906300f60fb403f805b0afe1da41f48037002e09041af82391aa2053408490bb0c76172c2fb80671f1117de03d8017029a1e644724067806e00e416a803b121a1e941588fc108da019a2f5c05b084e17ac3af45f18072407a2f5c24306e5179e2f5805b006a0bb42f38e848bd7164c1f685eb00fe01ec01a81210afe4a9474f45ef80b6109c12189148bd70fb42c98fb30bd325b4a8e45e78376016c01b80350bce0bb409245e783764a3402d8037006a53c22c9c03b006e164c43c431180b600e401b82e70f5e0c422ddc0392041164e1f690668af30c5c406424b80b6092c1b190be8adf0304a5e456980b60bb41e144d78d021952265c3171c7d11c629e94ba87db0fb4232c2ed00b50fb629083ec8787016c01b803503ae0f0a217c48325cd101e29183ed80b600dc01a81e502590f2e307927286f30a5c6d440738c2201ca1abd0ed205a174486b43278d021d7a12cc63b083101ce382825880b7016c171807284b319c43458e0680e701cc49340b98e7a51f2039c05b05e201cc4c6407d81723e62039c05b05420a9403e890d124201ec00b870904b201cc49f88eb0c4a1c844558875242a25141ab8943064e01bc2d5867b122217144948d7f072a15ec0a74357807600e423240738d0a109c03d80730a360de4b1486ef1b6a06ec1ab896f03d20e548de86eb0dea4a941e58953265613d46a043cb807600e41e586070c16189430088f487971c2439088ab10ea172433d893684b32434384805b054a0f2c1bc962906ae0e5412c88f7126625d4312867b1c2109661ca87091242096470988f10c5609e47024357a68e0d5c8b243cb80fa25221bcc037006a146c1e542598cee19e4497407d87da243403e898d00b600ec01b80350e1209640dd812103b225bc2a384fb264a1c8c2b088ab10f2212420a839524a2257212cc0d7006e00d409385210a26257438484eb0e4622ac424896f0a8e374c12c85631256540c4b042598e4622cc3f0858712dd01f6486825906f210bc4728035007601f427589210e120c642388355103a22b4203872088e313ac02d8037006a06ec253407d92420c64384807d00e600e401b9129205e22d40de87ed12de0d3c290829120320ac47be442f84b223ec4908279130d10ae290812686f30fb44c6425987da2634486837908e2125c213825909f625bc89c842a84b3135c384807b00e600ec01b80350996181c3198973126210541ca842f227e049c4bd81e904b2185a26bc4d711c9132e01d8035083511c648688e508e2132c26bc9210a9e13ac290912912de134645981bd1d21132e24b842700f601cc01d8037006a006420a8395085e132c093442f884e0304217913912dd11c647283ed06f2243402d8037006a24d447c81f708e2129c213807b00e6132e89c81e888e3016c49080390a4204844b781bd1fc90de64908379063223921bcc497087e10ac8b28701121a016c01b803506f211c4253c2a5024d11c62758525131a239489488ab2a5600ec01c898312fe119634b92608857148400c4379921a016c178846509d61484289812112de11c447d870b0a9a18642158379225111c64b7807f00f600ec01c803712b6247c47c81f71eba3f8c26185791fcd119621f8497003110be27d8e531c2d10ae49081bd123e237c206c67b1b09068e27894d50a9e068a1f6c2f100b50f2e06d8126878f16ec6cc437b8cf616ac8bf4311807600dc2899466859f0c54b0b405b86222484167837b12de0fb41e3893b00b61c1cae888b30fc210ac20688d9037a0f2ca37440d806e00d41e1896f1276574445a87ed0376045446e943b120a1034488442b86f601ec0398037006a0384215812c878f0dec493807b00e6144c1e380e10857035c0f443ed924e01ec0398037006a146c070812d01b207a21bdc3111292249c290837a859f0c4449382cf128e0f1628d837b81b60382188c2cf06222632192c849099d0c46192896f1242125c4938039006e00d429080e1025a030406b81bb078a0fb4278929d06f63e2c81088ab0562212418888d087db249c29080e101ae00d401b812d007610ac1f6842f10f22572217c9210ac20c6c0b88783122d10ae06b892100f60c6418a88d3052e05c46d443ed8376249c490803b006a0fb4203c60708350fb6a8f890c878b00d401b8927064a25bc290812d03760384060892100720b54920831b293a0dee278929d115622d442487ed23b254ea192c921124e00dc01a854709f60dec0dd81bd078e04941e280c106490dee1bd84fb0b06249c1f688dd24821c0c99283cb807645947f980371ebe130c203437b89f6160c490892706f60f2c1f68191120e0ddc39188b50fda101c06b943b1226103618a831d06a1101e490803b007200dc01a916511b6) (q (ReplayFast.packedGroup 6 0x6ec8788b9486c3099ca204325919e018c46842f7815a2d4418a80a517290af63b58f2883bf13ac0ef40ad986a00bc15e80ad11f20bdc5a883832bd20c446118ae11866304c60c89e70cee04dc3ba92a32bb601ea17bcae10e1257a417b8c22857b02b40f6cb51062e279a056c02f186a02b447c82bd05da07b217bc31118663004609871f0cee150497a42bd857a1c2438f82f7180257a41888c3306c2304a17bc8ab103221245fb8c0d0a82121492f800b121a0c9215ed5e906222b7456d85691d0d07b627581d701ae04bc094915523fe50220efc1df2be902b661a88f9120a22ac61180ad03da20643a7874d16a20bdc6008c131a7a364c967841f072a298c5f740ad91f202b40f6c4eb18320bb406b8906815b241461188ab11f62d446098c012bd2241445588a90e121ffc14982b91cb20af4424874f0e9a055c1888d93259e02b4242925f072a0e841cb81ed01820f0c492884e878722ac40c855d078523ee40c88490e9e1d345698ad711f6364c242925f121b15741ca80c1078523de8ce8c0c87070e0c47b89da9213308c9d68c32920f155c0ec818723fe04a2482c7210e122b822b4cad30a822b5a192c8ad115657a418883250eee15a45f980b917c123ee5698add08ca2b420b3c1bb1e86059c0ac8f051fa6484c58a812691f3190c01788eb0676438a47bc54f0a8a2fca478c6a10d46021a475c8eb11e22b0247ac55703b22d040c3921323fe049a478c8eb2b862cea475cb51063a2b823e1c7c32a0923a62a580c68b7713d42dd48e585c6237a3e4c7c90a71238e43987ab0cb1237e06d91de91b702fc00e48d99346151456b48d791ae15442a58be491af277c2a489d891a70a9c37c93c90f1516e603b915a864b0c942dc8be691a3156c258848f23c5110677e90b10882427a467c55b096247e425b47d38ab6018c0c581490fa5230e06e808b23f2197a460c0dd287522e629f91a0916f06cc27448af98422e34a8f8ada8b431bd437c962a84f7156caf880d90a3207642d088ed030d005e00b827a9143005c4574843802e3712260c01709810bee00b82fa8f1b005c3c64793802e1e4a023c017008d20f600b95889077005cad7400f802e003a41bc0172a3520b600b95cc9053005cacf4827802e566a411c0172065205600b93ce8ffb005c9e84613802e184a3fdc0172b751fe600b8e828fe3005c45b47b7802e1eda3edc0172ac11f5e00b8e1c8fa7005c67447c1802e508a3dcc0171c491e9600b88268f47005c6414289802e0a223ccc01729011e2e00b94d28eff005ca38477d802e514a3bcc0171d1d1bbe00b94388dcb005ca2746b7802e2302069c01701a51ace00b94168d1f005c4e5466d802e4f5a324c01726a118a600b93548c23005c8f3460d802e386a2fcc0171bed0a0600b828083bb005c0ee45f7802e22822f8c017235117be00b914e810f005c043401d802e00722f5c017224d17a600b8c9a8bcf086c6ae45bb8ac635022dcc67b0cee2faa2c9c6730cee30aa2c4c70709e235122b4c5410a9a2f8a263c67b0ce62fa2261c70709060a4c26183c7878e16e42df86e489871c1c2418d590e3e22ac42495d70b7a4942232c61d0e9e0e7c20386d70db23c8440a44279b321b64737440b81ae374a0f7c54d073e103436b86d91e4207ba203d2cf18ed0fb629181d921c10f1620f95008787018c531818b083e4cfa1c1c54113b90dde2ae94c882d3158c0b4925f1b96211c0ae93b282d3058c0b4881286d3575c2de800a86cf19dca5c42fd862a0a4c18e8709291a3abc17e82ba86c31504743435f8e12031a192c6790cf6307a188c73d18250bce119932726b909f61c183b084971bec10dc01705e5068613c86b683230e7c5c341098aba018c0848385071e2c4a084c01728aa0074185945c81c30b0c13340a7802e506202dc7670d89005e02d801705de005c203910500b646dc952407f890657e203dc2ed00771dac7934017802e23ea01cd0a92042174c86140378cf602e201ac75b06e500663b5927e802f249c1f6896f00b60bb41e2803b09d6005ca5e9241290e03044c6949d129225fca0287db099d005e01d851309d6016c17683c507da25bc4c68017287603044ae890d225222ac1928948802f01ec00b805b05da0f0c0a6803b0a260fb403f857f12ba4a9401d8037022a00643ad805b05da0dcc01d851309d60f141e183ed12de0fa401c803520463a7c10d82410f32042201bc03b131a13ac02d82ed003214f41f6896f006e00d4b00812480770fb402d82ed078a029c2f4803b006e419c43c40a780b60bb401a8037025a0fb403f807b014e0c442bf92a50495029e02d82ed01c2030401a8037025a06ec1e283ed12de029c4a3819112b6133c42488691b2a25920c8c05b05da0f140538947121203840608035006e04b40dd80190a7a0fb44b7803b10f215842c488691092127c240814312fa07dc2dd40a780b60bb407080c1006a00dc09681bb078a006429e83ed12de00ec05388790ac2162443588ad2252359448240a7832206ec02d803b007200dc01a94332152408474e8f8b06ba086c84991930562130c48340678906575a00cc465078a0fb403d80390ad2164c2f485e700ce006410e821b014e205c0909018814f00e401a85ef1849006601a803900b6019c00c836706d24d6401b836105aa164c1f6807b00fe) (ReplayFast.packedGroup 6 0x2986525862516f5294e34f85fe94a3073c0964a378c0e13ac47b871507ae441c3004a09865e35424fdc06913b927a61cf8ba28ad34cd42b48c9693c3039c9dc89df906a0ed24eeca3f0c4a2caa3c4c73b1ed61e22113c22712a9276604c8246929f154c4e948c58d0e23120ffc1ff17050fc61f88ea48f3b1e744a78eac93973a6c1fa90a6937702c46d449b78aa2151457349a396e615245ab47878e121c8c3c384270dbb1b7424e498d89ee13f46424987902a17f2336c2ed065e1adc0f0866c8237045408d836e930702bca32497f8ef20632257c5eb095d25f639d8d2a92eb17ac4ba497b8e762a8a4bac83b28e525ce27d84f1189525be716958e92db267418c8a5692cb144ca9249618e7e2d9a4aec0ef05a9256e64f84f51919256690389fc92ab019412349518dee25424a9c0a50a4d254637495e0929b158c68449498c0e56aa4a3c079010607a24a2d1a50165250e3a191388833002420c493f8752034a49ec6070d0a0a04367461989f61864650493b8c16189454784fb14fd24de2a88c3c8c33186453e45f18d3217c2496c92d151901a60348935925e2a6c30c8d1a926703f416a492f8c161894550492d8c3233fa48fd43f283d1fce14a87f2922b150c4fd491380ea4d4a428c67d0d2e1b12034c8e500d1202e18c89bc899317ac3e04069920e169c405806910a206dc26448518e2e20840da84c99266160434e891280d3169c483880b125e247c303892d0e4622ac42484c91266245c49393cb0a8e49441ca8069082d13262d389071016247c49787231152214417182950e2e0b6c06f8915122e249c1dc84c892271c5c30389130bf524ce1e8882692631de404382812bf924b630387670a4224b2497c60709d623dc3b3892d919e1a74a94492bab7231b2493ca830c4a32a247bc8f7124e1894494d3d9192d249e53c84f514f523de94384f109f65602467c6070ece1484acc95292a8223da405c7170c0e0f5c079880b119d249619a8337010d248652b862517a5247e3838917a78a336248ac60715fe244e2d98826920b15642f584b1095e0eac41d44c7920a131c60e4911840e049a484cc0509e22fda483ca610c5e188c54d4905898e19d45f348fb8ece181c3418e1f106e077a47cc75d0eb61b1a47bc69f010d0f5634e83d50bfd23462a18c4a919f144c80b91070bf61b34ad243c78a9e0f1a2ddc53f0b7522be14d832b1d7249e22d3c5a7109f189430e8aa6878f120c1e340f781ee1302405c0f30c0e050c1eb86f5202e2bfc2ba85730416021c025947e900703048f947fda7ba566214ec29d28d91e2639d8d208b7b0ccc04345a79a4a18ac54d4569a66a153c50e445786323c8a1e1c4910ff909ee13d80a5180230cc4848905115621d40b38ae10e12308c13d83c305da50ec2f78e13242a16cc1cf8c2f26ba10d45f743c39866308c2948c2884f709ec5708311184630cc4f38909172a19dc18c835f0a8a304a1b3c2971afe05242f3427b95c21c240b38c231866242413d855b1866037470982f7872a005a13dcc01120a22c445588750cee09ec03182f70d12095c2ae80d10bce30ba17bc7851d1a0d9c13a80e5185d09ee5f781ed873e17220b3cc35015b2b8405682f702ce2d440f680a513ce308c38486fd1802153c13d8c190e4656cc455884918260da62428368872f16f4aeb427b9802279c611827b09d613c460581e503be0edc5f7839f072e079403d82ed2b7e19b40d78fc284f709ec18d807a84f7279c38483c3115609ec38f43c390120e5c17f42f782ce02b447582f715c21e6c5a88c2313ce2e541e18c1b037a115a1e1cb9513ce1c2418883c309d6115c0dd81df17de19ec2a8827b018d115e1cb91e487872e544f387092252371c45581bb0a3220240ef82ff17de057c33d95b283bf1d9c0ef42f795c21c2417b81670f361bf4056831116a2308c60089e7172a13c42a78c0b072e585c40587e9115a200c3a88905249652343398607185207c46178715298d0e5e09b8c1285ef059c3cd88eb015a2b8417b89e7172a373c60d42f795c223ac3b387090f361bf41888b51184630044f38b950a9e371cad984c3037619ec6058bef0a1e077e2aa85a682cf059c05281de84f7189453341df815a059c0ef8ae10e12308c6008c1918361c8c458827b296e0a2c3b48a670c4a07bc5f7953300c648ca13dc1cb03b63704ad587f10c0e30bc33994b883bf059c05681df0ed209ea0efc167015a2b843848b511846300414981df0aae1da437e83111b4e299c61786250b5a1c7c455878f090a304a0b3c8eb015a2b8417b8b51172a059c1cb91bf2b9d0e5e18a855b225243c445581bb1012470417f42f795c223ac056870906222d446118c01172a0c5417b8c19183644a48788547115606ec73788090cf60bfc5f7813105fb018c2ae818885ef155c3b383150dfa0c446d38c2f0ce60bdc1af928f0ea218943c487e905f90bde2a08c1282cf1d9c13d40ad986a00bc05680a515c20e5c5a882f711d6115c2758167078622ac482416791d60cec05689e1115e036c321816688af23ac5708709072e2d4417b871f1156202417f88f70787202417f8c3313ce2e54b13815f2a3d0e5e01780ad014a2b8405682f716a203742ad88eb072e13ac258808b119e2344378845711ea0e863b69146872f1c242ad871f1156202417f8131030e))) (q (ReplayFast.packedGroup 6 0x11439d8a8706bd301661d84f5186d284e3848721115a22ac39d86fd0cea54ac05c835f0a92284a4c6c483167524264c689089807300c66384ff1809300e27b8c2297fb316c27a8c4c97d3036c32f86f11b692e26211844a939b04e420a49c9808a27345c48bfd008a1cec5f489c897fb2b345fac74d275d2fce3848beb808a382a5f4c67317a52ede39088ab103221d406d9629242a2eda5f3c31317cb550cadb4be38aae076428c934f12212f6e0ec8dd32be214648fc808a97ab1c2402287211156095c5e94bd18e12382a59dc06316752f1e38493c6978331dc9a3839510ea20648e89395176f2e745e38bb71e122f0a5decbd317771c245c6c045278d2de681d8b2a96d31c2439d80c6968b19d41af480d901a328a5a1c6850ebe0cecaa98e28937b1cec97d8b5f062a0d7a4dbc57b0dde3b7a039cc6500e631a24d5c9b7134a02e44d5499f86320c544cf491f93d6250c4de427b8e3a09ea3e9c0dd0fa502b638e80ac90030c5440041ef89f607ba09dc91f027501be382806e8e8b1b543a248b989ea22e2429c74110a5066633b819887db155c1f6406d8aea01b21e4c0510791110e37e8442967f0c1c91842cd859a582a59ec48d27912cee2a38d62966732749b244cd87121332596c73f2bdd20a638a8828963b1bfcae043af8e7e0eba442c70b11091ee63a187b886a7152c1a945078e22141a582c5472b69195e3388656827f067409f47738e761dca3a2c7452b4d2bee3b3952895ef13dc9e949f98ce64baa4accb330cee19c4593480b92b213ec27a89f88d631ac44058af695572aac18b89a095ef1ac459f4af596c60c545d64af386320c544e04ae793ee101c5034add8d0a36d2566ca2906322f4a4e4cd5906be2b52453c9c9114d2ace578855113692a1615280169493292460584f11801298e514854519dd298664c854b1405292627b84fd191928de4e2854516e128765e0853f0a8a2892181d1af060527ee4fd854f0a8226aa4fdcaf50a8a269a4f6c9af0a8a2c424f0caf90a8e2c6a4eed2e11a3a32624e8c9d1142e150c4f949d18a8a154462b49c9875220ec4dfc5eb2a6d256e20880c6927b1bf43b880c710221b5c38387090b822c1a498c53d095d24ae56683191361249e524862516f1248606c855b030d24562f59308919f233c4df83191689241e3358cee91ef287418c8bc6919f0c5418b89d08dcb156c56e4045919e01143728aa6919f18ac30e8a9a90df04b415595628f131dac2b6c1e50ad910f63c4843d15ed1e2627d84f515e50ce634889c906711d1e3a38a030a9a27ca3a3c54f0aa2310219cc7470e9e1a4448a83388ef32c6c2a589ae8dcb1894692451b873e068a251c7070e122c1a155c12f015e04b2022c935120e011415585eb0f160ea4a6642ab80d2181cad58907008a128c34e86e5162a0cec531828d0bd60a9415095370a360aac05185770eae17b420d811d143e4f2a372c045120e181c2f586850d9e1d6c05144a38c0e1a14362875b082f17ac05143d5835e20ca051c51b0962146caf9883a808b011448380a30af60e9c76f860700c6157455986e5024204748cc841a85ff3544aa18340808b24d448380690c0e0f54051890727c6241c05186072b5624ac03484a3050a4c84140824111ee0bfc1eb94a9076a2acc00e8417023a051402242ff94c601a4208872301ae1de44558185101204c44fd892105fe2982251c6072b56241c4958a6328921a143678753119e27ec4938c39124229843849129062a0a4c87888ab1cde396440488490f12585c2519251001621ba495c6072b56028c483892b00ee01d449842ff862a0bfa47bc0690102083430384eb11ee28dc38a83d7036a17a426f492b8c0e01a414b891712564eec6d483d102920072495c297028e550c0d4823d1c95245e3c18d51028e08bc043486b8e0a2c9221ec4f116090f1e4ad84fb2799028e3428907078e01d403c893d0eb6028c030846308be0e9c21e40a3920e0f1c303828d074601e403a80770d921ab4ad58069068227746a8823d009621ac0518121022a50ea467c4eb00d2181c47b871507ae2782435c41b083a0f441da43c780d2181c48383c7126a0f5634e83d526421b22406c67b18811e262df892a8b131a144aa414b80361e8c314822f0296021a1e3c06915f6104434289070dfa181c3c489490b120e8c5738b15119e298c2b092db13f6249c48b892114c20c64149880d09e20f1c677458995f623dc4a4878925b62a14493891712424f2c2c481a3063206f443589ed1b2a16fc6774b15852e2bfe14082392a85277696d89210632277257dc90700d20aac49a44938bde50ea155c5130c0e0f5c2f482ab0286021c076869f102a48b207ac29f092603d40a580be95cf1d9c9564a7b89f62d7a49bca7b126d24a6943892895bb03749df4a8f890a399249bc93713fd24ee65784fb1a1124b658e84fb15f5186649d871d0c3224b204dc09b035e36b4153492d951e24b256dc3a90d652b5e578854d16012b4e636854d19512b4659184fb16012ace0538a9f8d660a9a546c1b7036613821b8c1cb06e10aae38a83d705552a1e5438a070a9a27da543c54f1393154462349c79392153c2a689c6950b4b6c2a7892693bb277496d4a7b8a9e15344f84a6380d2554c312892114c20c7451f49dd80d224849e58927037a13ec53090f113b9) (q (ReplayFast.packedGroup 6 0xd7c19c8b448e371c2439088ab103221d418c806d13ee549c50a87c7119d1bc603384990a1e15a44a784a5008a1cec97d865b25aa0d7a32dc3190e35129637884a5008a232c32d89c6919735245b446f18cb6129403384990e1201140368e8b10ea206437888cb242a2e72465d527119e2f0c3e3c297191e04c46d446f1a42a2ea232dc499094a011478b80d70f2204c4455881917464dbc5d9419187360642252c499129e019a24cc4a500ce1cec02284990cb61bc493b835f0ce619d462d84fb25f51bc602284eb01b6274c6c5853d14260e5481d8c6c8cb7126425280670e12011432d83190e4222ac43a86f10f8e27f44f7952711ed1f1e18c84fb0e372f444ff46f1808a13ac06d8d8b072a383c566465b8e12196c5e88ebc8cb713ac06d8d8b072a383c5e9449980ce129402291bf0cb61c2439088ab10ea1bc438d84990672316a38dd215192d1bc627d86f08cb7196c18a874d0e12011439088ab1112206443a84a500ce1c7438d87c71196485462d48cba37e549c5b98743052e3394618842302621df4189801b078608944658ca08f8f46fc5f58c968e37129427d870900ce46fc5f58ca88cb7129403391bf17e63af2252c4a5008a196c5e38a1318d9196e2528bbd008a0c645e38a28894b011403391bf094a196c3848b8d18d91bc639d92fb120d196e39d87090cea0ce41af8549278e325a252c067177a1c245c684a480e729bc634827900e5129618a874f094a31b40ab9129115620644248cef033b121492f800b191e108c2998029015206743e344a5a37e32a219cc73b0cea15341af406797aa019c19c84a5008a196c37844998e7619cc7078499018d1bc637886730c951bc632f87090e4222ac39d86f1018e1c6c27884570932383c505471b9cf232a2378c319140e13c4508465f83b2102a32dc4a501b613ac32f848f0df21bc437587db29f112960228709094a382c49444a589d61c2406d958529f24c7c601433980ce1c245ea80450e4222ac43a83390d2a129438d8c1d181a0c645dd84f10cb627aa38dc4a51186019c38480450e4222ac43a92150c9732a42788cd88673019c2758bd5008a1c7434284a50ad22fa4325874b0671192e38487211156202439d864b062a0b3c1af86730cea499409b8c548c971c2439088ab10ea1cec37e864b09e21c6c18c952b08ae19cc626471b923e196ea938a0a8c971c2439d92fb018e0c6470a89fe8ad31a1406b93e327c223d2252c0670e122f5402287211156129470586fd24760c64a958bfc894b019c38480451c16300c48a892880cf15a42528709008a019c325854f278e28a2325c709278e32a2033c56900ce0114325871b0cb619cc3388d248cb71c2439088ab0e76196a38dc5550ece44e44a18bd12aa60cec5a18e4302461082325c56900ce12943848bd5008a1c84455873b0c961a5432dc0c704ae2b32325c709008a1c8445588090e761c6c32d8bd1119e0d7c33a92650c96315409b82ce8cb71a1438480450e4222ac44488490e761bf414b898d02621e0c189831b044a196c18c952b08ae371c33981592a76313232dc2970ece01142c793c713e22854945865a931b1c2402287211156206439d86fd131a0c64a958457168b19cc636498da78e27c46478a148e371c2439d92fb018e0c649e389fe8ad3019c0ec80d71ba615a2325c6730cea2d5a2b4c06703b2035c2ab81870262129438480450e4222ac40c93c718da33bc6478ca880cf12945ea8067131a01145a2864b0e1215a2325c709008a1c84455873b17a2233c0638b5f0c962dac505871b198d192e2418b7b0e121bf43254b5f96be583c38d89fe968b1c240228b450ad34f1c2b44bbb8632281a5a2c2970e1201149e38ca919b21c2439088ab109249441ca8d050e121c84455881919de351c8908131083e0c4c573c23d08b5263603384a517aa011406b87091ba64f1c0dd940d137a1a1c5af8b73131a2daa4dec0630aba268e06889b6920f30e41af464baa72192caeb406780ce12945ea8045120e49dc39d89a3183e0d7a4d1c3191451241e252806724ee1c245ea80450e7619cc063831915cd019e252870917aa011439088ab10121cec37e80d7186e241c5dd89a3059e5034a9c81310376061c29e835f137a19d432580671899268e39d89a3168a2d5a61bc90717aa0c543848b8d16f5241e06b84a50e12011439088ab10324f1c14b890702621e0c6d48313047a3802483c9071863325c62d8c8f19c9241e4838cd8894b30ac2524be38aa6036c0ec93f717c530ae06d8c25a8e612344ba4c1d81b651cc37c86f10dd6154c28c84b7137e4e3a461c51901b626fc4614bf5863a4bfa38dc1bd281912960228bd50e36036c2ac8b3d094a307425844a5978e1c2439080db167a1564455880917ea005c35988d3094a043c46d8c2182620b3c5bd4bf581b62cf42ac849723720a5c00b810f094a236c0988cd91156206448394da8e371c6c5ea804517ea1c24022873b178e4c1c0638c1f8cea31b25fac31917ea28a238dc71b1243036c59e86b325da58a43e98dd302420c9238dc92117aa24540228709278e1c6c66c49218bd646f238dc7090e4222ac404871b059e503409881bb12411c6e2ad80db0e121c844558819002e0e547078b7b0ab6036c00b871d0e86230414b8d5b271e04c438d89071cc53076247801c981b) (ReplayFast.packedGroup 6 0x2cec19c86d9094a2c420ced21515f1059604595350e9a24840b2408b80ce022c9a58b0e8287267c555408b8e76019c1408045011650a4568804500ce022c39d8281285213ac06d895b1b160e545bc408b8116019c0228143033a0c644d689a5135e07bc4d3419d95922b0c56581ef1589050e04580670502011406d81650a12274c2458d8b0eae0e54567899f06320a5c4d78e0f038e1c0c495938f0fb603b40a1416580ce01140b28319135226b43ea89ae82cb01149a68bb71391022e0b2804500ce035c140873b28522b44a1484eb237e022c1ca893c82cb01140338165062a0a0420684d10e860a5c261877d00360f0c0ce84c7256a24b20cec067008a1c9445588751092206490a886b0339130e0228157098513465588ab5156e07bc55744c7a58e2be20cec15700ce01145c6819d15d5130e21e8725115621d44248819033a095c575419da42a2be40ce8b10881b035c2ad8017072a46fc03380450822383c59541659586059456542bb95a250a2140c6730cea2baa0b2cac903de2b148df8ac7269a13d45e0913f07362b02099ca610a8e153c51040e3837a201a055c1bd0b1901ce39088ab115a21d458e4067881a131c0338709008a02ac3788721115622d440487ed1856038c579813302ca153c0398b6282cb019c6908067098e103405586f11856038c0228af328920d7c93e8d35081a02ac03384c70e3a1bc461580e328922bcc37e828119ba32d45c084f1098504ce0338a3081c728c465a8d210a9e0c644a18709008a1c844558d350cee38ea055c40d098e019c37884d115e61d1c05587c70e12011439088b50fda22a43ff88ab109220240718c9916ea0a4c18e82cf224a523415d8351169a04cc0b281590fde54ec79840e3808a06f4a10951e81572bcc38480450e4222a43ff88ab10121bf45138a031442270427d85470e7e0a4c18e82cf224a523426182bb169a02ac0b292f901c51d1e38480450e4222a43ff88ab10121c7406d95352c52059c8a28a310e8e2cf45ba86b305260c7416782bb0262037c2f588da8e8f06f4a068b8089a31bc403384c709a21d1c51847c78a9e152c64c47479a1a1c240de80450e4222cc3f088071969134614b8067008a1bc420684c70ab2036ca9a91b9167a17ac25884eb021e236c09893330e8e343438484d10e411d1e5108a0d1a8e285a1b4c84906d11036206806718f51036adc806718f610340228067098e1c2439088ab0f8e203418c874706be1b6c43a8d212b5232d2406c87513e6289c50181ed8cf607b23e3c7c7183a2034adc8c7a901b0c6438480450e4222ac4068c5f18ce152c71d480d86321c240228721115622b437e8551017238ec67647c78e12011439088ab10ea27cc513867b0b9217ac1ca839b299a278a206c067173e2f3c33d840d0f8e253c5d6839f0e12011470847c7881a019c5cf8bcf0e1201145dc8c1d0f8d10360338b9f179e19ec3848045179210345d6880d1772142406d8d8b072a3842406c067008a1c245e4840d175a19ec27a871f115621d42e485eb072a0e6ca668b90898f019c38480450de21c84455880901ae131c2ae8063031604c41678b810aba018c0c58149136d201e27d858c898f019c63d8709008a1c8445588cb00ce035c3c88131100e212447a867b0cde1a546da93e3101a131c9b08cec91eb1c2402287211196019c4618cb5115621d402281ed1a41232e0338c7b119646fc0338709008a1c84455887511ee340464c867b073e23d247bc06711ee19ec69048f78a92232c8df80670e12011439088ab10ea23dc27d8ca327ce031c4838af491ef152446580670e12011447b91bf0e12011439088ab10ea328c4838b6315ea5432483d1bf0e860a5c6e1877d276e32aa465c06718f61c240228721115621244658067120e332ca818d00920f1c2402288f7881a3482465c0671196326464380451172324247ac5c91a01232e2ad80d900ce31ecadc8017072a1c240228721115621d42e48d20832f19e4afd940f292e1ae4a6f8251032e489a3e3cbad0e3713c420346f180ce2f62348c5411435196e92f890d001515a618c8315138901ce167815f0de1019e32d86910e122f5402287211156019c5f580730ce25832039c73b08ae28a2033c07300ce1c240228721115621d4a9a85688cb701cc348870917aa011439088ab1012157425280630cb61a1c38e87430cbe0e82378d1ed06a11a7e0de8d048d23019c039871d05020114033807317aa1a44384872111661f8434f86f10e9619cc5148d0509f64a5a378c69f0e12011439088ab0e76115c3788b0514491bc65e88acc8d3f54d4022869f0ce632a234fd5350e761a7c18c961506bd1a7ea9a8a068d231c2439088ab1012157403184a5137a196e06b8c21031516562a792028503143c34381df0ece250c70f913903a2078c89e833b0ae620dc37380052a0e0a04043919925be165434f8105082a18fa252cf491c1d12660ea955a8673121459d40738e1212940228721115621d403384990e76253c19c869500e61a441af83190cb62b34a9389f68d23253c543407386721264033894f0e12129402287211156206443a80d70f2204c42b486910e121c84455880902620b3c43a8b5d0e860a5c0a492150efa0f0c0394691aa4e323c6774569a42a32a219cc4a5008a019c24c850f0e7615a437886910e36)))) (q (q (ReplayFast.packedGroup 6 0x16c43b282ef06da078408a94bd238e057c308868112aa193c21a86b28237004411c8643039e103408a811a881b471c37b86810caa18f4350828887df0bbc3b2837287cf0bb41f383730eca190a1f3c3ef07ce190a1f7c643047200443a087650e52057431e82a30b621bec166c5b10d0217bc1c7864e826750ec1a14015847a0c4a008c015002200fe17687690ef1004600a801102660bb43b482a70dda0abc0ae81cf03ca149c01f415d85da0b341b7413380220bb409981cf03c2079408a8ab916fa1152099c2ed0a5a0052026c1170de1004617680150ed21de4008403fa3be04ca008c01105da05741458014802301341f780150c6200fc008404d802a0134145876905da0db427591b50dda471c1b981e1039e1ba437591dd0c62181c34285ef081a021492a87d5044a37043448e1907260e548a885e118450136026845585da42da008d1b50dda471c176876923ba2014318828b0a5a491c0e781e101fa103404287d5047a370470c88a1206e3a7477f8f8b215250cc00890be881b1f5c6e040b5a12a3e341589022809b0054318803f85da00543b4828b0a5a1a1492381e1022a1e2c8e386f90de61bdc59f8d9f0b12115412384531b8238641c94015809a0bb400a9155057900560268855016a1294293840d10aa4554103803f00ee01e469986a900292156176877c826751dc095404d8266046c05a804d0c86444ca008d3682370bb408d43e790aa18f2099c40d10d602d41db81330a4e01343b583e7227504ce27580b5026521ae20680b5185e20de17682f6881b53a4206480d88c610e2402d32123de0db2206c0b5068a103201fc2ed008a1c748aa82bd007d1fbe8aa815d857a05723ead5b706c91f1e0f2852716fa1ed617690c0816b02d4176804529d242ea3cec9572306389a3bec7650ef3588c72a47478e021ed2047cc13011e306a378cc0118462fbc8e28c12859b0a9c166812488ab0edc8ae84551ced045e3ce81168d1b429c93a8e9a8bc349ec74d4015802a444a28cc6f11a2112de37b8392885f20ec153433d867a428205ac0b5085e30d421784b7197614642778ce28ba34bcc2cf4519997628d42a792e325ce349a25bcd39085f0bb415e912f0a46455425b40b585da02d40aec52716fa42da05ac2ed016a046e42a863d22d902d63b282ed016a52f414a8713022a0464081837305920b6c1208e2b0f1a22941218db708b6157a05ac2ed016a046c8be8607144a279c5038a111452120c4fc411b83e602d41768a330d1a42f205ac11b016a13ac8fa8d1118363344682842f193d02d617687650bc20bb43b2851902be53cc05a82ed013645f4303870f0eca1cec2e880cd022a0dcc13a8263102a180c2b882370ede1bc4338815c8de3565467d4603a64218122e8c2ed000d14668e48297065e033408a85d106e5046e3b282ed0a32472414b80cd022a046c1b9832f0ba3053c2c745198eca0bb428c85d10bc3046c00345d183e60bb40af83e50c7a45dc37682a7023242ec4e585e1217914663b282ed0a321bb439482a70232046c0af83e52176272c61945198eca0bb431e873082bf021494f40b5836e02d4515415d9fea38bc7e3815d02be3672261c6ff27fd10365ec84c30819134685790270ba24322261c4c31a6e13ac26882ed236a1bb415391db03ca0af403d8263047243842d2954d036e0d92268cd0d014a46dc65a84ed19b9130e69b82ed0a4a42da206cbd9081a34dc1f7c4eb014a0bb43b291b7236a476c37682a707de12dc252c4a5180e2fec2768c16896f0bb40f2886f00f512962528dd709de332a252cc091931103669b8133814a34d40998c2e8673272c85d413385da0ce48be81330c5a180a099c76505da0ce48b691770dda0a9c08a837304ea0304291813286730bb419c90b687df044472a433d9d3a0fbc8544339985e181c17680070a461d9417680c1022a0dcc13a8d35026704cc8db8339199632646808677073a4e146f64339a36e0ce433b8ca319a6133c67688490ac635d219cc6b91132212419c84cf19690ce664391d519a50bde85d8e9b07f6427a15dca070a8a325212ac7671c3e1a0c0ef8633106d094e2a984b71b621d9c449825304aa0cf212bc0d917b5067638388d12b4505966f488150f81022e5cd839f174d019e04580671669022e033808b02ca06744fd865f15ad067629e874b0e9e011437e8519129e036c25b8395033a27b48e88811135658a446c8af7160615144d4419d929e230c4028be282cb019c0b28b2b008a480a0b2c04500ce022c0b2819d0cbe0aea0cec257033a2c0212bcb2b04ae0aee5678281863226d212bc1d90aae035c12b81870db22c040988af12a4e21cc8d891352b41095e2d68281228106765bc8b2b073e2bc20b2cc2b01170114033808b02ca0674568953501b658a456a419d8a7a1c940ce88ab01b6248443a877905ee47420cec74b275e27820b2c25702ca019c39d8045033a131c33982ba833b0594033873b008a067212bc1650116019c39d80452a6a036cb148ad5033b50a43398b2a82cb022c03380450e3a05940ce84c7087a2b6412b84fb15920c6418a89ad156a035c6e98e0b2876041c38287931259095e5628319062a269c55880d71ba6382ca1d81070f264d6a0cec725115621d40ce92151635067639288ab10ea067419c8acf0632095c4d743398d0e) (q (ReplayFast.packedGroup 6 0x55346d446f38a9a4b72378c0970a8a2f1451b831d16311906aa9839d23d9071604b88eb13720714aaa460392ae460c9c445ed874e19fca1345d5810a466a2e6c5ab0baa1e9c2e145898b9e173481444c18dd61ba41c944b78df212da20cc4190982348a287cb77179a0c7459144dd80120ce226accb91c0632d20e5c1cb1a11134e39e8c9480b3016499484d321ed0166889805921e5134e1f59100879b0e241e695e4898319dc33d8c7c89530d7c59544938c3a07ba23ac51d09621d6c39944198cf219dc635440d8bd6229a202c6ff23450f9e0a78da887c332e427d8d1087b34c8c677437d84720f9a1b6c6ed0df206dc45b436b92660daa1aec435118d0be623a864c85471bfc3808ca4851f1a2c68d428987a220d420c8600850f1cfc5bd4265865e1e0a0e5ccf30ac6336a0c0cd1319fa158c671403f89c61014274401185da060401f8010830300443be802f0c8642ea099c07900ea4a4200cc95709c9004600888dd0031004600c943500320bb4008876925260a2c296924702fe060473b81cb04d204ca008c011236e00649be801905da00440eb80a501ae16240928dd30c8613541444019868e00640f2826500320bb4008850f29ad099600c82ed057a00640f28265051e0a1c00c876b05da00441b7850f025a56fc47f426580320bb415e82ed0022006428686430ed644ec11c8283048636cc1db835d04ca50ec17c4265854609921aecd3f05da0044286835d0b3235441fd816684cb00643b582ed06de0044287812d01e23ad41b2401985da0b2400c41178eae1d543a080052a0e203200cc011236e006400894cf052a4ed44134019822e0bb41be80190ed21a0c13286f106e60db40d483d91b460f843db86ca87c3026422d4265851600661be80a5022e0bb413283d91b461034a1d82a70dee297c22d864104224d640178019047a1a1c379864f07c1103632082ed04224d646d1884105da00641fb81b9022a00d21ecc37d05da00441ed8a9f00220df41ed85ee84cb0df408b82ed00220f64a1d82a72642090437b8a5f08b6368c3218167236609941fb43d9822e02941be83d91b460904420845a87b30df4052811700221c5412082a30faa2294abd437d822e0bb4008837d0ed20f641b9836d0fde1a0c3b486cd0d950f66145837d87b20df4320840c87c351248fa83e115464d5c2f693c71ab2266418b8a46881b0bb4206437d87b20df21f0caa515022a4454c801f1c710df6320821105da0df49ac833900310df6320823905460bb41be8be50b1d0f6600882ed07b20f0c3b480110e2a1bdc1f081cf0fde2014965860487c3039c37b876906e61afc30143d980220bb41ec83c387860a9a1ecc64301cd045e08b8011299e004408b8295297a0ba69da85ee822f00448db811685130edc174411789521304052849307c2045c176943b054e297c320801102ce0fdc35984d507b204940e7828887c312a424984c1014a0a8c08b80cd05da00441f0895707b20a2426984dd14a1045e42283b7022d099623d826505da004426a81250142073c04344938022029425484c105da190c99094a9106e124c0b34837876e20da254c2ed000e1304052885505da19041089359005e0edc25490f690ab00441e1c0cd05460f0a260c011236e0a2c26047ef8fde0a9c37c86ed26091fbe07e811509c119b638a88150c0913063b482ed00220dcc1b6866d297a0a540798331022a1302336c0a5076e0bb4336876906e6001c08a81670fde42da336c76906e60db4008866d2876045407e885507ba11ec31f86c890ab138423e8dc089831c6416d84c1104648ac4ab956d19851fbe74d83f9213d1de61c0918887f70dfc43f83f78ef20fec1fe83f71d551f563a085b10b151f1e33e86ce8b17162c1e1c3c30039045e09d863f022e09ec00c8adf1cfa309a3dac7410b624c323bcc3fb0de743dc1fc8eb68de31a0c367955d0d951aa622c8da3022d17b63398671152d178600d83b282bb06ac965401984f62992008c15d05da1df4176815d002217848aa80188bc300444a980d705da057400894bd054e455414c81d706d604a6ab1812882bb00442f0876502b917862f0801112a61dac0ae45e18022162617681d72bb10fee8798eb307f6444a0aec1d701ae0572008c0a500210d8634b950106c23b7222ac5e1216d10be44e8e2b06d91036a1d837d8672059a19ec6b3085d0be617b8166859b1d9417c411b8aee046a155ce9506790046008885505da1fba026cedd0c7d004602695ab00220134155828b0c7e19f434b837c85570bb43b4867d055607840e7840d022a1ccc37482cc881b19f48e386f7059b1fc432a823906f90aae176852c809b013400882ed28760a5c1198a092b6e0c4a09ed5790ca9046e04790be809b013408d813d005e1f1a026c2ed009a046c09e82ab057a2df401787b48557013408d813d002204bc15582390d020a0c16683e787de4534abc85b523050b3634083ef05461d0416685ed02ca0dfc0b3404d823604f4293876b02ba033415e82390022214c01783b707ce0edc275868107de386402643ef843619521f3c76b02ba0af411c82a30e8254642f782cd0bda5134174c11702cd04f600882ef22da45dc8be82e90dda1ba415381151b7e0fbc0af82390d0204f208dc64305de1d9408d87330dd61bb4374915682370f9c08d80110c7a) (ReplayFast.packedGroup 6 0x1e24008427f852e09fa237c689294109fe1198d570456378c35b41f18d32011a049c51b0fee146c0f8809300ce318c57889f7174606f418c951f06360c746a98b5c8127146c049874d04fe2bc473c8c7a84ff024c3a692b50a3627dc63a83170b622adc5ae409383e2214428d867318f619dc3398011068a146c53b8af1144e1c24140872118ea22c40fb85ab0fce1ef42eb821f04425374128809308de1a4c3fa827e8fef189453b451b8fee1874312851b1425203611994a10d460bfa28dc011014a1fdc3128045126a169c3f7851a8fef07c43fb80670cf64ad446a89f30b622adc2b4c569101927ce5eb83191459235633d8851a60621523fbc1f10fee029433d88d50b521b5c2d68721146e22ac45888750f0a17241cf89f3155632e23fbc8510fee29c655780108fef19ec95a93570fee34aa46ac67b005623543848ad090a30044ae5853d05024d5c33d92b510aa00ac51685a9062e2adc5bf43c39a1207bc65742818d2e52220f8c28103e2011430e860b0c4618945398a5913aa29c20f8ca9900ce0f0c14086810e8a1c745d18af113ee29dc63f8a270e120c6413c8e6926324ad48a08e07150e07c463a85a90d121034ac18b6e87872a6414080670e821a046da876715e229dc62c8c470e121c8445588b110921f9c3de89ed17de214463a83c325e2447a4f6c39d13d92a66008840d15320a043a28af113ee2a1c38480c722820c5c2d485ad16ba2adc63d4a99a4b2289a1e1caf118ea29bc53b428187860a0430e862514272a6403342818786019c3408a130cf60a04206827b0736172443d87b310ea1f3c45888990e421c249ab93f9156616c44ff42818cf62a1c42a8a97073e17243d988b10e4258743848280952f281c18c8bb294270f0c03387410ece19f49498db50a7a019c33d8855152e00ac5098720952f019c38493572b5a050a509c8ab0b5221d455b85c9073e1aea1e1c3c30c4a169c022801107d22a5a129c51704a50f0e1e18709002219ec01587210b5a22ac43a85c9073e284c2068cb49427029433d83c314261c2439088ab10ea17241cf802b0b5227cc55bc297046635fc51295430036053a500ca01062e2d82509c3c30e12004433d92b500561c842d688ab10ea17241cf8ab7142610343198caa956f4ad400887410cfa27546da8cae87872adc33d92b51566215459a89b5166216b418b802b157e10443a1829705da0f0a55bc67b156621544da831705da2afc3ebd43b04660a5c5f341e79b82491c296869903ce1f5a55ac39f28f52abe31995aa9557548cafd47f78b5a00aa0f5c1eb0fed291e3158a468e371c1c38d44a1873e1282448c6fd1036207444887768f8316c43e04aa58cf60e7c0394a9f84ce546254cc607154e273449a4a97926a275453340738dfa01cc36b86d51cb907f60fe87f684d319f40408269114d0c0e09b83028dbb0e7c36e4141a6fa0502537c60f204902ee14b80ba8fdf18cc3f7435d8b6a0d720b4c73d02d11f1618c87c48f9315143e44a65862e2cb2469c0db11a5298627d92a694a347449398d2a946f34340f78cb4944f19ec33b8c7e944b4d74115843694472894a5d8b7693e727cc510c7091601285e17682bc942b1a041198d5d2a8623c409e4a1385160e8a507c7410d0236ca42ac74510a9282e1cf839b180108a60258228940b1b243e392248be31dac30380450cfa1f1c2f8805a8b4301e46f385a093ff57ec223868929311b7637e86dd11561c7c36a935e8dbb212436e49fd9baa49e471689fc86cb0d9427a84ff18150d961b28c1a93fb3ad416a43bf85ce0af21b2c4f719a1034e324855b01a617aca12801c865b0cb41b241d183ca16920d3c73f149504be4dc88eb077e5552095c1d103c61fc207dc12f0256069c07d48918daa224236ec6dd0eed27e65b38bb3195e2a0c0378b0093e72a1c5b38c47140e2a0c65c873f062e500a4f8c263052127be3af818d03b21db24f6c4fd0015215642a80c693d752ec4f5451b95062a6c4ce8a770a362a224f0c60706c200ba4eac67d0d2e18cc02d48518c6621424e6c6971dba540413384e70bfd272e4ce85451515272639f8b5c84971d0412549c785b6040c8f949c38c4248524e0c551080926de6d192390c9926be2848d8a935b0c6493449ab8866021a4d4c3a72af610524d3d48522a1238e4719214934b037400b836f875200720a0d37b01ae075c176829906e60dbc1208140933f0c548f2498da4ce52c2495c92b131a2a5a2e3c4230b8d2666638867b1a2d263633c961092bb1a1414286ca808f0bb4023495b99ae329a4a9c2252a7124f633d8c4292670c74a3c437b873e0dea496c67b0cee2bba495c67b2c21247e5118a0509da283a486c1371001241e5d883191409232e46589d5062e2d2247fc23317cd23de55e86731aed1b4636884ce91eb512c61a48db872211821d7c545075d23669d1877091a3108c32e44b58dea16d41d884b491970c6418a89c2918f16ac36948c38caa19342da8436916f02cc00e48a78fe21952450d3dd0b0217dc4ae489381aa007441a84ae90ff33742788cb490d72efc2788bb290ab1b5c202469188fa579215dc2bb0a9e1a42422c9cd08b120de299932f090a3212406cb4b062e275a3f7c6970f6f16c49b347a78e7a33f23becc2d17da108c608475596960a4c56746d3873e1b4cad44715a886))) (q (ReplayFast.packedGroup 6 0x231c1de85ad120e1b4c64043bd931a33dc0219181080a16ac1de48c7996634a44638c7893bb1da4557842e93af4bdc16a49cb802227163c994ce93334dac123497f9552183c69848af93fa1c5c45749738ac229924a4c7130ec24a6c3998103123524fe8ed892f8a4a004248dc2952bc1223654e8a50872719fc125843507251a9635284a086f71bfc2a6837a896722341d884b2921732041cf8cba91d3282c9cf48d591ea34c2453c973180921de0ac866a8f2703cc3c9485185360592403c8f11be91fde33e88a68feb1a1c1ae8435047a45ca3e0ccf32bfe28b2230c7410f810cf6230833c8f6b0e9c1ae843515cd1e96248801c84ef19dc2a68276891f0024a6b41fb8ab603649a3930907521bd424781fa8f1f08f441643278e820c9a3aac7410d021e045b74749a82238ac36546f18e821e04a8046dd88f61052360c7f11b811ab691892e905ad1aa6a8c864f0d422fc225ac71725520b5c30280ef10b912662ad80d9093109f634284b51b4e1af4323827d002d1a4604080830d5911862ac835d075610d411e84608b7724fc3d245698cee26621aac09300c60d542ae829900ce3b7c21984350ad20a1426545699dbe10d421980630aba465411884cb814e25fa1b0c13b0b620d82232c5b111e24d9a1aac0930cbe0d521e8c23123290f360a4831287871a4432343558532019c33f874101261c741d04321886a007218fc76b02810a6604980d703ae4df40a0937b0eb6516414c8187048240f439c4303886a0e9c2da937e8573035c0eb8dd284ef119436e42698c721aa2125c3d1079907fe2f5824a83f71a0451291e3047a193c32a847717e1065e98086b682db22cc3f088b10f0a22ac407891b032d058e1e18c74812705b42d3816300ce024c0fd8297101907ee0b1856902da1bfca2381fb04d21c2439088ab116a20243f681ff0cee0ae43bb41ff970607fc167426982c615a40b68b37136a2c6433b854510a907ee0b68163159e1c2413441eb953e46ca049c16d0e3a024c0b180670cfe1d0413b876d03f60a5c0f5875e84ef058c0b693570e4222ac40c809300ce19fc0fd82971aa608cc6bf88ff0baa21dc6fa81310c9a16a420f9141184a19dc65c8d3d19f507ee0b1816d26ae1c8445a87ed11521ffc455856903f6511c13482770cee031c15cc9cb0de24bfa13bcaa71a5e53ec5c1426997ba295c4eb8bc50cee151473441fb8dfe2cdc4da8abf0cee07ec58c41eb9aa608cc0f885d510ee1934131845301c905b60b6871d02c6019c49785b113c21a5c1348edc82db024c0b180670e8210fc89c81eb0d2e5404ad68edd055a107c1128269015a15a413b82b909fe1c94455816d1012212440c953916e227b48908b6709961acc3da42b98e3a2c8c5bb953906ca54d460c42778ad2295c4eb8bc5179a2d2c3aa8303225509a631982390d9107ae0b193570e4222ac43a81eb0e9a370c4f941eba6ae1c8445487ff11621ef44558819116a058c0338741012644e4357867f063e0ae419081eb052e354c1198d7f11fe07c42ea93f30d82550c0988eb5199a1a6c134864d0dd258a420f8ecb274a0d4c50d8d47142107ae45a87ed11521ffc9ab816304ee07acaaa91c3145907ae45a87ed11521ffc455880902c6019c32281eb11661f84455880902c6024c04b831d037a2dc42dd84cb1176201c8f6427784ee3422190c8b50fda22ac40c88490f96019c5918b19121626d40de835106aa16ec18d824f161a354c45d8abf23da2b4409b8321102634f40058d4b0aca2d1a15cca1d10324d5c049816300ce19fc37f8bd714ae2b3c4eb8bc5179a16ac0fb8a6f0d121d2414b8d53046635fc18d864d02620ae420f90388e932b3c40c935716965254aeb8bbf090a22ec4fc431f8e3a058c0338741012644e49ab8721116a1fb445887bd1156212421f863f0e9202b43c7816d063e555451691c31a110c7e049816300ce1d2445a87ed11521ffc45588090e8244e4357864504ee0c7c0f5c34f06a202540de81eb13890c7e45a87ed11621ef404b831d037a292c1aa92bd14dd09de2878a932c062dda0b6ca1d116a1fb445987e111561f2c5918b19147e242c4da8abf09fe06f4a9e813728de482c1aa816d0aca159c18f82771dcd1e3e5eb8a57159e2f142ec89ed177e54d44fc4749852e354c0f885d5162a1a6c36441eba24a5234b0181ea8a3743542e9902a899726e45b695dd14210da62d592b683e308cc17f416382c6169c4a48163812600440b186d90e124d5c20889b5117627ec580878915a21c944558849093e0304176943b155e2afc26593f882c7382c052872111621ef445588490a3600440b18d0d154628c459a8cb513ba07c469a9627170233e4b1280c12b8d07c66e095ab0d1218cc5378d2a82c71c844558875012607c43a6816304fe16a42e141638a3607c43a6874f0e4222ac3a488b30fc2206442480110dfe288c176836929762dc45b39625090a13ec0608163093a57fc1538d3d072a1a9c37b93810d650da617688490022024c37f89b5138a281c98a8a1b0526364cb1284850f1e0e5406085ab054e28b4359843507a212da0f8c7211156146c0f887f510921bfc33b959319720f8459b8cfb2c4a0da406095c7170507c63b4828b1b8207c4ae547f58e8a031c96c8a0711d2327a349c5550c2d175e176924684a70eb4129451b8126) (q (ReplayFast.packedGroup 6 0xe5406082a70df21bdc1c9878a8b43121432d44d3966e2cc43458b34896b1d8472242ab8472098a10ed1df052a1c4c06682ab043a149499c94cf1236180c07f87db0829085e751821720d508768ef82ab13f61c4c25a87350c7a0ba410e44b58e26477c081891b0a2a0874155c753059204648ee421da3be0334269881513f60a546de8713114a1e743c687fb019608742fd82ab116e4d7419184b4855730041558207001216822fdd1df052a36f438988a513f64b3408c810305b24aa418d85e5116e1a345fb95e90b2630cc5c3947913b5087638987950e6a17ec3ac875b0232040c16c821d0c9e08f4589879e843b506c4fe8e9b21760874831479f8d1a11045f0421f84f2188433b8e3b0fca206c10f94c125fd1346108901e87ef1c141fb416182c2407a09fc2ed027d0586a5984d0827f006c3c540a98bde0a9a048c0a902c204fa016c30b2461008e01683f9012247dc01146658c62199238dc29f1afd0ffe1ff857089b3025426c470b8dda2b42011c0232ad51b76103812c874b1e7c1d246cd8dfe19dc3ba46658ec2448a300c2a520c117f638994068b833d242e045e38bfa180423d8aac840b08148ca459d8e260b94398918f23b9066e0ca819b1f5d12ee3a1904d23d110762ad80dd002d0ef636688650c99034614b8149002a03421b1cda728ae1d7a0a5c22f048d021e0a58087029e51d2195d2e9297a0b8411c923106d509861958dd5297a0b84716823906d507460f88d5704e20d9a0cfd095211a12ec84941358ece16740cf813503a2168c8ee8011172a155c4f3826114ce2b846098c29121a2d42130c011052e288c8e341d1826a067c1b18c34826b178c20e83bd0bc60d8c3b3859d0aae1d741308e1f0b3e1a2436786070c6e18cc0e8954105c604d43328d26826b0a5c6d4812b029e04d4ade4665a85634c42d58b39155222145c243f78e162ce21dec3630ece16742ab853d0eba098470f859f0cca1c6c0e883bc826b04d436e43bd854e05c406087670d9e18dc319860707ee0c4ca2882332b7a278464983bd1a4d1c6e3b3859d0eba19942ab859f052e387c1fb46658bc610763b382611c3e1afc20d841d07020ed22f1c3630ece16742ab875d1c3e167c04e81112c46047408291df054e50ec0f295410ad61bb419d86652856178c958808708f601f467145e38d7e0fde38d89d8833f1d9c1308e1f0b3e0fa4b1183e9076e067c1fb450187d2004414b8295067650ac1fdd0df0ff23a9a1b1c76704c2387c2cf871d06c60fa4b1183f787d214041fd436386c6074400843638ece16743ae83f70d9e155c70f859f0bc60d8c4ec471b825608121b1c7671c3e0894191860706c609842cf86890256207c32588e318f6337438d8cb48be30a5c17f43f78d7e0fdc00882390be202b4131c29704c517c6034842985c642ea1fbc6bf0b3e387c3b3826103a208e44158135076a58bc1c0882d0836011408e90ba86c71d9c70f82610b3e0fdc35f87a1106210a40e985f106c64302214c6bf047220acb178135076a0e04416841b008a10a2415c413083a139c08e81111056477c03348318d7e1c7400888310d3a1a6409d806705c64302418cb15015a01a488947a18d7e0fa4b1183fa87ef1d9c2ce8e1f0e3a1d74130859f0d9e0fdc1f496230a01178e09580668a030fa41db863f0bc64afa1fbc7670b3a387c3ae86cf0c0e09841fb8a7715362a0c8e28a8a87ef0fdc0e887670b3a1d7436783230a02167c04e811d0222477caa087f100cd0fde3b3859d0aae387c3ae86cf0646181c2cf8a9504c20044b118725115621241fb8501a06e41fc10b8eb287ef0c4452c8a5b132629745268e7f0016111478943238bca50420cfc3f706464afa03ec07d033d0c8e53783231c8a1c44248810709c50fae25d83eb247a20c43d0850095d71bd437b80be8ff30fcc867413f8a5e04fa0adc15b1e05076e3fc81db010d2b9e1198dd48a3314a428c48af86560b844574347868e2b7e3a19213040e01e48f8811695b300440334ad58a2a29ca23ac0db153211d2568c76322592b26156882691830bc446042e985e21454722875326ea0a541744ac78e1e18f246fc2f111bd2b0631882ae916f0b942d887410e2e477c3aa88b695331be48e3491f8a862a62405c80b123d119e0488ffe806700cc02a8467249d1f1e3e3941284fb09f446e84c88d7b1af48d348518e862142264c29900cd09f613e86f10991210e1468842899316c43a084c8939b023c862427d84fa0d544e6427d86aa18cc06e855b04f92af674c8ab99d3e14bc7404ab38c6656c438b89cc87b30f6466c48d98cee2362555c21b0c8d2a7e6bf86f726b92a66338913510b61eec9c944598ae24fc422c4a7d8a2e5612539c7110e6929be2f18e1894a32924a344a4b8ec218f251bc4bb1ff128c68df91fb00c928960408a2486f70c541bd407dac6201f2512c0750521288e38a859f02e25142216c0850859284e1c8843684c70c3413182fe94171bfc3808a7c84e7021c13981a92b2128163b38a04940f00b40198e9693fb163c98e448f891e207a1edc9cb2b4a207c105945f0bde0f6c6c848c79952231c65f849e918f211c8d888c71a0927ee4a491de80d701ac7da806b1c823c924fcce2d113a0c324ecc9d912a9278634e847b08fa405c31f4907a412021a463ccd914522deca4a8cee877b) (ReplayFast.packedGroup 6 0x53c24584b1089e1d5c3ae80ed09b60ec41c388350c8e019c07a810b186a019c28040f59a5a0ff485840ed81b646fc1dd800f11ca122c2818509135e28c42a3807527e6463400e814f0702232426f86ed061e059c31f837e819f23140078506817f1a1414589d90a59012e3d586591a6d003e24594cd237e22ec1d4800f0d0202944e98553095a012c06780bf10c203b44a3918481db14142458e75024e100c88383c2819f03b400e40bf8916141494c804b001e1a041d488bb22e221e426784e707a6578a025c3a9001e274c256875b0d02122c282801d01da033c0938adb081e100c02580bf0d8a13840d887f0819f0ea445d800f13a6007407687ef095a154c3ad80a50d0246fc28289470b72487c067823301ea191c0ae887927f610043e3884328d503d68b8953f15d5033e3408895118627643bf9170801f003c1d4848b237e141445d88e5019e18a43d181311d6a08fc11c822f1076007473a8975082e03d415e875b0e061c4405280671a620dbc4c6887907720f4c20087c7003e349c54e85cc86df158496586cb003e16ba067c00f0752122c28280cf003a03b473a89650b6e184a067d1bf0a0a0dbc07680cf28d654fc0a88879034a100c093456ba7e62552253d1f102be0cec6e880650bf22662007c4a701b6141454683a9237e2394281856b10f23ad4052800e8ad715f405285d4894f1414201856b035206cc253812c8ad7100c1e983a9091646fc28288bb12ea105c41d801d0afa03b4a96856b024e02fc54a8817005a39da272c2c923d6081a267c65512ce193a25fd35905ee299a250ca55133606f4548437787a652fc3d284e485df3b2425f8f0c859b56a436f84a080770bbc01d4025804a218427042bda34a1ee201dc7650e6e00ec31b8010807700ec3b282bd06ee21fc72282cd153614a443d87d9014a1b42166c2cd23b608441bb84cf07262c8a267c2cd23b608441bb86c70eca0b348ed82bd06ee21fc722852910f61fd43ec8b0d099e029458046d195122a4c2678a828d8f2cac1c98a9a857b0af41bb887f0eca1cdc30386c7014a34942d586db2c1a32e436885c28d8f1b1c3b287330dda36f43eb46c79a4a02941bb85ab0eca1ccc15e887f0e06476c36386db80763442363c6ff166e2e0c65c873f05263c4215ec3770eca0b3472291db161608441c98aa680771d9439986ed054e476c50681e500760af444281b71ba255342c745478d8e538a1bbc7650e661bb41538377059a036c65743778eca0b347228cdb0eca0b3439b860710fe004431b83770a8d15b61cf93850941151e00884831a5e346c68486770a8e21ec3ec84a10ada31d22a3c5c9242a0e7c695885318e90dde2768547099e213442388490f6646c44348d2f1a3619dc2e492150b860e7c69586db18ea01fc1bb87c0941b07942cf487f8eca1ccc37692ee809b0134321477d8efa2d3ca988c10833b274443f864b141a33743258a1d00ce23740ce804510d61eb45084a1d8c96278c0088789033a1324a5e80c119ba323462886a5090a33124f1c3c713a3036c05291f300cd1d2e46e8066833b06743a588dd063e019a3a5c2bb14c60674275874b0e0e13dc52c89d10bf60e541a5c0db069527464e88a1d13c5296627b8545141a27446078a1d81b629f2506c0450e0e382a3a5ca63033a1d2c0228a0d0b5a28442a295a12281283650685451981273e508854f1919067650e8365259a29649669395268e339c0ce83950bf6273a52cc5490a7e13fc27a8c0b272a3122080cfad218204047a84a4da6da341a525cdcd158e2b42363c9050bc10b0616086c68e5f1c3c39748638dfe218a517c67723aa46ea43bc8771b29286633d8ab493ff01a4390467584f219d210ec2e5043927ee27e866693eb150c54744d9832a1362250c54d094126962ad89a48b6b150c2da49e1826a2bea4edc2a906a9264e2a0946092bb0b9c6c149338d4255da450c47d11410a262d9828892631d0417d41698a8205a2486c73f12651d1e138895c808f1d6c02340198922006233cc5410e8d19d633c86b88b6b19d49c9424b8b6a092a369c54d0da524264988c38918f147c00848858a4643821b0c361005d219646e83548d371d9c0f8869b12b920c617289fa905b19e43c287bb0f663cac1cd85a913fd20ae09b8b768b432494a4544cd909220642d042c18e2e540434b85b10e8254242d186310ec2340c6678731058213323fcc6751cc1052e142814a8feb08441c942e985ca57541748a4b15a91b1e3b086310cfa1a5ca8495450d8d11d617884748fcb1554af647a195ce0a620b6c54902d917ce2f990fe87fb28bc50c842313e90fc671a83f1145e28644fa842321b5056e7e6815b1ff50fc61f883fd07e643521f8c3f11d511e7e35b830c8ce32f7c68981bd1469163647894a0837f06fc2c645fb808a383a1c9c1f7203d068e3899370818b19dc0d18b2b0cee336406280690cee17ec1c9874b100653621c9c677195103160d186710cee1d34062829523e623744138d21018219dc3a587f511fe24a446340c5964e2be45838acb1472196c27880c4834719dc15481a300ce196c1c9867717a61c2439188b50fda19dc3a68795a5fe2a6a32dc31b1aa6554a1c9c6770c95068e15c86770bf61c2433886af0e9632a46908cd91452169c241801105da39241c981a28bf724243c489288727))))) (q (q (q (ReplayFast.packedGroup 6 0xdbc15a806306fe1d8438692cd00a2015402789691272252c69e885b0f760eec225839f12f10eee33d8978876325a41d4d2a32362014402a80530a72246449186e3255d0e5e10d935c86df0dbc3b0837f92e2018c0288055009e24e41bf8669131225a44a584491aaa34f21bfc05100aa013c4c4896912be11246aa866a86e347fc2738711213613a45098083057d0dbe0bd8327005a220a1afcee91e36174c7864155a09a41b40aa402d80aa013c0298743056a00b46b8835f1af500b615a874300c637940168237000a021421c4369918e00ea1afd06d09750c3e24382b4832f08ac3408233032d0bce4c782bd925e00ea0e5c5770396431213ec91b0407040c8ef41fb83f634c41729375129207ec69887130e860a549ba82e513f20b6c057801d12ae1f6c07f81030e6a105431e41fd8dae4c444f98a2d0cf627020fdc8dd00d2098414a8d1b13e628b48f988e511fe32bc2ca8d2a836b23fc8f941918022059e3da8826820b160c0498069020a32bc5eb893b0e4a22aca5e884901825894679408b8e3a0a6404984c906aa031c045855b036a19ec2f588a3072a538c0fd81670c4606442a484ff03fa1c920c8c0c70e3a0a64264808b01260d5403585eb1146538c0fd81670c4606d433d83952692064439041fd915622cc40787e1089a503c02b81bb120506d6049808b018e0d5426482990e3a17ac45194e303f606d40b341fb8dde0746119868105e62a7c1ea864c836b024c38e80c701160a641aa806b099217ac45181d109fe538c34086ef0436191c3278689044a07ec1b48ba3036a2d64a9c8aec836b022c049855b09920c9c14c871d036907ee5cc8b552a722b920e8c2990116188c1aa871d00d64d2439088b10f7a312c57481d10bb229b20e8c2990126132404583550e3a156c1938c5d036b09f43b6408b86aa022c63183550116327c06393ab259a132433d9243036a06fe31189fa836b09ec60a95ad0159022e063808b036a07bc312862314cd06d6063835517de022c27d862314c20e7439286df115621d42e2408b8116031c1aa84c901260a640df8be115c607440da806f14d1074627f835515c644a445a87ed11521ffc45887851156202438486230992191461f81d1188619dc0ae86b508de2d4a0e8d5ad1dba254c5a941bf83a2188c0df41d1818e132413d80ad057a56b45fc41bf8cf613fc1cd8725032322ac43a958681174b34063835509920a6438e8bcb011606fc5cb8ac5170e19ec0c886810e12188c0e38723175622ac458880f105a111c1e28bae837f0d5414c8ba309920a6433d819103de071c311827b015a56b45c7408b818e0a6438e8bcb259a0d545cd808b193e2e2c33d86230ccd031e06381bf03a20d5414c8ba30532058c5d941d18532041c06383550992024c5cc81fb176a2e949e181ee818f031c0dfc4c906aa07ec049415d862a4494a468bf50fb9031e0838355018e18940ae88a714d6024c264829902164a74455884906aa189496686fd139206fc18a87770b7e494453441bf86aa1894520415d8c3a189430592cd0dfa19ec0ae81bf02c6327cae888ab03a225843bb41d1862a290a0dfca7902ba19ec96684c90e3a1bf41cf81bf148a0c543a884270fd210f427d8203224a587c66441bf8e7e2db20b1c7072a0613c46b6415d8126132414c810a818f041c0b192cd06aa1bf420887211156212406388a702ba1cfca148af1188e31449288483072d05761aa84c901260a640ae41b582162d4a063c4c901260a6433d8073018e0e7c1af416386aa13240498299062a104439088ab036a28640fe41078992041c0df81d1057a058c3f7830f16462c042498b36861f19ec14c84c901261c242d3872111560c3c18a8ab503f90c3e26482990b4e024c38492cd0cf60c3c063835f82162582187d2cd0cf60e7c039861d07c21e1a15ec67b256907f60858b6682c707441aa893502c507463728092837f024c8df810709920a645e68bb303de182c30e8bd70fde2f72083c29906aa2e8c04986e5020e0a64264864506aa024c96681d126ae2bc46238c7509f6492c45588a9116622d43ff87e10fda0574404873f062a0c74a4694fb224a218c0df81fd069d076e14b95de83a313243f78355144e074426487ef259a132404983550532042c427944706be2bc20e8c4c905320d5404981b5862a05765ae810b852e0742083c35518c50416472809281eb1da41b881da81e30cc42de40ed8d061b2a048d53500d7036c284800f1b1603d403581b509c101ae0078d8b29c646fc24588e501da140c07a80f1029e04144a381b509be1bb46d4806b0dde0242035c167128e042c0354105801e362ca71848b11ca46fc07680f501e2053c082810b020e05740dac3810761057626f86ed1b52059c035c33b00d6025c1fd41059b16487c00794e3091623948df80ed01ea03c40a78091020a12cc1c084df08aa1bb4a2881668123003c6c594e3237e053c472848b097234b4259838109be1bb46d484a7012e3f048498ff1212a423c79e8ef90b0a11a404840f1810603c4270877909c503d6281800f231a03d40da81ab122103d60078503231a122c2588d8b089e1d74a7180ed237e23940a781e90afa4b2c2ea847901ea4e0c88395eb0dda191c6d4806702ce50ac31f820707e103d6281857d08f22394965918d237e07a40078d8b29c6) (q (ReplayFast.packedGroup 6 0x22ac129887518b219ec0b1416f951633bc31295a1053227fc4558875242a058c67c867b10a631620b1c0711826370c90a8cf313aa33e2038ccef02c60fa40088bc50002325403888e5163101c66778a8b02c633f4317807107d20aa438489db0116024c62c840704ae32520b1c3e90022058c28e8c95178a03e4677416380e20bc485b40cf81f2237c64a407180e233f427e84ff09ee3254675894f198901c654584eb00762f140388b1919de03e464a80cf198a058c67d85a319e6176444088752c5a316417888d282c713ac67780cf198a13cc67583e90d5e0bc452540cf80762f1407c82ad192901c6275912f0e260bac675873309f213cc3ad8c95107a3312000c071019e000207cc071000203e4067ccfd019e316433d839f02c606fc95a8cc5182633cc3f78cf9008a17ec0f795a281f305bc07c8c1282df000431b92b881f300045458071073a189c07c816f109a1ecc65685c90b8a33e433d85ab18b20b04679416f9bda145466240f98ec2168c8ee8cf3163207dc06ac2f109a1033e000835500d2219450d8319019e33acad187670aaa250c390944711563c8c339832719f1033e27d872511661f840554071892e4b5403880cf19fa01a41aa407180e233f4067c49705760fb496640718002125c966853d2b421c8445588750ece369c90a8cf88003125c0008cfd00e20aec43292d480e333ec0008cfd0c3a19dc0678c5900e2286c18c8854819f33ec5458279000233f430e867703de0e7cad18073038e383c703831519e633e434494a116e101c6000886519f90006000944700e2474c50d4071a88e4cf40ab80ce800333ec54586210cee125c06a8cf90002286c15d83191e46130c44c8c1327361a2c178933919e5000667d8a8b0c42035467c85ad04f201c433b849701f24b343b1913b0b82000443e87e3044503e667d8a8b0c42035467c816f2405035667d8a8b04f201c43a0867f01aa286c80a8ceb145e03e4609416f862a474c5b840f98bda1e6206accfb151609e433b86ff02ae153c17887d716e2243458c912f1daa33aa067c2f10fad01c667d8a8b0c4209e462c839f0cee226a02ac7f519e5014e17684d080a3003c028840d0301014609b800f014a036c472942b067626fc2bb8fd0809f18841cf947b113219d2016c55d05164b5c6e095cb040900ae067802b115600b44ff870513021c1c034872512be23944a584fb105225c2016c8fd005622ac067890f0e121c8431289788057013c0168233052e550c0298d5300a250ec015855b06ce0344193827106b607fa015c02d00a60144a1d82970bd6013c6a980cf04661a043e588750e8201c400d80550df616c44c089790c16033c02787410bd61bec2d889810e0a16a40154055809e1ba41638055099d01c60278233052e550c0a78d7e80a30a5c02780dd11fd00b60298919101200b402882cf036100ae067804f0b8a00ac2f581ff072a24e406a807080ab00b4067835511c225d46a6896a80a7252c40c805100aa34f44b4404f930a25e4067804501f100b64bc80cf005a011407c8984805b248c01680cf12f20a6417081e71396013a016c02d1311013e067805112d225c46a3895e805b248c067802d009e27fc73380cf053223ca027c0cf0d5e00b438387051302013c49180110f26257a027c0cf121e23f4a7f8988805b248c01689891156206440488750ed2013c0298dd524f252f411c823d047e05c444b4053819e014402a829912c634f40b7404f819e0ad40bb8051009e014c17094bd06563bb49688fb8856b246406781772b9614f40088769019e014402a805300d20b84a5e89dd13ae0c6c18083050e9a1b8437185c30a72258a016c923005a033c0bbc29912f100b649188ab10ea25e433b802d019e01a40288055009e0b8414a94bd1b86170c4c085a90e2e1bec0598fc51df605dc065402d8e8200b418740b38e2e02cc3c0801c82df02944a040f9a42a36846a140cf931e03e4179805100aa013c15a896911ce248c4b885450632033c4a58d3d10be1f440b780c105e21c2c8e340cf931e0ad44b8876301f2239c1798923063225a4187805100aa013c2a980cf12be12243e481bb1f0d0ad607c88e705e60ad418c8922856b263c179805100aa013c4b48923037a1f2424284891296257c156c71108e906c6472890e82ab1bfc6dc41458a2e16ea07cc98f05e60fb415a80f900aa013c78740f98362474c15a804f01f20214041847708e60cfc15b814502aa37bc15f87410866198c37d83710e261c3c156898081f303e415bc04f056a014c0d88ef11d9a35bc6b891d3056e25c4491891912d20dc418a853f07524e644bc86cd131103e60d891d3056a013c33080f90e221c4c387898102720ab629882b706bd03e68e980f91ad205146f782bf02aa1d0490b4145a3a60ad4028804f1da2248c48c831d121e0b9476740f9a3a6198415a904d0e8203e42ae82ad028a029e053818a828b0ab40a2801c81f306c48e982b5009e2fc4273921f142603e48ff837112be0adc1778971119a0ec4433858681f306c48e982b500a2013c76d8ed301f20ade4af89710ac625a207cc051009e19a41b680f91cf63b4432088ea83630ad4028804f056e06c476c42b7a3a60ad415b917900aa013c6bd83c91bde23b437d857d009e01540298eef010a11f423c95e713022c5c1078ee4856b) (ReplayFast.packedGroup 6 0x65412784d90f2e0162036d2792b921dac05e94c503a6225a012c0690e4a01b40ce802513fe1c1c67080ed052a23748f989cf19b223fc33b86a710a903b6034872500da06744ff87050e0e336c2d887410e060a5406fc5eb0df5032e27f8c9e80db533c00280690e4a13ac1eb806d0922475a036c0690e4a0f5c27580f6805720a4a67402580da0094065806900561c92036c025019627fc382870700d21c9438e819d19b627545078a50804b032c034872513fe1c143838025033a336c4ea8004804b032c4ff80690e4a037c012800500da1c1468d867d0ece13ac36a93e303fa15540ef812b03c61b2c1428906804b032c3b380690e4a13aca8085b10d2e03cc08b811b004a387c0ef893301d9046e34b85b12a021d9c8eb92a109ce0f740ef80ed81da097c306411789220e248eb40df800a037c06580690e4a13ac4ff87050e0607ec14d874327d20f5c41a80f781ee0072036c06d0195040614d833504160b7a06fc00501be0f5c06580690e4a13aca68863313c215cc9f4857507ae058419f950704aa0ed4248944c81bf27fc3828d1b1a562dfc33989ff0e0a01a40658d1b000a1c9427586d90daa1bf400093e303fa28b44b98e1e819701a439280cb033a13ac4ff87050e0e1c0c1b283c719b618cc48295b081972394034872513fe1c1438e8c190f2624ea047c887022d00ae27581e505ce123a011c02b0045000e015800280e300ac45f405980561942002c2e300b2023c31f805900e2002416480cb052a1c5c2ef86fb0bd650bc38b829500e2002416480590bbe1bec2f5805900e20c8c065808f0c0e00143aa8c23181630d45248707278e30ba065c071011e016414a863f0012177c16482fa80e3023c02c8607000a299c14a8011054e308c31f86430e2e4aa416b80af09ca06cc00e8165102a255c37893b70bd6181407f810311ba1afcab88383286604d44f18070811f0ba414a8713054e032c16b801105b602bc0d9901f000a299c07f95f711ba15dc04795b71d3e27f481f40cba25e1c4c065829500120b2402c89f90bbe1bec2f58481000a308c3328323116e164c15382fb0182181c5338011043a15dc047856d11ba3a7c7288be7047a3c02065c009059201641918295054e1c4c00280cb0eb646443b0872b112618f42ef88b705f602cc356811b0aee023c3b784a481970024164800518460a54389805914ce0044065808100ea020c10786650bbe30cc37d8273226e037c3ae8687048a397c3cd8b95043e221446b40df800a002416480cb052a0a9c02c8081041e177c0598713002219945128c330646308c53381c10ebe14f40c1879b0249032e38982950022032c98782d881971c4c101873280e32e4c4f287ad185901660388059034606fa038c07105c642ec02c81a3027501c602c81a30852001446e806913ca23945ff854f00222e4c18c82e3052a0a9c066881501820c444138c230de2304461684850ce64a14afc8bed11f62df4411807107b5016602c8daf05c6001406f81c700120b2408088dd052a0a9c472878d019a540405487fb2b160bec0658527123a1a1447790bb0b1e01a43be89e480b300145338c33037e148c02c86211845071e1718295138d06fe171802f2175049610f8b948203037c171827c81bf0b8c38b8713027642ea02cc0050e260b9439a8ad529d62732002c2e301be001434680df000a0a540088207001204048ef80ff02324aa431f805882030a5438985fd05b6221c07f943a81bf0b8c09280df000a0a543d482c923e6030406d8103114a1c4c38b863f027642b475083f3020105861058a52824b001400882e3024a1c4c38b8161037e221c103863f067106fe17182d5024a1c5c38980050c7e13720b0c1250e2e0b8c14a816113f20b520b0c1250e261c5c171863f03f650ec46e800500220b440b081bf040e4554b1190bb0232557c50280690c3612848cb41bf85c6001419c4125852a04943a18835104d049641082e3052a0b6c1368011110e3a2410381250592036c4524005800a0e044134005904e0e3414a8389038e001417d801b071605941f28079040e255c38982e3037d071e413838d0716006c14a82e309ca255c17d81650e260f9403c8207037f18fc17b40a98dee16cc05441b19976344c51a86791709064603a92ed287a37ba0bbc491079e39ea0b8cbd313d22eca0b7c5d51455058e155833a81f308e46a840cf8dfe1c0457c40c788ea036c6d540718e860a5c2c540558ec24aea000c00119fa015449f8bc5000233f402a80cf19dd01565458b19000233f40388c1305e24ce402a4001818e1c2458c80692b8a1b640008ceb00e2304c0078cef192a4b3407c84fb178a1c94a5e91531155031e0008ceb151601c46098cef0c4a031c3908295115621d490a8cf90e82058c67d86770a52450467985a90dbe1c5c37d85eb192a4b3407c84fb178a15bc724416399de2a2c3128875242a33e40388c1302c605bc0388c1318b22acc33d92b519e505be340833d0ab20eb45424163800233bc0388c13018e2a2c3128c9501f228645e2819118b100060b7816319f62f14ad0871d00e2304c67780011c2632541ca8517069505be6778a8b02c633ec31595a10cee0a64a5e89ff2282030445585ad10ea212467c885318b202941668c9482c72a2c67786252b421c740388c1302de2f140008721192a))) (q (ReplayFast.packedGroup 6 0x9960338315021629ec5bb426183ae237403981d9020e019c0dd9551116622d43f087ed04be0c540858d05281e2d5a12fc65b06a1096630384650c31095627580cb009e0f5c94842538732013a127c4ef009d09160a48396846b19bc9f084188447181c2f1421d8b22166409a8dc0831700041ec950482d71bfcac641558d0e091c13a8d51063603c46938bdf0156098c37f8a35000a0c6405f834f1976206c2a78875010e33dc90d8d3681e326f43a1820105da00d2055c0f100c615745ef80d711ba062c59c8131133e268c5c2408797be28d418c8aa90dfe00043d38545010e155430b8d390cee218ca3c889906364e6c6a98689159250aa043ca3500022f7c6898671010e2e1409b899f1672059c0024087946a00042a287a715520c640aa8d390d0e0a5c1198d5311fe35fcad68353063604c4698897f10be21c41a8866b0b56171440d8ce3072a1f2c770816b1976126c05540358022349c3c580350ce61ed469b4035843a04fc0a78001146a00d45c2813700221e2c1d38fc3017e32ec2428701044500d6008878b074e04fc0a78687052e0c4c2c7823d08c6116c01a8431010d087600880bf197600042428a350e0208745c2813705da1e2409f878b039e14b40a983a71a4e34e47e18677044706c4532849b0302144c7e4421d84ca0cbc0d280f90e71082e851909d0a5e3f0a104d2bf082a013a102c00500e501f619d807d1372143caaa8563206907fe11a879e83cf34e44e18d3683bf1a04a4582330b4217dc17c408783c2073c35b808681db288439040738e3a013c02680930c46022c0f380ed0c860d5451381df076e07fc0ec80d71682400cac382410f6641dc458834d0e4201cc3848ad683ff23a402741fd8cee24f20f7c709159d079e027804d0c46004400081df176613f44f687d91166382456741df809a024c06e804d184a022a026c04d0022019c38e81df03ce07bc0f1855b01ba46fc192841109d61c844558809165607f40dd940d16f507f6610818683df019c08581e283cf00445e9404d80222f4c0f380110e3a019c0ef81e301ae2cac32d810b2a3e0cec0dd8dd3076e32a438e804f09fa31b41cc90cd009a254c5bd41e7862a004403381e302162dea0f1c06f1655077e3038360832b17d40ca41cb8d661bea0bdc68d009d056e1198681061a0bfc2ea827111850506145928315ce08cc0728d51141205ec14b832c82071da40a040f18376102a062c39d009d02fe06d962880b71a1431988ef00b61a7457f40af85ca4ce4002409b927e0b84a5e8295000a04fc00e809b0dd220541c3838d2bc203fc07e81030a5a096204dc09b015e29c449f88f70d2a23944e580c52c1902be09f801d01360b84a5e800504c202fc19583a71bc602bc923852d01e204446e0847b022a1052057c93f05c219bc14a88f703e62a7431d8025219238dc455820905f621d42bb81cb218a14640b2409b85c252f404d85b1043602bc4a8409b827e19bc3a0809b0ed2359c14594c3008e370204dc66f03a6077c44e8005003a1ed43a0829505f60b84573809b066224fca5e813d12562a7431d823d04724d64088815b11ca0efc08c880b2181077e33781d3003a077c19980050f6a0b84573809b0e8224fc14a86f10ff61d5435492a9083223c411e85e500d207840ad96211465077e0028741297a0b4c07f8103070a0e2c20a41d385c252f492381d303be25bc16a836b015e0a0c1be41df9306086a0e9c741297a16c438b80b30fe6193c07e82390e7102fe170832b017e1a520b1cd5304664fcc0b18954838f024c5e9406f8552024c5e981c70552024c5668a2903a631b42a885cb0552077c2e582a900ce1c2432d8935153608446b0806f03ee407c0de8b7b05421a6c68241df80ce1c746928a9d2c4222440ef41d38552024c56681c70b96019c384871d03a6349454e8721116a1fb40efc65b0f29074e154809314522b340e385cb0e12019c3a0865b126a358489c869e838f0aa40498a29159a019c0e381d30c0e169c1548edd0d2e56b411282392aa62dec47c91250c2e20246f58d0483a70aa40498d1a838f1c2415480930e4222d43f68067038e2b3432d834e838f1c2415480930e4222ac40480671536346c13c8d251dba56b4112912516f507062e58b2b1536014e0fb8052837f1a1414b83130516091caa194ad2b8d068e9d38004832b099c9cb41839252256a050c0a103d10596690868b1a49058668a828f1a2d035608c811f242634b2027c0d5015a013c3b182f10a461ccc3878c2882b321bc3c1404f800a0044027413b8e860a5c9db85ef2391013e5ca8161015a1c3c560813b18461bfc0ac8a6715c20584056870f186609e433b951716a21d0c14b88c118022294027857b17dd056660d816113ce308c0de81590a96299c056870f062205940aad11d0fda055209dc13b259905965608c3282c3035461441598632056206ac5cb000a299c57081f7000a0354056415980222e5209dc0c70159017e02f948b053624946bf822b0257052410d40ad800a30d456c8c35015a001413d40ad986a19f400280ac824b0a141e840ad984602b404593e1012501761d2805c819713f4065407f8e7a158c9fe807f02b237e208dc73d26e5045e41a88da80fb01f466d80f786ae162428d40438a7a4b346cb804281db0014264867d0e8200146bc809280b3) (q (ReplayFast.packedGroup 6 0x8e411e80b916de1a8411885eb13be024c0478101164212541ba83bf040a0fa401b828700d2233ca1482e3045214848508eff04e63fdc013844500b902e602287410f19024e3a086fb04562fc49ae408f808a04040128037011e024c49480b391661f8401b83d91a0a525c63640938b621c5c3a080de811f011408086810b621c5c3a086fb0902009445987e11156206401b871d040a17ac09992cd125200041ec8533083e54041d08d0517a651bc51440738b6201dc0408231100d01b603c8743011d019e2a28000808b01b40228037145201cc4e88ca90a9e0814049819d19b21c1c38f88ab109254ec060852123e6019c176813f00f60794094409380da01cc015806d00e6019c3b58037009a142c065925905da04fc03d878b100a17440e083cf0cda346a045c40d040901ce4e88045006e341465484fb0e4a22cc3f088ab103221241028a2900025894060887723e6336403380cb0a260bb409f95c71fee054caab406d8e9600dc0368045007a348469288dd006e2caca7f88ab10320c7c6828205068a00040398ca9017e46fc636818b19b101ce01b8b2b29fe22ac4bb815709f6049c0b68c6c80db23740818066807b2a6c01bc0370bd600dc01e80732612024a02dc7411bd2118201ec8e5006f016c264808b01261d04116884f006e016c04984c901161d0411681ab18fe016c04984c90532042c01b81ab00b60a640368ac3007a293a036c677006e016c04984c90c8a0a640d58af10e121c8445588a9116a21d440487ff0fda042c5ae8dc302b900de02d809309920a64085805b053202cc01b854d00da2a9418a81ef01721c8201bc0b300b6024c264808b0e8208b4427805b05322ecc18a86fd01da22b401b40b380b6024c264808b0e8208b40598ab116ca041c52140b380b602cc05c87210e122afa05cca19115502ce02d806d812613240458741045a213a02dc069004a22ac43a88490166038c05c805b00da05f405980251156206403481ab144e2d74082829b1afe04c43a2845713ee09149bb800080db02cc01288ab109221d403481d503c605f401288ab10ea01a40d5806d242a08fc6ea8b5a80db06ac0348025115621d402d80b303c61a540be8849242a170c6e18b5b0b521b7c63787430536375438b817f0df608f411c806d18be13ec0e941e382fa02cc01288ab00d206ac3d08a1916b9074e2b7849e82fb02cc01288ab109221d4034817d03a607562b782cc83a702e43a0868102fa05fc0598025115621240d586fd297a23744e580c1013654ec4f5417f8a7a34fc966417d8e7e016c01288ab03561bf45138105062a1ddc46e8a86820b016c059806903562f745d18277020221aa071c803059902e60d580b3004a22ac43a8069242a0094455887500d207b463d40b38356311c46e8025115a1bf40598037806e0002059c1ab052a02e402d81fd00d2009445588750b920e6c02785c30b52370c90a874f0d7628040ea94bd0faa1d0434081d301660ccc323800111e21ff464688b9193d02e6034805b035607f401288ab10ea170c2d49215115a1bf40008ab7115e02e450183191759016e01288ab10ea22b403486fd020a1d1446e80e302fa19ec6e1805b259a2a5c3b8405b852a081401288ad0dfa000405c86bb00b607ea0bec0e30356311a071c8dd00d200944558875242a04140d581ed040a00944558849174631ec54389f701c6318c4ea91f3299e0304a9d8c5081c722cc3f080e2820b06ac0f1876905160d143428025115621d403494bd05c229c4a7a817d248e48cca52817f043a026c64f8dc30209078e3b4828b0d0a0094455884910ea01a40d594bd05c229c4a7a80c102fa491c91994a50a7a05fca9d809b1396370c66d40d38756034a00bc559002d071e34395ad046616840ef835d136e10cc34c847e83570d540348025115621d490a91f3018206ac10280bf138a06744558849038e00020eacb631406589c65841c7a4be32d20d5c20502ce0d520b8c8270093155421a804882670a5438b85b10e821bec05f94bd0f6a45d2093c53f09f6133201ec6250e12276c154808b0126155c26486170e4222ac43a8a270b92035c38e86250e12276c15480730532022c04985570992185c39088ab10ea1a040a288b10f0a1f9c40c87410a4207643c889ef026208f400091ff024e00f411081f7026619543278689083e34f45138171273632e2099c5a90b6215a42e14107a9fe22ac1548093011601cc4ed8b5d020e051450c8b66820f249c30e8a468203032c07982e3103e001428980090259032e0e3802b03aa06ac0e380f30e3201a408381e301964aac4ae81011c9e251c0f4825504c2096409940cb83c6097c13081cf03aa06ac0e390b701e61c64065825506ee013a130c5130409097e0e381070b723a24ad24259a45643020f1c2e3038d0756a6781c68357071c07987190a1235cc24581ab2705071e08381c703ca072604981e2838f071c0078072838f041c0498d05020e01cc28981c9038e0bb40ea813f039e024c6548709012613ec39188ab109200040a796251f9228a4060813728762dea0eac09316550726049834503c5041e38e81c903b207540eb88dd00ce1d0408382590cfe0e8476f81251355041e039810717a509660eb88dd00e607640838067237e07540e481bb04c2131c384826504be207445682590e41) (ReplayFast.packedGroup 6 0x2402024c233006e0c2c1128035002600b402482fd001600042d680690116108c3fc888f0f9e1f7c890806f00d605b42da4049806a00b411980370e760c6c024800b02ce1bfc0214049817e00b401b873b0016110c023c673008701a404d89ad00a500d6342800b006a0e8c303826f0d12010c112823311c600da021c68527c21d9c3a3802d052e2f9c8f985f0806b00d419b802d055500d634293e10ece1d1c01680470681004e01681a9002637f401a80130d0a010c9f08047a3e608e496240438352004c01688dd014100d600981a9005a4c72009c035002600b49614035802600b401a81a90d0a0a5c171834128a205cc0a54035806a004c0d4802d0d0a07a404c8113048e0c2c18380488027011c01681a900260cec19f88dd0b71004e02381a9005a1a143a1943d03d2026404e824701ca0c2c183801328a21e2c8dc800b0182045400289c51352010c045803700b204ac3524047805a00d43b381a90d0a47f201ac7670d0a4cc42c88599026a1b2a016c01105161da40168037006a1b0402381a91abd011e0168037006a1b040e794b6806b00b401b95cb05161da434286cb00f2011a016c769051603d40ba85d7005a0dcc17080f102bd00b607a802d02ea0a2c3b486850d96175c00588250c0e1a245578359085e238c11281bf02be52f414a80fd05b655cc01a4175955e0a2c3b486850d961914a1685d681eb3704557864505161da434286890d9e181c07a8271033a0dcc34882e100160d0c0ba81be833b002c344868505161da4367860703ae07844aa8175844a238a07ac645155e489492394b70ed21a141458645155e1b3c3038689001603d4042847b24aa467c0ba8955044a048408e89a682eb1d7ca0581751cee421c11b40f5a96e0a2c3b48685044e50d407a940b06c609ac73b4197806e013c1cd96070001002e0058d26831b002c11a415580160552078c00b01e102ae00580aa810f002c0434035801600d20c5c00b03cd010e00580428307002c0d8405180160142025c00b00950606005867082ff002c698417d80160faa0b8c00b11a905b6005890a82cf002c4c64165801623d20b0c00b11950576005818082a7002c20c41418016085209fc00b2c31007e005801e8267002ca15412b80164b8a094c00b1665049e0058c8a820f002c67b4105801623da081c00b22c50406005898a81db002c62240e38016313a06fc00b1741032e0058c7c8173002c63040b380162aa204dc00b17bd02560058d388117002c640407380162e12037c00b19c501a60058d1280bb002c59c4059801632ea029c00b146901360058a74808b002c540403d801632da01bc00b1a6d00ae1859040804b05940b0400b807a00dc0058d1b27aa22a43ff802b16f6009402288dd165607dcb0184d105da196a024d43b05c65142015c02b004a011402481410215012602282330d0200940269301052e35fc024812b14290136022802b02160092015c8dd004900a604a8058804b014c015804d0052009402286810e821c743b6875f11ca157a015c05300161c7431d8037005201a4102808b00560b8c290864b218100960228681008a00a45738037009a00944558741013601bc6d9893700b901be01b802511564c1c02ec0370dfa28a4a5d8b7a80a700a401288ab008a1d0401b86fd0cfa014c573809b1ace28a42388b7a80a700a414a8045036a00a4171805d00160814022867d0ece1d24014829500a624c48ef867d0a420334037826f04720fba037c8a1026901760268029008a19f401288ab103201a40058741006e4c1c00082e311ca533c8f980cd0abe0f642bb8837218a107c35e8aaa80a755f44a881b323f90136102802902ce0112024c08503fd00a6005803d006e2cac68d805300dd009e1eb85b10e821edc62980e70bd2518a005c027008a16c400594a10d4600a4119827f0be100a6022800b29421a8c11985b1004e354c2f88197156d002e01b8027009a0fa40228741007a012402e80bf040201cc5bd8b2b1a0a32a4a7f88ab1032002c0008127102604dc514400b9032212427d843f0c8a00dc0008565024e002cb128a29005204dc0e1408f8b6207aa039c037004e013402480450502349202ec045006e009c0268049050216c438e808f00ba46cc3448c530c0e00f46928b2b18da53fc45887852bf501760008037008a009c026804905020a1c01e84a31a4a2dec6368cd90b4e399cb10854309520c5c514831f016613d468240498092011401b8027009a2acc04780732aa6017401b84a30d0216c42e586450c8e139c2ff86070e4222d43f688a90ffe22ac40480371a4a2dec5e9815d1655023e2d88267041a1a8c26b4073806e009caa980450b621c748d9805d8d120172024c027067600dcaa98045009a1d0438e80bf039254cc03180490eda3b7434b95010c661fbc94a82670bfe0f641ff81830aee439a024c07312661a040ee80491ba60bf4058801c80bb00f401b8d2516f62f4c2d39621062a0682013c295008a023c013868102e20812013c08f008a1a0408085b10e2e1d0437d805d004e13ac10280b90ffa2dbc41382e311e20a2407785e50f5d017602285b10e2e1d0437d80370bd62b4a013c0450d0202e45b786a10b621c5c3a086fb0d5208c4049808f047a009c2ab868f03ba06340c482a5226d009e02285b10e2e1d0437d86810d52)))) (q (q (ReplayFast.packedGroup 6 0x166c2cb80ad09c62112085c6810016019c08581230b3e15840508536821710ac056410981a208cc131410581a64fcc06889f101c9034e6a980d1802a002c08380d11022034a076c01501bf014c18c809a81a7062c05940d180ce0254029816b013502469db80908197003c02c40918bde571a035c29700d5003e063800f0121029e03c89470db9003e007801080d7550c972405f8e0200aa024c0270092012e33d800a8093157404540278136005401388dd0265009e02480010e7a156c29e802700b204fc6fd40278aba022c29e80490aae000439e855b08861dc44258775236200540058047009601a446e805900be3c1c4fa863300de009c01b405f80b2306412992d2809700042ad8059090a155c2ae808b00921cf400a853d00160164380809b00d219ec379858511ba04cc41f4049802a01cc18a809a808f05fc0248047016501260bf804900961554045404b80e60004059817f00a6022c034809b026e1564400805d100654f40c187cd0ce620440438036809302cc307867b02c216ac0a0853d0809011e307855d0ab601cc045814100b20dec04d402b8a823bd200bc437117900563a1806b045a0c7c00a81470292011c0158309002e00dc3408049066a086c09e87170cbe024a024c8330bcd005e00a806b063e011c0158001028e04c400580491bfa465402580cb0122022c0378489123e051400b404b80d61d0c11680948093002c00a8149000204c43a1806b045a197c06f80cb0129011e035804700921204af84049808e35440358015000204c40058225046600dc2d680490d0e018c0699166808f0054000813100d6002c14b8d57061a00dc11285ad008e197c024c0a7111e1f7c89a808a808f121402c40158f0601ac00a80470fca165c17e404780d60054005831f032600dc2d685610002011c37c8313044a029c2f5888f00b21f7c4fa808a808f01ac2ab80d10e8601ac116831f002a064c0db80010016011c1bc80370b5a0a6c428831302fe0894053888b012a05b44088198808f01ac18f8015032606dc3a1822d012205142c085d508f22144023401580d60124af8806b0cbe01ac0ec801500d60c7c2ab8189030e0304025837900ae01ac0c6800100160a6c02f8313006e08942d680a71116223c42587cf132603b42a18b88814f1fe4045404b82da002a00ac06b039a01ac2ab8189052e0052024c74300d608b42ab86eb0dea1be41898d7f044a08bc02480750106506c0e68337034244c42f5801d0096255c8a140498df235fc18982250dea1bac000874300d608b418f800b1b52042408580a7070a255c246804b020a1a2404580590c0a0e7c0244105801600dc0b6822504164544161822280970414005801f009621cc0b6888c814f1be40358313047a155c053410b871e10ea084c6f902120c4a06fc9a5000901ae005874300d626f404580df002656b401b85ad00021e0c0a482971aa22054112858b0ff205a43e1806e81bf000406f89bd012a042c01b816726fa026a0b3c08b001616b414b80b30626188433a8225113222243fc410b9b02037e4de806b028e037c11985b10d021634115864f260210dc1c792210215037e0008131137a022c04a8069001600dc06591bf02d201bc0cb93bd2751032e045805902da059a035c06b00010266009878280d701ac01b803f001626f4045867b02fe025454e8099113221d429440998466026435a86890bcd01ae03589bd011501ae3228069001610fc21180cb005a004c06f806b0ab601bc06889a5032d037e0bf8059090a10fc0b686730f0602cc098938d0795032e322800b02fe16ac04a801f153a195a026c0cb01be09e402641a1828e550c30882fc80f7004406094bd2b8e148450b807b05da37440d9901c833b04dc07a4195aa023b7433e823b032a48fa0bac15f016505ce0b98a3b165e1884592417382e618543078b2882e72a9c3048a3882e33d542978f8c82d301a42b1806e817314fc2a180b882cf121448f404f87ea013a0b1c3f9009d057e313804e82bb13cc027415b89f2013a0aac62d009d052e30f804e826b2714002412b8cf615b2094c31517e902b613480ac822b1bfc46c41139062167207ac73f2c0901fe29f816900fd038e002813281c3150c468404782e2007c0f9804680cf019c02940478c72176c884403f8026354a01ad06f1f7a14bc83940178736013a009c017006e00fc00586730dfe1cec01a831b005a004c3e98042802700fc47280e1007e005c0058037002600d40168685052e011c20e8313072a00040ae81310a564f0443980b92722038a070c03f002600b434291bf008d005e01f8013005a1a1407080bf06ba03d40e381d1002e052c2f8401788a2007400b80b10e3503d6342828d1bc1038601f88e5005a1a14085816281330a7c1e6403f807e00d49668013005a1a1414b800b000202642f8815b029600dc02b85ad01c1026646e809881c3022c0b685c68133004c14b803f005a1a140238be723e5011e131856a807f00d418d802d00021cf40058443137a00fc0238036807f004c3428099048e018414b9543062600b400589bd199a3ad4098803500023b741de87f70fe21ba4326841f0d9218fc01f815d024e14ec050c8591022021a04cc24102a90126070820a8027012411980370e760c2c01a8013063600b400586ff0ce6010c17e8129047a) (q (ReplayFast.packedGroup 6 0x1a005c82b132d001e016808b001619ec0038053004201a4033802b01be1bfc009814100e6005c007806f0eea46c4a4a8000800f005c48a800b02ea00ac0098017001e005400081690aee00b405c8047000e002c0028045067600bc86990e90d0a15c4537863f00662dbc20e8073006e0e5418a903a8067050400a8045005a002c37f802b00c6010a00ac0150ece005c2a98005068e4a4a00ac02b002600b400b8015009100b600b800f004200040b48577017e1564003802b000a036c59e80130d0e011419d8e3d21a6457422c857107be4d0c3b6950121ba021487580370ca608dc82840219856005a00ac0d903b257c43c8825711da1692003c017005a156c2f580a3005a005c20e801500560114002833b0932248410394e3005e001c871804f1d4d001e01e870d0932081c2ad86bd0d8603742f593db083a055c24b80071d4e3d0487290710242043c010846704a21bbc7ca80c921b202343d88032805f00bc32190e2805b00ac0098073005a022c029805900ae00ac00980170096000456e848700a1012e015801700161bfc009814100960134021405980ae00ac009814100161bfc0258017008a00141a38add0085015e0168049808e00ac009802b02c2054c0338017009201364728132809300ac0a0800b0dfe04fc8a440478056026a022c02b01c500b6016800b002e02fc0ba402d8056004c0168072807b001456f8420805b00f40168017017e190c00b80bf000a0174029802b0136004c0b0800b0dfe01143398037010e1a4c032404580ce03d409b8000807b00ac0098017017e038a016c02b0026058403383b9005a05fc0158013002e02fc2ac800b000a04cc19d8e4722ba036c2f4947324061db40ca8036805b005c05f800f02c900ae0528016803f02048e64017816600ac00b802d003e52f4060800b0c420164045812b090604d4037401f80b2002c01686210056022c0f6887b0f9e05b400f80370b6a000200fc00b005a1884015808b03da21ec3ec8017003e011c0b6854d0e7e460418b8053063e01a4783806f0f9e1abc223841f10ea226435a8689286a0174340808f0422191c0bf863b0dee1ba40fb89df2061007e015808b005a002c31086af002e011c2a6839f03da21ec43a87d9113200f4039810300d20a5c35a86b9235a3c1c13a805700de0394048801e807b005c03d812b090a0002015c443007a005c02380f100e6014c02c8141062e01140158000808b005c0788073007a014c18b814100ce0044023841f0f1201a43ba91b10002016400b80f100e600440238679292a030403782ed0f160f3c15383a7096d00f615c8016805b02540168016804f14bc0004017804e025402c803d00a6005c04d402b826e00aa00bc027002e0c64023814108ae206c02280b305c61c0401e8067008e01240bf86151a9d012614a803d00ce1c5c10f800a808b04cc97f80b2807b237401e801500e500f604d805d01560124966831505ea04cc01380d70f2204c4167880910360d3c026854d007a04a4022404985ea04cc02480d7008e110c18a873f01ea4cec41f4027802601cc01388dd004e0004221800b002605840a0804700ce1dec3ec805900a6121409b880300be0ebc0c189932bf2107c0dd839502da13acaac40278002110c00980470266009c033816100ba067402940278886024c04d92cd008e009c009813302820c5441f8775254606ec06b818702620b3c02e4093845a4f8c1a340638cf6022a023c0470096022a023c093005a018c17a8047026602640058673006e1d3404d80ab010e01960c08838808f011c0024063812600b40098072808f024c016801300e6024c0058673006e026402380530e821574a998063024a17b48d584ca808f024c0168013008e04cc032805900ba00040b48578808f024c0168013001619cc01b866f23e603341909501008e1e3c22f40998126002c3398693006d019603280950132002c33980370e821fbc0bf83f7005a004c099913900ba02cc00980730526026c3a681f71002473c09881bb05fa060204cc00b0ce600dc181882681270254032c677001501860d681a50259016e4a68cda807f42ec0278e9a803705540a58a9a8027000401f8131003600dc00b801300163544112805b01da022c33980e080b7005406f80170e8644e400586ff007e04c400a8067003600dc33980131aa208942d68d8700b610940838773087e01a4033811b0ea21f442b38053013604040c080431a961f1499b825d01d1016e2448485019601ba01fc099002d006e01f8017802a0344056829b1afe005c058805a802f034400b80e5046602b4985948b05361a043a1801b058e10b445e8391104d006e8ef80ac802f03440568015002e006c8ef405b853635fc119930b240a1a0410d813d199a016a00dc29b11fd005e06880ad04664c2c34080150126006c030806500f2005a030c0d10d0202b4049801b053635fc05e800129160b140988233001600540338061124a077c219864d08f6363c05b85590aaa049c0b480a10a6902de230832703721db405b8975076502de3b685a50b36047431d841a812708cc049835d0039024e14d948b058e086c04940ad820a034c9f9801501a208cc340810912aa0d74324801d1afe07c440680bd016202dc000813104e219346fa841f08a61144374832728761db4340810b023a) (ReplayFast.packedGroup 6 0x1c3c00982c90bc20edc42088a50d0e039c0188097017600040ae802d10ee006a018c00701ae451c39580fa804b001c00c8017005a143c00791ed02b6145485b401d800e005c2e5801d0c7a1d84ae98007002e0064aa993a1005a031c4dc850f02ba16ac0af92cd23da0314241849d049a213200ec00700324e84aa9801702be031c56a91ed025e031485693f12149005e00380192aa64e8401680170c0e18d431b9555003a26e400792cd09a207dc37f8abf159e2cdc012873f062a19dc6ce401d800e006400b86352aaa18dc9d0802d0a1e031c29291ed09da084480f81f7003a4194012cacf04f22cda00ec007003255549d08211203e07dc292824329c21e2c01c90c30496134a00bc00700324e744dc802d0a1e005c063852523da13b48604017800e006400b93392aa9006600380210a4a001c01092c928760c6c3c180b11aa200741338225052e1d0c01680f9046600d43ad80310c0e18d439381f30fb612bc01b8041203e07dc1588d09008613540128019065213b466d4025800e008496480310c6a0c6c6a882332876099c07c81f3006e00b411286070f0602c43a18297006a1c9c3ed823f047a00743ad81171212010480f82b1008600940fb897d0d2a00fc0198dbd26fe16a44f984048087407c10b80ff1f21010601e8a9b11c62a8a01bc007004200c431a86070636354411992c9044a00dc01e8a3d11c628e201bc00706363544a1d803104660084964863503e603e4133901f008203fc01b4041800e1d0ca1d831b0f0602c46a8801d052e00d4018872700321d6c3ed84af047e08f408b803f005a110485b8ae318a213b45744031800e0c6c01a803f2876354411980f900424b24133878305ea29cc8b58dd903e601047c78031147e4d6483490c9216a044423580711ff50106003831b0f0629cc6ec916b1aa203e401092c904ce00b40b9832900822a9c54d8609000e336c68484ed018e29fa020d01f0432456201fc007287600843c180b1003a0a5c3a183910dde0e243938412806b001c18d8d51287608fc01092c90f0602c400e8267052e00b472287330e6e1cbc9008dd90c0e14f400a8715006a102420781110982107c000803f016a00ac1c9805a807f0c6c3c1943b1aa208cc01680c1044a04c44ac8ff5007e19746d28349159500fe57e8b1f1d622c2201bc4d3042d00d6a1d831b1aa208fc9008783016205e4030814e805b001c3b1802d006a00dc18d803f0a3e1ccc37680411aa250ec11f8a2324010106003802d006a00dc01f93df2aaa4e84108901f03ee1314aa985ab0a1a26e43b1851f0e661bb4373860722760a9c060840d23da120c3698af0807f001c01b802d006a008428689b9018e148c8f6824f216d00de8488007005a00d456887630dce1bb46de833b239200dc3af80cd047e01aa01ec2b3154100de003802d006a0cec8e48ad10dda148c511403586d2001a017c17d212900b6897800680572a242b18a92803715dc0108011000a47b404b89b90a1e056c92f85631f96212409b886928de2d2a009c0132426006c06b9623040e06440c2401b840e001c06380050022008419d809d0036143428a802b000e01d4286918a803701e403a8581000e006c04e80c7000a0044010833b0b3e00ae015850f212100ae002801100420cec50f91ed02b642da00dc007013a022403a80770036031c08c8523122600ac1538119000a0434909801100420cec55d820d005a38d401780b5059611b44ce901f1f823fc47c181f508b900be00289b4805b0084008800501aa025a015c00712260014086872909d6027c04e9213002201b403c807500420cec06185711c4e0f9469d83df14de2aec318845b06ea000401580cf006a143c8f695531372025c496807e805700140088021067602d402094b50a5e39cc80f844102e23c7c7a28fae8037001c0639213000a0044010833b1b9a2b54966802b005e1bb415787350e62043408f87590eb60024103915500ee01d403c89131576000401685dd0ae200dc7c7801b154e057c69240378e7a001400880210676050c01a93a123da554c0af80c5125a460201ace35006a26444d08279136500b637687bf113e00b2017d1c7000d00b619d81c5000203dc71a805b016a26c2015c00715aa37340108011000a03fc08c8207105e45ac03c89132abe08441f2807d00010086003802d052e004400282f128760334010820700ea0f9a010c00705e200ac010802f007e42b2017c00705e20084017803f000e0bc40158e96805f001c178802b009e429a016d1d3000d00ae00382f1000e008456a8007052e50ec0108011000a076c015870f07ca4fc403c8207055612fa015c74312ae0f8c7139343010626ec4c34021800e0a5c3a1802b0e5a1ca4a1d8515019a1e74003802b0e5a50ec08c82970e861ca4010817a8057001c002802b05e200da015c007052e471c00880050056288c003874305e2292c3b192928057001c14b82f1238e03348e980c7002200140ed8743005e0bfc11985ef00561ccc45280190f3a1d8431e80a923c205ec6f382068057001c14b82f1000a00448e9802f05fe08cc11f802d0dd61ba4387872722ae029c0154037806612d409d863c806750ec07f80fd1bb20562017c0770b721b72016c011000a0aaa015d5bd0d95008625588a4802f554c30793a0802b031c003401385e2))) (q (ReplayFast.packedGroup 5 0xec96480010d56175423e847b033d000600380210076000c00585cb0426407c004802d001a04e4000816f08f215fc8b790992126423c436818f1fe2096c2e7846b2116008c84b84091d25000600385cb0006008400681390076002c00480011bb207e47e0908f004e4252000c0030042003400585cb0426407c00480110b9e00048498f83097a4252000c0070016084c80f825b027200ec01685d5068221b40c781af035200041058017217e43148598ff9081211ac0118ab8802f007400b40119f22431c25e90c2801b001c01d800b0b96084c80f8009005a526c0fc816f0021000e00385cb00061494003800b001200ec96486ab0baa4242001c007001600240018021007607e48484003800e000c2928007001200b401d816f2121000e2e5802d003604e40108cd1000642e42c290b68007001c01d800b0012000c84c80251ff9000e00392c90076002c2e58213203e00242e780290812003484880070076002c9f983410522063c0d490631ebe000c74240298016002484b8ffb004b06a41a040218a4a001a00dc0070016172c109901f001200b48558cd129361494003901f007600e42c2834103523fcc2e98ffc8023407c01c90ab097a1faa007c01100420cea005c001000e02140408077001200b42be800f004a006c7149095006200743888ad50a2a424c00580d71b7a2a6437b84df14be00a2005c0310102006c0158009010a00b42be9095004a006400785b902a23fc40058fc080630094268400b800e0024016801d0a2a424c2c2800a8057021404080770f0650ec48b95b68037006400d4025800e0064004933900420cec848401d805607dc02d400f800e00748db8711001e0204042802d0afa01dc0048ad52ba614543a9801b212a424c01280d71b7a2a6437b84df10ae00a616e908b1d26072c1e78162804b001c28a8009212600b48db85b91fe21614591401b8036001a00ec00701020214016857d0012005c84a801900370ceca1d82971b52474cadb4019857a001a004c007057a002200bd32d1645004e49f80068013001c00980052672001c009829506361c4c16c802d10620b5c00282a91c5a354407988dd018e5674077852501d6053496681130eb21d4c0048e2b041e0c8c9ba8085049216e400f85ef22d24e240cd83ef0722281ca248001157a082c00b80190036007401290651fee3f24014813700e100960118a36803b42a40118ff280370f042f9401999c233643588114802f00b466d805b0ede42fc65584ed1a0d004e00380c70032554c00b91ed018a427c00380192aa6005c8f680c5004a26e4016850f02ba4b34928884910d2211c8d8801d2aaa) (q (ReplayFast.packedGroup 4 0xe0038001052a1c4c16d80030406068a001c00700020a5438982d705b606cc80f800b0006005400980051062336c0fd811310ba4c74292829d0eb24dd407f8017001e085a006c0070002004c41882950e26172c0898759001a4dd4066821b12de0b6c16b81b3002e09c442e82330279005e000801307de08cc6b4400d800e172c000800b000a0a54389800d0a4a47743a99375128a1e2c3ed86030722005c00cc2db01fe082200bc0070b96000441881f30006004c0048e2d113a38ac3009049211e426413c865317b1003600080150012001c4188cf500260a8c46e8bdd146658344d6400b800e0004002939d0c6a533a001c00700020a546de80070002005450591df001a002c4188aa700260a540048003153619dc00c801714ad00660d388ff12f5005e4b6883e8023001c0578000801b002c0008005005a4b342a58549299602fc4ca400b805a2a4a001ca57037a2672000c007001a01540038003001a000400580c70032149499c81f927e617541a0833b23960a44355943b052e550c2f7817719b60044119803d001f00b452684d509da41945eb82791a5d0006000800d801e000a000c007001600048db800d2396000a006c007000214448db8711001605dc00181f9067645c43dc400380124242000c0070b96002c00480030042) (ReplayFast.packedGroup 2 0xe0bc40038001000a4ce400380030016000400282950e26002401681130ea614949ba80cd0c061f6c006889d041e424c846908b003e00ba006c00700021c4c14a81130ea6002c9ba80cd0fb6180c00285250031000e003800d0016005400080050012000c0088cdb113a149484984ed195d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40991 : (runProg 6 (evenMask 217) (s40991,get4 s40991 0) p40991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h40 h63 h64 h69 h76 h82 h84 h86 h90 h94 h104 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u86 (R u82 Z895 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s40991 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R (R Z7463 u40 40) u104 104),(R u1 Z4 1)⟩,⟨Z938,Z5016,Z938,Z938⟩,⟨Z1847,(R (R Z5671 u63 63) u127 127),Z1847,Z1847⟩,⟨Z2663,Z6452,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z330 71),Z3786,(R (R Z7724 u40 40) u104 104),(R u71 Z330 71)⟩,⟨Z1207,(R Z5155 u84 84),Z1207,Z1207⟩,⟨Z2083,(R (R Z5752 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u126 (R u86 Z2807 86) 126),(R Z6769 u28 28),(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4319,(R (R Z7825 u40 40) u104 104),(R u76 Z575 76)⟩,⟨Z1471,(R (R Z5472 u63 63) u127 127),Z1471,Z1471⟩,⟨(R Z2267 u12 12),(R Z5839 u114 114),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6998 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z693,(R (R Z4707 u63 63) u127 127),Z693,Z693⟩,⟨(R u65 Z1689 65),(R (R Z5583 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6100,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3328,Z7247,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R Z7593 u28 28),(R u1 Z37 1)⟩,⟨(R (R Z994 u18 18) u28 28),Z5038,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1877,(R Z5696 u114 114),Z1877,Z1877⟩,⟨Z2679,Z6520,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z368 71),Z3833,(R Z7744 u28 28),(R u71 Z368 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2161,(R Z5774 u114 114),Z2161,Z2161⟩,⟨Z2863,(R Z6846 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4466 u63 63) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1556,Z5492,Z1556,Z1556⟩,⟨(R u76 Z2286 76),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7059,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4953,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1732,Z5606,Z1732,Z1732⟩,⟨Z2503,Z6188,Z2503,Z2503⟩,⟨Z3382,Z7277,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z160,Z3672,Z7631,Z160⟩,⟨(R u86 (R u82 Z1114 82) 86),(R Z5104 u84 84),(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1931,Z5713,Z1931,Z1931⟩,⟨(R Z2717 u84 84),(R (R Z6584 u40 40) u104 104),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨Z440,Z3876,(R Z7764 u28 28),Z440⟩,⟨Z1369,Z5431,Z1369,Z1369⟩,⟨Z2202,(R Z5792 u109 109),Z2202,Z2202⟩,⟨Z2917,Z6894,Z2917,Z2917⟩⟩,⟨⟨Z623,(R Z4567 u114 114),Z623,Z623⟩,⟨(R Z1604 u127 127),(R Z5513 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2354 62),Z5918,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7140 u40 40) u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z779 u12 12),Z4975,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1782,(R Z5625 u109 109),Z1782,Z1782⟩,⟨Z2581,Z6260,Z2581,Z2581⟩,⟨Z3430,(R Z7353 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u86 Z289 86),Z3752,(R Z7688 u28 28),(R u86 Z289 86)⟩,⟨(R u71 Z1161 71),(R Z5133 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1975,Z5736,Z1975,Z1975⟩,⟨Z2761,(R (R Z6656 u40 40) u104 104),Z2761,Z2761⟩⟩,⟨⟨(R Z514 u12 12),(R Z4099 u114 114),(R (R Z7788 u40 40) u104 104),(R Z514 u12 12)⟩,⟨(R u90 Z1421 90),(R (R Z5453 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2237,(R (R Z5815 u63 63) u127 127),Z2237,Z2237⟩,⟨(R u57 Z2946 57),Z6939,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z657,(R (R Z4626 u109 109) u114 114),Z657,Z657⟩,⟨Z1642,Z5546,Z1642,Z1642⟩,⟨Z2401,Z6024,Z2401,Z2401⟩,⟨(R u126 Z3301 126),Z7193,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z801 76),(R Z4996 u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1814,Z5653,Z1814,Z1814⟩,⟨Z2644,Z6336,Z2644,Z2644⟩,⟨Z3503,(R Z7413 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R (R Z7474 u40 40) u104 104),(R u1 Z12 1)⟩,⟨Z943,Z5022,Z943,Z943⟩,⟨Z1854,Z5678,Z1854,Z1854⟩,⟨Z2667,Z6468,Z2667,Z2667⟩⟩,⟨⟨Z334,Z3803,Z7729,Z334⟩,⟨(R u86 Z1222 86),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u57 Z2095 57),Z5758,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2825,(R Z6808 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z579 76),Z4362,Z7832,(R u76 Z579 76)⟩,⟨Z1485,Z5477,Z1485,Z1485⟩,⟨(R u76 Z2272 76),(R (R Z5846 u63 63) u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u57 Z3022 57),Z7016,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4727 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1698 65),Z5589,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2477 u64 64),Z6120,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3339,(R (R (R Z7252 u28 28) u40 40) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,Z7598,(R u1 Z44 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5046 u63 63) u114 114) u127 127),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1893,(R (R Z5701 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2683,(R Z6536 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u1 Z392 1),Z3858,(R Z7750 u28 28),(R u1 Z392 1)⟩,⟨Z1341,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1341,Z1341⟩,⟨Z2173,(R (R (R Z5778 u63 63) u114 114) u127 127),Z2173,Z2173⟩,⟨(R Z2875 u127 127),Z6854,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4514,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1579 u63 63),(R Z5496 u114 114),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2299,Z5864,Z2299,Z2299⟩,⟨Z3105,Z7073,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z739 71),Z4957,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1740,(R Z5611 u114 114),Z1740,Z1740⟩,⟨Z2507,Z6204,Z2507,Z2507⟩,⟨Z3388,(R (R Z7285 u40 40) u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3708,(R Z7643 u28 28),(R Z166 u12 12)⟩,⟨Z1129,(R Z5112 u84 84),Z1129,Z1129⟩,⟨(R Z1948 u40 40),(R Z5717 u109 109),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2723,Z6600,Z2723,Z2723⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z3881,(R Z7768 u28 28),(R (R Z466 u12 12) u26 26)⟩,⟨Z1375,Z5436,Z1375,Z1375⟩,⟨Z2213,Z5797,Z2213,Z2213⟩,⟨(R Z2927 u104 104),Z6914,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨Z631,(R (R Z4586 u63 63) u127 127),Z631,Z631⟩,⟨Z1609,Z5519,Z1609,Z1609⟩,⟨(R u62 Z2362 62),Z5964,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u62 Z3183 62),(R (R Z7158 u40 40) u104 104),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u76 Z785 76),Z4981,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1790,Z5634,Z1790,Z1790⟩,⟨(R Z2586 u18 18),(R (R Z6276 u40 40) u104 104),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3451,(R Z7358 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3759,(R Z7695 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R Z5138 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),(R Z5740 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2769,Z6672,Z2769,Z2769⟩⟩,⟨⟨Z519,(R Z4146 u84 84),Z7794,Z519⟩,⟨Z1427,Z5457,Z1427,Z1427⟩,⟨Z2241,(R Z5821 u109 109),Z2241,Z2241⟩,⟨(R u121 Z2955 121),Z6968,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z664,(R (R (R Z4647 u63 63) u109 109) u127 127),Z664,Z664⟩,⟨Z1652,Z5552,Z1652,Z1652⟩,⟨Z2406,Z6040,Z2406,Z2406⟩,⟨(R u126 Z3305 126),(R Z7217 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z808,Z5002,Z808,Z808⟩,⟨Z1818,Z5659,Z1818,Z1818⟩,⟨Z2648,Z6404,Z2648,Z2648⟩,⟨Z3515,Z7423,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3609,(R (R Z7482 u40 40) u104 104),(R u1 Z16 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5028 u63 63) u127 127),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1864,(R Z5685 u109 109),Z1864,Z1864⟩,⟨Z2671,Z6484,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z339 7),Z3818,(R (R (R Z7736 u28 28) u40 40) u104 104),(R u7 Z339 7)⟩,⟨(R Z1233 u84 84),(R Z5176 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2123 121),(R Z5764 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2837,(R (R Z6834 u40 40) u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u76 Z583 76),Z4382,(R (R Z7843 u40 40) u104 104),(R u76 Z583 76)⟩,⟨(R Z1497 u94 94),(R (R Z5482 u109 109) u114 114),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2276,(R (R Z5851 u63 63) u127 127),Z2276,Z2276⟩,⟨(R u121 Z3047 121),Z7026,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4906 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z5594,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2484,Z6136,Z2484,Z2484⟩,⟨Z3355,(R Z7256 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3647,Z7610,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u86 Z1053 86),(R (R Z5053 u63 63) u127 127),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1898,Z5705,Z1898,Z1898⟩,⟨Z2697,(R (R (R Z6551 u28 28) u40 40) u104 104),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z418 65),Z3862,(R (R (R Z7754 u28 28) u40 40) u104 104),(R u65 Z418 65)⟩,⟨Z1358,Z5421,Z1358,Z1358⟩,⟨(R Z2185 u122 122),Z5783,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2882,(R (R Z6869 u40 40) u104 104),Z2882,Z2882⟩⟩,⟨⟨Z599,Z4534,Z599,Z599⟩,⟨Z1584,(R (R Z5502 u63 63) u127 127),Z1584,Z1584⟩,⟨Z2313,(R (R Z5868 u63 63) u127 127),Z2313,Z2313⟩,⟨(R Z3119 u122 122),(R (R Z7102 u40 40) u104 104),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z746 71),Z4961,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5615,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u121 Z2544 121),Z6220,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3415,Z7298,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3716,Z7657,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5118 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,(R (R Z5724 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2732,(R (R Z6612 u40 40) u104 104),Z2732,Z2732⟩⟩,⟨⟨(R u90 Z472 90),Z4062,Z7778,(R u90 Z472 90)⟩,⟨Z1385,Z5443,Z1385,Z1385⟩,⟨Z2222,(R (R Z5801 u63 63) u127 127),Z2222,Z2222⟩,⟨(R u57 Z2935 57),Z6923,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z4595,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5531 u63 63) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2368 62),Z5984,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7168,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u76 Z791 76),(R Z4985 u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1794,(R Z5640 u114 114),Z1794,Z1794⟩,⟨Z2623,Z6300,Z2623,Z2623⟩,⟨Z3458,Z7367,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),Z3764,(R (R Z7700 u40 40) u104 104),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z5143 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),Z5744,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2774 62),(R (R Z6688 u40 40) u104 104),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4166 u84 84) u114 114),(R (R Z7803 u40 40) u104 104),(R u76 Z526 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5463 u63 63) u127 127),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2245,(R Z5828 u109 109),Z2245,Z2245⟩,⟨(R u121 Z2959 121),Z6979,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z679,(R (R Z4671 u63 63) u127 127),Z679,Z679⟩,⟨(R Z1656 u94 94),(R (R (R Z5565 u63 63) u109 109) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2427 u63 63),Z6056,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3318,(R (R Z7233 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z917,(R Z5006 u114 114),Z917,Z917⟩,⟨Z1826,Z5663,Z1826,Z1826⟩,⟨Z2655,Z6420,Z2655,Z2655⟩,⟨Z3522,(R Z7444 u28 28),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,Z7584,(R u65 Z27 65)⟩,⟨Z977,(R Z5034 u109 109),Z977,Z977⟩,⟨Z1868,Z5691,Z1868,Z1868⟩,⟨Z2675,Z6504,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z362 71),Z3827,(R Z7740 u28 28),(R u71 Z362 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5181 u84 84) u114 114),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2147,Z5770,Z2147,Z2147⟩,⟨Z2854,(R Z6842 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4419 u63 63) u127 127),(R (R Z7847 u40 40) u104 104),(R u76 Z587 76)⟩,⟨(R u62 Z1516 62),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u76 Z2281 76),(R Z5855 u114 114),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z3060 121),(R (R Z7030 u40 40) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4915 u84 84) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,Z5599,Z1723,Z1723⟩,⟨Z2493,Z6168,Z2493,Z2493⟩,⟨Z3375,Z7262,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3663,(R (R Z7624 u40 40) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R Z5096 u84 84) u114 114),(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨(R (R Z1921 u69 69) u109 109),(R Z5709 u109 109),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨(R Z2713 u114 114),(R Z6568 u28 28),(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R u65 Z427 65),Z3868,(R (R (R Z7760 u28 28) u40 40) u104 104),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),Z5426,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2189,(R (R Z5787 u63 63) u127 127),Z2189,Z2189⟩,⟨(R (R Z2904 u40 40) u64 64),(R (R Z6877 u40 40) u104 104),(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨Z615,(R (R Z4551 u63 63) u127 127),Z615,Z615⟩,⟨Z1600,(R (R Z5508 u63 63) u127 127),Z1600,Z1600⟩,⟨Z2320,(R (R Z5872 u63 63) u127 127),Z2320,Z2320⟩,⟨Z3124,(R (R Z7123 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z754,Z4967,Z754,Z754⟩,⟨Z1765,Z5621,Z1765,Z1765⟩,⟨Z2561,Z6244,Z2561,Z2561⟩,⟨Z3424,(R Z7333 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),Z3737,(R (R Z7678 u40 40) u104 104),(R Z268 u22 22)⟩,⟨(R u7 Z1146 7),(R Z5127 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1971 u104 104),(R (R (R Z5731 u63 63) u109 109) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2741,Z6632,Z2741,Z2741⟩⟩,⟨⟨(R u76 Z479 76),Z4082,(R (R Z7782 u40 40) u104 104),(R u76 Z479 76)⟩,⟨Z1390,Z5447,Z1390,Z1390⟩,⟨Z2233,(R (R (R Z5806 u63 63) u114 114) u127 127),Z2233,Z2233⟩,⟨(R u57 Z2940 57),(R (R Z6927 u40 40) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z653,Z4610,Z653,Z653⟩,⟨Z1638,Z5537,Z1638,Z1638⟩,⟨(R u126 Z2391 126),Z6004,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 Z3201 126),(R (R Z7183 u40 40) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z797 76),Z4991,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1802,(R (R Z5649 u63 63) u127 127),Z1802,Z1802⟩,⟨Z2637,Z6316,Z2637,Z2637⟩,⟨Z3472,(R (R Z7383 u40 40) u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3780,(R (R Z7713 u40 40) u104 104),(R u71 Z322 71)⟩,⟨Z1200,(R Z5148 u84 84),Z1200,Z1200⟩,⟨(R u71 Z2021 71),Z5748,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2786 62),Z6712,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z538,(R Z4182 u84 84),(R (R Z7811 u40 40) u104 104),Z538⟩,⟨Z1459,(R Z5467 u114 114),Z1459,Z1459⟩,⟨Z2253,(R (R (R Z5834 u63 63) u109 109) u127 127),Z2253,Z2253⟩,⟨(R u121 Z2963 121),(R Z6992 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z685,(R (R (R Z4691 u63 63) u114 114) u127 127),Z685,Z685⟩,⟨(R u1 Z1666 1),(R Z5574 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u109 109),Z6076,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3322,Z7241,Z3322,Z3322⟩⟩,⟨⟨Z928,Z5012,Z928,Z928⟩,⟨Z1833,Z5667,Z1833,Z1833⟩,⟨Z2659,Z6436,Z2659,Z2659⟩,⟨Z3548,(R Z7450 u28 28),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z7466,(R u1 Z5 1)⟩,⟨Z940,Z5017,Z940,Z940⟩,⟨Z1848,Z5673,Z1848,Z1848⟩,⟨Z2664,(R Z6456 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z331 71),Z3789,(R (R Z7725 u40 40) u104 104),(R u71 Z331 71)⟩,⟨(R u86 Z1210 86),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u57 Z2086 57),Z5754,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2812 126),(R (R Z6774 u40 40) u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4321,(R (R Z7826 u40 40) u104 104),(R u76 Z576 76)⟩,⟨Z1472,(R Z5473 u109 109),Z1472,Z1472⟩,⟨Z2269,(R Z5841 u114 114),Z2269,Z2269⟩,⟨Z3018,(R Z6999 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z696,(R (R Z4718 u63 63) u127 127),Z696,Z696⟩,⟨(R u65 Z1692 65),(R (R Z5585 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6104,Z2454,Z2454⟩,⟨Z3333,(R Z7248 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R Z7594 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z996 u18 18) u28 28),Z5040,(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z1879,(R (R (R Z5697 u63 63) u114 114) u127 127),Z1879,Z1879⟩,⟨Z2680,Z6524,Z2680,Z2680⟩⟩,⟨⟨(R Z386 u104 104),Z3835,(R Z7745 u28 28),(R Z386 u104 104)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2162,(R Z5775 u114 114),Z2162,Z2162⟩,⟨Z2864,(R Z6847 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4467 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1574,(R (R Z5493 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u76 Z2287 76),(R Z5860 u114 114),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7061,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4954,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,(R (R Z5607 u63 63) u127 127),Z1734,Z1734⟩,⟨(R Z2504 u104 104),Z6192,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3384,(R (R Z7278 u40 40) u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3675,Z7634,(R Z162 u12 12)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R Z5105 u84 84),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1934,Z5714,Z1934,Z1934⟩,⟨(R (R Z2718 u84 84) u114 114),Z6588,(R (R Z2718 u84 84) u114 114),(R (R Z2718 u84 84) u114 114)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z3877,(R Z7765 u28 28),(R (R Z461 u12 12) u26 26)⟩,⟨Z1372,Z5432,Z1372,Z1372⟩,⟨Z2207,(R Z5794 u109 109),Z2207,Z2207⟩,⟨Z2922,(R (R Z6896 u40 40) u104 104),Z2922,Z2922⟩⟩,⟨⟨Z625,Z4570,Z625,Z625⟩,⟨(R Z1605 u127 127),Z5514,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2356 62),Z5930,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7143,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z780 u12 12),Z4977,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1787,(R (R Z5626 u109 109) u114 114),Z1787,Z1787⟩,⟨(R Z2582 u18 18),Z6264,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3441,(R Z7354 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u86 Z293 86),Z3754,(R (R (R Z7692 u28 28) u40 40) u104 104),(R u86 Z293 86)⟩,⟨(R u71 Z1163 71),(R Z5135 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1976 u104 104),(R (R Z5737 u63 63) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2764,Z6660,Z2764,Z2764⟩⟩,⟨⟨(R Z515 u12 12),Z4114,(R (R Z7789 u40 40) u104 104),(R Z515 u12 12)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5454,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2238,(R (R Z5816 u63 63) u127 127),Z2238,Z2238⟩,⟨(R u57 Z2947 57),(R (R Z6941 u40 40) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z658,(R (R Z4627 u109 109) u114 114),Z658,Z658⟩,⟨Z1649,Z5547,Z1649,Z1649⟩,⟨Z2402,Z6028,Z2402,Z2402⟩,⟨(R u126 Z3302 126),(R (R Z7197 u40 40) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z802 76),Z4998,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1815,(R Z5655 u109 109),Z1815,Z1815⟩,⟨Z2645,Z6340,Z2645,Z2645⟩,⟨Z3505,Z7416,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3593,(R (R Z7479 u40 40) u104 104),(R u1 Z13 1)⟩,⟨Z961,(R Z5023 u114 114),Z961,Z961⟩,⟨Z1858,(R (R Z5679 u63 63) u127 127),Z1858,Z1858⟩,⟨Z2668,Z6472,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z335 7),Z3805,(R Z7733 u28 28),(R u7 Z335 7)⟩,⟨(R u86 Z1223 86),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R u121 Z2112 121),Z5759,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2826,(R (R Z6813 u40 40) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4365 u63 63) u127 127),(R (R Z7833 u40 40) u104 104),(R u76 Z580 76)⟩,⟨Z1487,Z5478,Z1487,Z1487⟩,⟨Z2273,Z5847,Z2273,Z2273⟩,⟨(R u57 Z3033 57),(R (R Z7017 u40 40) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4729 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1700 65),Z5591,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6124,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3351,(R Z7253 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z7603,Z88⟩,⟨(R Z1047 u22 22),Z5047,(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z1894,Z5702,Z1894,Z1894⟩,⟨Z2684,(R Z6544 u28 28),Z2684,Z2684⟩⟩,⟨⟨(R u1 Z398 1),Z3859,(R Z7751 u28 28),(R u1 Z398 1)⟩,⟨Z1352,Z5418,Z1352,Z1352⟩,⟨Z2177,Z5779,Z2177,Z2177⟩,⟨(R Z2876 u127 127),(R (R Z6858 u40 40) u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4522 u109 109),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1580,(R (R (R Z5498 u63 63) u114 114) u127 127),Z1580,Z1580⟩,⟨Z2304,(R (R Z5865 u63 63) u127 127),Z2304,Z2304⟩,⟨Z3114,Z7075,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z740 71),(R Z4958 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1743,Z5612,Z1743,Z1743⟩,⟨(R u57 Z2509 57),Z6208,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3390,(R (R Z7286 u40 40) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3710,(R (R (R Z7647 u28 28) u40 40) u104 104),(R u76 Z185 76)⟩,⟨(R u7 Z1132 7),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1949,Z5718,Z1949,Z1949⟩,⟨Z2726,Z6608,Z2726,Z2726⟩⟩,⟨⟨(R u76 Z467 76),(R Z3903 u84 84),(R (R Z7771 u40 40) u104 104),(R u76 Z467 76)⟩,⟨Z1378,(R Z5437 u114 114),Z1378,Z1378⟩,⟨Z2216,Z5798,Z2216,Z2216⟩,⟨(R Z2928 u104 104),Z6919,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z637,(R (R Z4587 u63 63) u127 127),Z637,Z637⟩,⟨Z1614,(R (R Z5520 u63 63) u127 127),Z1614,Z1614⟩,⟨(R u62 Z2364 62),Z5968,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u62 Z3191 62),(R (R Z7163 u40 40) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z787,Z4982,Z787,Z787⟩,⟨Z1791,Z5636,Z1791,Z1791⟩,⟨Z2613,Z6284,Z2613,Z2613⟩,⟨Z3452,(R Z7359 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3760,(R Z7696 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R Z5139 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),(R Z5741 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2770,(R (R Z6676 u40 40) u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u76 Z522 76),(R Z4150 u84 84),Z7795,(R u76 Z522 76)⟩,⟨(R u76 Z1430 76),(R Z5458 u114 114),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2242,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2242,Z2242⟩,⟨(R u121 Z2956 121),Z6971,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z675,(R Z4651 u114 114),Z675,Z675⟩,⟨(R Z1653 u94 94),(R Z5553 u114 114),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2423,Z6044,Z2423,Z2423⟩,⟨(R u126 Z3306 126),(R (R Z7222 u40 40) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z823 1),Z5003,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,Z5660,Z1820,Z1820⟩,⟨Z2649,Z6408,Z2649,Z2649⟩,⟨Z3517,Z7433,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3610,Z7483,(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R Z5029 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1865 u104 104),(R (R (R Z5686 u63 63) u109 109) u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2672,Z6488,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z340 7),Z3821,(R Z7737 u28 28),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),(R Z5766 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2849 u63 63),(R Z6839 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u76 Z584 76),Z4386,(R (R Z7844 u40 40) u104 104),(R u76 Z584 76)⟩,⟨(R Z1498 u94 94),(R Z5483 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u76 Z2277 76),(R (R Z5852 u63 63) u127 127),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u121 Z3048 121),(R (R Z7027 u40 40) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4909 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,Z5596,Z1706,Z1706⟩,⟨Z2486,Z6144,Z2486,Z2486⟩,⟨Z3357,Z7258,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3649,(R (R Z7613 u40 40) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u86 Z1058 86),(R (R Z5055 u63 63) u127 127),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1900,(R (R Z5706 u63 63) u127 127),Z1900,Z1900⟩,⟨Z2698,(R (R (R Z6552 u28 28) u40 40) u104 104),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z421 65),Z3863,(R Z7756 u28 28),(R u65 Z421 65)⟩,⟨Z1359,(R Z5423 u109 109),Z1359,Z1359⟩,⟨(R Z2186 u122 122),Z5784,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2885,(R (R Z6874 u40 40) u104 104),Z2885,Z2885⟩⟩,⟨⟨Z605,Z4542,Z605,Z605⟩,⟨Z1585,Z5503,Z1585,Z1585⟩,⟨Z2316,Z5869,Z2316,Z2316⟩,⟨(R Z3120 u122 122),Z7107,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z748 71),Z4963,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z5616 u63 63) u127 127),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u121 Z2547 121),Z6224,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3417,Z7300,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3729,(R (R Z7668 u40 40) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5124 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1959,(R Z5725 u109 109),Z1959,Z1959⟩,⟨Z2735,Z6616,Z2735,Z2735⟩⟩,⟨⟨Z473,Z4066,Z7779,Z473⟩,⟨Z1386,Z5444,Z1386,Z1386⟩,⟨Z2223,(R Z5803 u114 114),Z2223,Z2223⟩,⟨(R u57 Z2936 57),Z6924,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z4598 u114 114),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R Z1630 u64 64),Z5532,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u126 Z2386 126),Z5988,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3195 126),Z7173,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z794,Z4987,Z794,Z794⟩,⟨Z1796,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1796,Z1796⟩,⟨Z2632,Z6304,Z2632,Z2632⟩,⟨Z3469,Z7368,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3775,Z7702,(R u71 Z319 71)⟩,⟨Z1177,(R Z5145 u84 84),Z1177,Z1177⟩,⟨(R u71 Z2016 71),Z5745,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2777 62),Z6700,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4167 u84 84) u114 114),(R (R Z7808 u40 40) u104 104),(R u76 Z529 76)⟩,⟨(R u76 Z1439 76),Z5464,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2247,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2247,Z2247⟩,⟨(R u121 Z2960 121),Z6981,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z680,(R Z4674 u114 114),Z680,Z680⟩,⟨(R Z1658 u94 94),(R Z5566 u114 114),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2432,Z6060,Z2432,Z2432⟩,⟨Z3319,Z7236,Z3319,Z3319⟩⟩,⟨⟨Z919,Z5008,Z919,Z919⟩,⟨Z1827,(R Z5664 u109 109),Z1827,Z1827⟩,⟨Z2656,Z6424,Z2656,Z2656⟩,⟨Z3524,(R Z7446 u28 28),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3615,(R Z7590 u28 28),(R u65 Z32 65)⟩,⟨Z980,(R (R (R Z5035 u63 63) u109 109) u127 127),Z980,Z980⟩,⟨(R Z1869 u104 104),(R (R Z5692 u63 63) u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2676,Z6508,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z363 71),Z3828,(R Z7741 u28 28),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,Z5771,Z2151,Z2151⟩,⟨Z2855,(R (R (R Z6843 u28 28) u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z588 76),Z4434,(R (R Z7848 u40 40) u104 104),(R u76 Z588 76)⟩,⟨Z1553,(R Z5488 u114 114),Z1553,Z1553⟩,⟨(R u76 Z2283 76),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R Z3069 u127 127),Z7035,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4919 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,Z5601,Z1724,Z1724⟩,⟨Z2499,Z6172,Z2499,Z2499⟩,⟨Z3376,Z7263,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3665,(R (R Z7625 u40 40) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u86 Z1105 86),(R Z5097 u84 84),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R (R Z1922 u69 69) u109 109),Z5710,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R (R Z2714 u84 84) u114 114),Z6572,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z430 65),Z3873,(R (R (R Z7761 u28 28) u40 40) u104 104),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),Z5427,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2194,(R (R Z5788 u63 63) u127 127),Z2194,Z2194⟩,⟨Z2905,Z6878,Z2905,Z2905⟩⟩,⟨⟨Z618,Z4554,Z618,Z618⟩,⟨(R Z1601 u127 127),Z5509,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2321,Z5886,Z2321,Z2321⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7127,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z758,Z4969,Z758,Z758⟩,⟨Z1767,Z5622,Z1767,Z1767⟩,⟨Z2563,Z6248,Z2563,Z2563⟩,⟨Z3425,(R (R Z7338 u40 40) u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z269,Z3738,(R (R Z7680 u40 40) u104 104),Z269⟩,⟨(R u7 Z1148 7),(R Z5128 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1972 u104 104),(R Z5732 u114 114),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2743,(R (R Z6636 u40 40) u104 104),Z2743,Z2743⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4086,Z7783,(R u90 (R u76 Z482 76) 90)⟩,⟨Z1391,(R Z5448 u114 114),Z1391,Z1391⟩,⟨Z2234,(R (R Z5810 u63 63) u127 127),Z2234,Z2234⟩,⟨(R u57 Z2942 57),Z6929,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z654,Z4614,Z654,Z654⟩,⟨Z1639,Z5538,Z1639,Z1639⟩,⟨(R u126 Z2393 126),Z6008,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3202 126),Z7186,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z798,Z4992,Z798,Z798⟩,⟨Z1805,Z5650,Z1805,Z1805⟩,⟨Z2640,Z6324,Z2640,Z2640⟩,⟨Z3498,(R (R Z7388 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3782,Z7717,(R u71 Z327 71)⟩,⟨(R Z1203 u22 22),(R Z5150 u84 84),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u71 Z2022 71),(R (R Z5749 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2789 62),(R (R Z6726 u40 40) u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z545,(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7818 u40 40) u104 104),Z545⟩,⟨Z1461,Z5468,Z1461,Z1461⟩,⟨Z2254,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2254,Z2254⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6995 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z687,Z4694,Z687,Z687⟩,⟨(R u1 Z1672 1),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6080,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3323,(R (R Z7243 u40 40) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z930,(R Z5013 u109 109),Z930,Z930⟩,⟨Z1834,Z5668,Z1834,Z1834⟩,⟨Z2660,Z6440,Z2660,Z2660⟩,⟨Z3550,(R Z7451 u28 28),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,(R (R Z7469 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z941,Z5019,Z941,Z941⟩,⟨Z1852,(R Z5674 u114 114),Z1852,Z1852⟩,⟨Z2665,Z6460,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z332 71),Z3792,(R (R Z7726 u40 40) u104 104),(R u71 Z332 71)⟩,⟨(R u86 Z1212 86),(R Z5158 u84 84),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u57 Z2089 57),(R Z5755 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u86 Z2813 86) 126),(R Z6783 u28 28),(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4330,Z7830,(R u76 Z577 76)⟩,⟨Z1473,Z5474,Z1473,Z1473⟩,⟨Z2270,(R (R (R Z5842 u63 63) u114 114) u127 127),Z2270,Z2270⟩,⟨(R u57 Z3020 57),Z7007,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4719 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1694 65),(R (R Z5586 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,Z6108,Z2461,Z2461⟩,⟨Z3335,(R Z7250 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R Z7595 u28 28),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5041 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1885,Z5699,Z1885,Z1885⟩,⟨Z2681,Z6528,Z2681,Z2681⟩⟩,⟨⟨Z387,Z3840,(R Z7746 u28 28),Z387⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5190 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2164,(R Z5776 u114 114),Z2164,Z2164⟩,⟨(R Z2872 u127 127),Z6849,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4471,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1577 u63 63),(R Z5494 u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u76 Z2288 76),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7063 u40 40) u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4955,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1735,Z5608,Z1735,Z1735⟩,⟨(R Z2505 u104 104),(R Z6196 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3385,(R (R Z7283 u40 40) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3677,Z7636,(R Z163 u12 12)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5106 u84 84),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1943,Z5715,Z1943,Z1943⟩,⟨Z2719,Z6592,Z2719,Z2719⟩⟩,⟨⟨(R Z462 u12 12),Z3878,(R Z7766 u28 28),(R Z462 u12 12)⟩,⟨Z1373,Z5433,Z1373,Z1373⟩,⟨Z2208,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2208,Z2208⟩,⟨(R Z2925 u104 104),Z6901,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨Z626,Z4574,Z626,Z626⟩,⟨Z1606,(R Z5515 u114 114),Z1606,Z1606⟩,⟨(R u62 Z2358 62),Z5950,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 Z3181 62),(R (R Z7147 u40 40) u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z782,(R (R Z4978 u63 63) u127 127),Z782,Z782⟩,⟨Z1788,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1788,Z1788⟩,⟨(R Z2584 u18 18),Z6268,(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3443,(R Z7356 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3756,(R Z7693 u28 28),(R (R Z295 u66 66) u69 69)⟩,⟨(R u71 Z1165 71),(R Z5136 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,(R Z5738 u114 114),Z1977,Z1977⟩,⟨Z2766,Z6664,Z2766,Z2766⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4118 u63 63) u127 127),(R (R Z7790 u40 40) u104 104),(R Z517 u12 12)⟩,⟨(R u90 Z1424 90),Z5455,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2239,(R (R Z5817 u109 109) u114 114),Z2239,Z2239⟩,⟨(R u57 Z2948 57),Z6965,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z659,(R Z4642 u109 109),Z659,Z659⟩,⟨Z1650,Z5548,Z1650,Z1650⟩,⟨Z2403,Z6032,Z2403,Z2403⟩,⟨(R u126 Z3303 126),Z7199,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z803 76),Z5000,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1816,Z5656,Z1816,Z1816⟩,⟨Z2646,Z6344,Z2646,Z2646⟩,⟨Z3509,(R (R Z7418 u40 40) u104 104),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3595,(R (R Z7480 u40 40) u104 104),(R u1 Z14 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z5025,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1859,(R (R Z5681 u109 109) u114 114),Z1859,Z1859⟩,⟨Z2669,(R (R Z6476 u40 40) u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z336 7),Z3806,(R Z7734 u28 28),(R u7 Z336 7)⟩,⟨(R u86 Z1224 86),(R (R Z5172 u84 84) u114 114),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u121 Z2117 121),(R (R Z5760 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2828,(R (R Z6824 u40 40) u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4366 u63 63) u127 127),(R (R Z7834 u40 40) u104 104),(R u76 Z581 76)⟩,⟨(R Z1495 u94 94),(R (R Z5480 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2274,(R (R Z5849 u63 63) u127 127),Z2274,Z2274⟩,⟨(R u57 Z3034 57),Z7019,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4730 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1701 65),(R Z5592 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6128,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3352,(R Z7254 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3644,Z7604,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R (R Z5050 u63 63) u127 127),Z1049,Z1049⟩,⟨Z1895,Z5703,Z1895,Z1895⟩,⟨Z2685,(R Z6548 u28 28),Z2685,Z2685⟩⟩,⟨⟨(R u1 Z402 1),Z3860,(R Z7752 u28 28),(R u1 Z402 1)⟩,⟨Z1353,Z5419,Z1353,Z1353⟩,⟨Z2180,Z5781,Z2180,Z2180⟩,⟨(R Z2877 u127 127),(R (R Z6864 u40 40) u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4523 u109 109),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1581,Z5499,Z1581,Z1581⟩,⟨Z2308,Z5866,Z2308,Z2308⟩,⟨Z3117,(R (R Z7077 u40 40) u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z742 71),Z4959,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1749,Z5613,Z1749,Z1749⟩,⟨(R u57 Z2512 57),Z6212,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3412,Z7288,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3712,(R Z7649 u28 28),(R (R Z190 u66 66) u84 84)⟩,⟨(R u7 Z1135 7),(R Z5115 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1950 u40 40),(R Z5719 u114 114),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2729,(R (R Z6609 u40 40) u104 104),Z2729,Z2729⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z3923,Z7774,(R u90 (R u76 Z469 76) 90)⟩,⟨Z1379,Z5438,Z1379,Z1379⟩,⟨Z2217,Z5799,Z2217,Z2217⟩,⟨(R Z2929 u104 104),Z6920,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R Z646 u69 69),(R Z4590 u109 109),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1620,Z5527,Z1620,Z1620⟩,⟨(R u62 Z2365 62),Z5972,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u62 Z3192 62),(R (R Z7165 u40 40) u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z788,(R Z4983 u109 109),Z788,Z788⟩,⟨Z1792,(R (R Z5637 u63 63) u127 127),Z1792,Z1792⟩,⟨Z2619,Z6288,Z2619,Z2619⟩,⟨Z3454,(R Z7360 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3762,Z7698,(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R Z5141 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2771,(R (R Z6680 u40 40) u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u76 Z523 76),(R Z4154 u84 84),Z7796,(R u76 Z523 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5459,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2243,(R (R Z5824 u109 109) u114 114),Z2243,Z2243⟩,⟨(R u121 Z2957 121),(R Z6972 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z676,Z4666,Z676,Z676⟩,⟨(R Z1654 u94 94),(R (R Z5558 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2425 u63 63),Z6052,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨(R Z3315 u127 127),Z7225,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u1 Z825 1),(R Z5004 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1821,Z5661,Z1821,Z1821⟩,⟨Z2651,(R Z6412 u28 28),Z2651,Z2651⟩,⟨Z3519,(R (R Z7439 u40 40) u104 104),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3611,(R Z7578 u28 28),(R u1 Z18 1)⟩,⟨(R Z969 u81 81),(R (R Z5030 u109 109) u114 114),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z1866 u104 104),Z5688,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2673,Z6492,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z342 7),Z3823,(R Z7738 u28 28),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5178 u84 84) u114 114),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2131 u109 109),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z2850 u63 63),(R Z6840 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z585 76),Z4406,(R (R Z7845 u40 40) u104 104),(R u76 Z585 76)⟩,⟨(R u62 Z1504 62),(R Z5484 u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u76 Z2278 76),(R Z5853 u114 114),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z3058 121),(R (R Z7028 u40 40) u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4910 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,(R (R Z5597 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2487,Z6148,Z2487,Z2487⟩,⟨Z3372,(R (R Z7260 u40 40) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3651,Z7615,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1064,(R (R Z5056 u63 63) u127 127),Z1064,Z1064⟩,⟨Z1903,(R (R Z5707 u63 63) u127 127),Z1903,Z1903⟩,⟨Z2700,(R Z6560 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z422 65),Z3864,(R Z7757 u28 28),(R u65 Z422 65)⟩,⟨Z1360,Z5424,Z1360,Z1360⟩,⟨(R Z2187 u122 122),(R (R Z5785 u63 63) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z2899 u40 40) u64 64),(R (R Z6875 u40 40) u104 104),(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨Z606,Z4546,Z606,Z606⟩,⟨Z1590,(R (R Z5505 u63 63) u127 127),Z1590,Z1590⟩,⟨Z2318,(R (R Z5870 u63 63) u127 127),Z2318,Z2318⟩,⟨(R Z3121 u122 122),(R (R Z7113 u40 40) u104 104),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4965 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5618,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u121 Z2550 121),Z6232,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3420,(R (R Z7302 u40 40) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3733,Z7672,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5125 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1968,(R (R Z5726 u109 109) u114 114),Z1968,Z1968⟩,⟨Z2738,Z6620,Z2738,Z2738⟩⟩,⟨⟨(R u90 Z476 90),Z4069,Z7780,(R u90 Z476 90)⟩,⟨Z1388,Z5445,Z1388,Z1388⟩,⟨Z2224,(R Z5804 u114 114),Z2224,Z2224⟩,⟨(R u57 Z2938 57),Z6925,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z4602,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5533,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2388 126),(R Z5992 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3197 126),(R Z7178 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z795 76),Z4989,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1797,Z5644,Z1797,Z1797⟩,⟨Z2634,Z6308,Z2634,Z2634⟩,⟨Z3470,(R (R Z7372 u40 40) u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3776,(R (R Z7707 u40 40) u104 104),(R u71 Z320 71)⟩,⟨Z1182,(R Z5146 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2018 71),(R (R Z5746 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2780 62),Z6704,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z532,(R Z4170 u84 84),(R (R Z7809 u40 40) u104 104),Z532⟩,⟨Z1447,(R Z5465 u109 109),Z1447,Z1447⟩,⟨Z2248,(R Z5832 u109 109),Z2248,Z2248⟩,⟨(R u121 Z2961 121),(R (R Z6987 u40 40) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z682,(R Z4682 u114 114),Z682,Z682⟩,⟨Z1659,Z5568,Z1659,Z1659⟩,⟨Z2434,(R Z6064 u28 28),Z2434,Z2434⟩,⟨Z3320,Z7237,Z3320,Z3320⟩⟩,⟨⟨Z922,Z5010,Z922,Z922⟩,⟨Z1828,Z5665,Z1828,Z1828⟩,⟨Z2657,Z6428,Z2657,Z2657⟩,⟨Z3545,(R (R (R Z7448 u28 28) u40 40) u104 104),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3616,(R Z7591 u28 28),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z989,(R Z5036 u114 114),Z989,Z989⟩,⟨(R Z1870 u104 104),(R Z5694 u114 114),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2677,Z6512,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z365 71),Z3829,(R Z7742 u28 28),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),(R Z5184 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2157,Z5772,Z2157,Z2157⟩,⟨Z2857,(R Z6844 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u76 Z589 76),Z4453,Z7852,(R u76 Z589 76)⟩,⟨Z1554,Z5489,Z1554,Z1554⟩,⟨(R u76 Z2284 76),(R Z5857 u114 114),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3071,(R (R Z7048 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,(R Z5602 u114 114),Z1726,Z1726⟩,⟨(R Z2501 u104 104),Z6176,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3378,(R (R Z7267 u40 40) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3666,Z7627,Z141⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5098 u84 84),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R Z1923 u69 69) u109 109),(R Z5711 u114 114),(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨(R (R Z2715 u84 84) u114 114),Z6576,(R (R Z2715 u84 84) u114 114),(R (R Z2715 u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z431 65),Z3874,(R (R (R Z7762 u28 28) u40 40) u104 104),(R u65 Z431 65)⟩,⟨Z1367,Z5428,Z1367,Z1367⟩,⟨Z2196,(R Z5789 u109 109),Z2196,Z2196⟩,⟨Z2909,(R Z6891 u28 28),Z2909,Z2909⟩⟩,⟨⟨Z620,Z4562,Z620,Z620⟩,⟨(R Z1602 u127 127),Z5511,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2348,Z5890,Z2348,Z2348⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7128 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z774,Z4970,Z774,Z774⟩,⟨Z1770,Z5623,Z1770,Z1770⟩,⟨Z2566,Z6252,Z2566,Z2566⟩,⟨Z3427,Z7344,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),Z3739,(R (R Z7681 u40 40) u104 104),(R Z270 u22 22)⟩,⟨(R u7 Z1149 7),(R (R Z5130 u84 84) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1973 u104 104),Z5733,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2744,Z6644,Z2744,Z2744⟩⟩,⟨⟨(R u90 Z485 90),Z4094,Z7784,(R u90 Z485 90)⟩,⟨Z1392,Z5451,Z1392,Z1392⟩,⟨Z2235,(R (R Z5813 u63 63) u127 127),Z2235,Z2235⟩,⟨(R u57 Z2943 57),(R Z6936 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z655,(R (R Z4618 u63 63) u127 127),Z655,Z655⟩,⟨Z1640,(R (R Z5541 u63 63) u127 127),Z1640,Z1640⟩,⟨(R u126 Z2394 126),(R (R Z6012 u40 40) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3207 126),Z7189,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z799,(R Z4994 u109 109),Z799,Z799⟩,⟨Z1808,(R (R Z5651 u63 63) u127 127),Z1808,Z1808⟩,⟨Z2642,Z6328,Z2642,Z2642⟩,⟨Z3500,(R (R Z7389 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3783,(R (R Z7718 u40 40) u104 104),(R u71 Z328 71)⟩,⟨(R Z1205 u22 22),(R (R Z5151 u84 84) u114 114),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u71 Z2023 71),Z5750,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2800 126),(R (R Z6743 u40 40) u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R Z7823 u40 40) u104 104),(R u76 Z573 76)⟩,⟨Z1469,Z5469,Z1469,Z1469⟩,⟨Z2256,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2256,Z2256⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z689,Z4702,Z689,Z689⟩,⟨(R u1 Z1674 1),Z5577,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z6084 u40 40) u104 104),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3324,Z7244,Z3324,Z3324⟩⟩,⟨⟨Z932,Z5014,Z932,Z932⟩,⟨Z1838,Z5669,Z1838,Z1838⟩,⟨Z2661,Z6444,Z2661,Z2661⟩,⟨Z3551,(R Z7452 u28 28),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,Z7472,(R u1 Z7 1)⟩,⟨Z942,(R (R Z5020 u63 63) u127 127),Z942,Z942⟩,⟨Z1853,Z5676,Z1853,Z1853⟩,⟨Z2666,Z6464,Z2666,Z2666⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3801,Z7727,(R u71 (R Z333 u69 69) 71)⟩,⟨Z1217,(R Z5162 u84 84),Z1217,Z1217⟩,⟨(R u57 Z2093 57),Z5757,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u86 Z2818 86) 126),(R (R Z6788 u40 40) u104 104),(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩⟩,⟨⟨(R u76 Z578 76),Z4334,Z7831,(R u76 Z578 76)⟩,⟨Z1484,(R Z5475 u114 114),Z1484,Z1484⟩,⟨Z2271,Z5843,Z2271,Z2271⟩,⟨(R u57 Z3021 57),(R (R Z7011 u40 40) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4726 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1695 65),Z5588,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6112,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3337,(R Z7251 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R Z7596 u28 28),(R u1 Z42 1)⟩,⟨(R Z1044 u22 22),(R Z5043 u114 114),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1888,Z5700,Z1888,Z1888⟩,⟨Z2682,Z6532,Z2682,Z2682⟩⟩,⟨⟨(R u1 Z389 1),Z3854,(R (R (R Z7749 u28 28) u40 40) u104 104),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5191 u63 63) u84 84) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2171,(R Z5777 u114 114),Z2171,Z2171⟩,⟨(R Z2873 u127 127),(R (R Z6851 u40 40) u104 104),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4510 u63 63) u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1578 u63 63),(R Z5495 u114 114),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2289,(R (R (R Z5862 u63 63) u114 114) u127 127),Z2289,Z2289⟩,⟨Z3102,(R Z7072 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z736 71),Z4956,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1739,Z5610,Z1739,Z1739⟩,⟨(R Z2506 u104 104),Z6200,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3386,(R (R Z7284 u40 40) u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z164,Z3707,Z7639,Z164⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R Z5109 u84 84) u114 114),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R Z1945 u40 40),(R (R Z5716 u63 63) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2722,Z6596,Z2722,Z2722⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z3879,(R Z7767 u28 28),(R (R Z464 u12 12) u26 26)⟩,⟨Z1374,Z5434,Z1374,Z1374⟩,⟨Z2212,(R Z5796 u114 114),Z2212,Z2212⟩,⟨Z2926,(R (R Z6912 u40 40) u104 104),Z2926,Z2926⟩⟩,⟨⟨Z628,Z4582,Z628,Z628⟩,⟨Z1608,Z5517,Z1608,Z1608⟩,⟨(R u62 Z2360 62),Z5960,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 Z3182 62),(R (R Z7153 u40 40) u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z783 u12 12),Z4980,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1789,(R Z5632 u114 114),Z1789,Z1789⟩,⟨(R Z2585 u18 18),Z6272,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3445,(R (R (R Z7357 u28 28) u40 40) u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3758,(R Z7694 u28 28),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),(R Z5739 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2767,Z6668,Z2767,Z2767⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4119 u63 63) u127 127),Z7791,(R Z518 u12 12)⟩,⟨(R u76 Z1426 76),(R Z5456 u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2240,(R Z5819 u109 109),Z2240,Z2240⟩,⟨(R u121 Z2954 121),(R (R Z6966 u40 40) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z663,(R (R (R Z4646 u63 63) u109 109) u127 127),Z663,Z663⟩,⟨Z1651,(R (R Z5550 u63 63) u127 127),Z1651,Z1651⟩,⟨Z2405,Z6036,Z2405,Z2405⟩,⟨(R u126 Z3304 126),Z7200,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z804,(R (R Z5001 u63 63) u127 127),Z804,Z804⟩,⟨Z1817,(R Z5657 u114 114),Z1817,Z1817⟩,⟨Z2647,Z6348,Z2647,Z2647⟩,⟨Z3512,Z7420,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R (R Z7481 u40 40) u104 104),(R u1 Z15 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z5027,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1860,(R Z5683 u109 109),Z1860,Z1860⟩,⟨Z2670,Z6480,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z337 7),Z3808,(R Z7735 u28 28),(R u7 Z337 7)⟩,⟨Z1228,(R Z5173 u84 84),Z1228,Z1228⟩,⟨(R u121 Z2119 121),(R Z5761 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2831,(R Z6829 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4367 u63 63) u127 127),(R (R Z7836 u40 40) u104 104),(R u76 Z582 76)⟩,⟨(R Z1496 u94 94),(R Z5481 u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u76 Z2275 76),Z5850,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z3046 121),(R (R Z7022 u40 40) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z705,(R (R Z4731 u63 63) u127 127),Z705,Z705⟩,⟨(R u65 Z1703 65),Z5593,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2481,(R Z6132 u28 28),Z2481,Z2481⟩,⟨Z3353,(R Z7255 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3645,(R (R Z7607 u40 40) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u86 Z1051 86),Z5052,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1897,(R (R Z5704 u63 63) u127 127),Z1897,Z1897⟩,⟨Z2686,(R (R (R Z6549 u28 28) u40 40) u104 104),Z2686,Z2686⟩⟩,⟨⟨(R u65 Z415 65),Z3861,(R Z7753 u28 28),(R u65 Z415 65)⟩,⟨Z1355,Z5420,Z1355,Z1355⟩,⟨(R Z2183 u122 122),(R (R Z5782 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2878,Z6865,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z598 76),(R Z4530 u114 114),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1582,Z5500,Z1582,Z1582⟩,⟨Z2310,(R (R Z5867 u63 63) u127 127),Z2310,Z2310⟩,⟨(R Z3118 u122 122),(R Z7097 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4960 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1760 u66 66),Z5614,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u57 Z2518 57),(R (R Z6216 u40 40) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3413,(R Z7297 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3713,(R (R Z7655 u40 40) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5116 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1955,Z5723,Z1955,Z1955⟩,⟨Z2731,(R (R Z6611 u40 40) u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u76 Z470 76),Z3963,(R (R Z7777 u40 40) u104 104),(R u76 Z470 76)⟩,⟨Z1384,(R (R Z5442 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2220,Z5800,Z2220,Z2220⟩,⟨(R Z2930 u104 104),(R Z6922 u28 28),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z4594,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5530,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2367 62),Z5980,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u62 Z3193 62),(R (R Z7166 u40 40) u104 104),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z790 76),Z4984,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1793,(R Z5639 u114 114),Z1793,Z1793⟩,⟨Z2620,Z6292,Z2620,Z2620⟩,⟨Z3456,(R (R Z7365 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3763,Z7699,(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R (R Z5142 u84 84) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),Z5743,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2772,(R (R Z6684 u40 40) u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u76 Z525 76),(R Z4162 u84 84),(R (R Z7798 u40 40) u104 104),(R u76 Z525 76)⟩,⟨(R u90 Z1433 90),Z5461,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2244,(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),Z2244,Z2244⟩,⟨(R u121 Z2958 121),Z6976,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z677,(R (R Z4670 u63 63) u127 127),Z677,Z677⟩,⟨(R Z1655 u94 94),(R Z5562 u109 109),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2426 u63 63),Z6055,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3317,Z7227,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z827 1),Z5005,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1822,(R (R Z5662 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2652,Z6416,Z2652,Z2652⟩,⟨Z3521,Z7443,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R (R Z7583 u40 40) u104 104),(R u65 Z25 65)⟩,⟨Z976,(R Z5032 u109 109),Z976,Z976⟩,⟨(R Z1867 u104 104),Z5689,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2674,Z6500,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z361 71),Z3824,(R Z7739 u28 28),(R u71 Z361 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5180 u84 84) u114 114),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2136,(R Z5768 u114 114),Z2136,Z2136⟩,⟨Z2852,(R Z6841 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4418 u63 63) u127 127),(R (R Z7846 u40 40) u104 104),(R u76 Z586 76)⟩,⟨(R u62 Z1510 62),(R Z5485 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2279,(R Z5854 u114 114),Z2279,Z2279⟩,⟨(R u121 Z3059 121),(R (R Z7029 u40 40) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4914 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1720,Z5598,Z1720,Z1720⟩,⟨Z2490,(R (R Z6152 u40 40) u104 104),Z2490,Z2490⟩,⟨Z3373,Z7261,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3661,(R (R Z7623 u40 40) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z5093 u84 84),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R (R Z1919 u69 69) u109 109),Z5708,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2709,(R Z6564 u28 28),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z424 65),Z3866,(R (R (R Z7759 u28 28) u40 40) u104 104),(R u65 Z424 65)⟩,⟨Z1361,(R Z5425 u114 114),Z1361,Z1361⟩,⟨(R Z2188 u122 122),Z5786,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2900 u64 64),(R (R Z6876 u40 40) u104 104),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z609,(R (R Z4550 u63 63) u127 127),Z609,Z609⟩,⟨Z1591,(R (R Z5507 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2319,(R (R Z5871 u63 63) u127 127),Z2319,Z2319⟩,⟨(R Z3123 u122 122),Z7117,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z751 71),Z4966,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1764 u66 66) u114 114),(R Z5619 u114 114),(R (R Z1764 u66 66) u114 114),(R (R Z1764 u66 66) u114 114)⟩,⟨(R (R Z2556 u81 81) u114 114),Z6236,(R (R Z2556 u81 81) u114 114),(R (R Z2556 u81 81) u114 114)⟩,⟨Z3422,Z7304,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z247,Z3735,(R (R Z7673 u40 40) u104 104),Z247⟩,⟨(R u7 Z1145 7),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1969,(R Z5728 u109 109),Z1969,Z1969⟩,⟨Z2740,Z6628,Z2740,Z2740⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4078,Z7781,(R u90 (R u76 Z478 76) 90)⟩,⟨Z1389,(R Z5446 u109 109),Z1389,Z1389⟩,⟨Z2226,(R Z5805 u114 114),Z2226,Z2226⟩,⟨(R u57 Z2939 57),Z6926,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z652,Z4603,Z652,Z652⟩,⟨Z1637,(R Z5536 u114 114),Z1637,Z1637⟩,⟨(R u126 Z2390 126),Z5996,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3198 126),Z7179,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z4990 u63 63) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1799,(R (R Z5646 u63 63) u127 127),Z1799,Z1799⟩,⟨Z2635,(R Z6312 u28 28),Z2635,Z2635⟩,⟨Z3471,(R (R Z7378 u40 40) u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3778,Z7710,(R u71 Z321 71)⟩,⟨Z1199,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1199,Z1199⟩,⟨(R u71 Z2019 71),Z5747,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2783 62),Z6708,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z535,(R Z4178 u84 84),(R (R Z7810 u40 40) u104 104),Z535⟩,⟨Z1450,Z5466,Z1450,Z1450⟩,⟨Z2250,(R Z5833 u109 109),Z2250,Z2250⟩,⟨(R u121 Z2962 121),Z6991,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z683,(R (R (R Z4689 u63 63) u114 114) u127 127),Z683,Z683⟩,⟨(R u1 Z1663 1),(R (R Z5571 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6068,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3321,(R Z7238 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z926,(R (R Z5011 u63 63) u127 127),Z926,Z926⟩,⟨Z1832,(R Z5666 u114 114),Z1832,Z1832⟩,⟨Z2658,(R (R Z6432 u40 40) u104 104),Z2658,Z2658⟩,⟨Z3546,(R Z7449 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3617,(R (R (R Z7592 u28 28) u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R (R Z992 u18 18) u28 28),Z5037,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1871,(R Z5695 u114 114),Z1871,Z1871⟩,⟨Z2678,(R (R Z6516 u40 40) u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z366 71),Z3830,(R (R (R Z7743 u28 28) u40 40) u104 104),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R Z5185 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2159,(R (R Z5773 u63 63) u127 127),Z2159,Z2159⟩,⟨Z2858,(R Z6845 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u76 Z590 76),Z4462,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1555,Z5490,Z1555,Z1555⟩,⟨Z2285,(R Z5858 u114 114),Z2285,Z2285⟩,⟨(R Z3092 u64 64),(R Z7058 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4952,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,Z5604,Z1729,Z1729⟩,⟨(R Z2502 u104 104),Z6184,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3380,(R (R Z7273 u40 40) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z157,Z3670,Z7630,Z157⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1924,Z5712,Z1924,Z1924⟩,⟨(R (R Z2716 u84 84) u114 114),Z6580,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z436,Z3875,(R Z7763 u28 28),Z436⟩,⟨Z1368,(R (R Z5430 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2198,(R (R Z5790 u109 109) u114 114),Z2198,Z2198⟩,⟨Z2911,Z6892,Z2911,Z2911⟩⟩,⟨⟨Z621,(R Z4566 u114 114),Z621,Z621⟩,⟨(R Z1603 u127 127),Z5512,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u62 Z2351 62),Z5906,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R (R Z7132 u28 28) u40 40) u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z778,(R Z4973 u114 114),Z778,Z778⟩,⟨Z1773,(R (R Z5624 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2572,(R Z6256 u28 28),Z2572,Z2572⟩,⟨Z3428,(R (R Z7348 u40 40) u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u86 Z287 86),Z3741,Z7684,(R u86 Z287 86)⟩,⟨(R u71 Z1158 71),(R (R Z5132 u84 84) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1974 u104 104),Z5734,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2748,Z6652,Z2748,Z2748⟩⟩,⟨⟨Z493,(R Z4098 u114 114),(R (R Z7787 u40 40) u104 104),Z493⟩,⟨Z1393,Z5452,Z1393,Z1393⟩,⟨Z2236,Z5814,Z2236,Z2236⟩,⟨(R u57 Z2945 57),Z6937,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z656,(R (R Z4619 u63 63) u127 127),Z656,Z656⟩,⟨Z1641,(R Z5545 u114 114),Z1641,Z1641⟩,⟨(R Z2396 u109 109),Z6020,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7192 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z800,Z4995,Z800,Z800⟩,⟨Z1813,(R (R Z5652 u63 63) u127 127),Z1813,Z1813⟩,⟨Z2643,(R (R Z6332 u40 40) u104 104),Z2643,Z2643⟩,⟨Z3501,(R (R Z7391 u40 40) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 Z329 71),Z3784,(R (R Z7723 u40 40) u104 104),(R u71 Z329 71)⟩,⟨(R Z1206 u22 22),(R Z5152 u84 84),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R Z2024 u104 104),(R (R Z5751 u63 63) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z2806 126),(R (R Z6759 u40 40) u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4313,(R (R Z7824 u40 40) u104 104),(R u76 Z574 76)⟩,⟨Z1470,Z5471,Z1470,Z1470⟩,⟨Z2259,(R Z5838 u114 114),Z2259,Z2259⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6997 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z691,(R (R Z4706 u63 63) u127 127),Z691,Z691⟩,⟨(R u1 Z1675 1),(R (R Z5580 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2452 u127 127),Z6092,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3326,Z7246,Z3326,Z3326⟩⟩,⟨⟨Z935,(R Z5015 u114 114),Z935,Z935⟩,⟨Z1846,Z5670,Z1846,Z1846⟩,⟨Z2662,Z6448,Z2662,Z2662⟩,⟨Z3572,(R (R Z7456 u40 40) u104 104),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40991 ok40991)
