import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s38474 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 1044928581433901068) (lf 90117)) (node (lf 1008894837821505680) (lf 963864884028997656) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217785703672605851654) (lf 1080989262411497512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 9150639012831959007304) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 900799099506311300) (lf 94567060045864) (lf 693636810148102166) (lf 900799099506311300)) (node (lf 102815948431523) (lf 1117010363385823256) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301387) (lf 8634103141776224976940) (lf 121510062301387) (lf 121510062301387)) (node (lf 958563) (lf 9150621013826612281444) (lf 958563) (lf 958563))) (node (node (lf 14027071633) (lf 963872583899070522) (lf 765696603209416730) (lf 14027071633)) (node (lf 132504104607917) (lf 8412553052910864777244) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839052823) (lf 9150611981338590085174) (lf 5839052823) (lf 5839052823)) (node (lf 3195157) (lf 6493929528659879837704) (lf 3195157) (lf 3195157))) (node (node (lf 102815008792731) (lf 1035947770391609434) (lf 1044949473765752868) (lf 102815008792731)) (node (lf 4094124077) (lf 1035922479140667432) (lf 4094124077) (lf 4094124077)) (node (lf 15101206689) (lf 8412634137495366893632) (lf 15101206689) (lf 15101206689)) (node (lf 3162439) (lf 7674728314962298044424) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138823) (lf 94567328481304) (lf 6051207677487115059220) (lf 1138823)) (node (lf 12013887651) (lf 1035927976698888216) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 9150404810258172526636) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772246187) (lf 9150593979034708475980) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217674757) (lf 125353386082344) (lf 1044925283570057238) (lf 42334217674757)) (node (lf 59926403964941) (lf 1080990361923141656) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898083468) (lf 8633913996089433210934) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147495) (lf 909811794976522266) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 1008911878707740736) (lf 1044925284241145888) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 7896107269240841109532) (lf 12282388643) (lf 12282388643)) (node (lf 1549304248956272712) (lf 7527172404258653405242) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3522845) (lf 6125039683181291503624) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 1080989263955099748) (lf 7305793449980110340134) (lf 18143888187405)) (node (lf 1441187619047702560) (lf 963872580610506792) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15772442819) (lf 9150566950839874437184) (lf 15772442819) (lf 15772442819)) (node (lf 3391835) (lf 7305577262904345001996) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483134469) (lf 123154631229464) (lf 7305604288900155785236) (lf 2483134469)) (node (lf 1026915284114751620) (lf 918839882200645656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044949476249747652) (lf 8486367059599694495788) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726061) (lf 8412724221582542372950) (lf 15906726061) (lf 15906726061))) (node (node (lf 647199) (lf 963864887317676076) (lf 101165136592918) (lf 647199)) (node (lf 1062946280693907596) (lf 1080949679992406044) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178579089) (lf 8412616117599299239990) (lf 132505178579089) (lf 132505178579089)) (node (lf 1007725) (lf 114361558278224) (lf 1007725) (lf 1007725))) (node (node (lf 47830836387863) (lf 1026930675263766600) (lf 101165807681568) (lf 47830836387863)) (node (lf 65424633159703) (lf 8265105201110486532124) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321755) (lf 8265123232001670463546) (lf 6510321755) (lf 6510321755)) (node (lf 3162411) (lf 7453223270889304653832) (lf 3162411) (lf 3162411))) (node (node (lf 990879889489084556) (lf 819740897712504856) (lf 891813893100847152) (lf 990879889489084556)) (node (lf 14161584323) (lf 1116998268757737512) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 7896125307828606435400) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408231) (lf 6493947545257412608012) (lf 3408231) (lf 3408231)))) (node (node (node (lf 319495) (lf 864776899422322716) (lf 1044926382947483668) (lf 319495)) (node (lf 8486322024707295297670) (lf 1080973869248479256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981896882577490058) (lf 8633995055385167888428) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1974385) (lf 8855464095949909688410) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 963870384875814966) (lf 1044923084815204378) (lf 3288473613)) (node (lf 1450033) (lf 7084369465202851627036) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 8634040096878999814198) (lf 1728659) (lf 1728659)) (node (lf 3178761) (lf 5682263782215928414216) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 1080976070084001868) (lf 7674593222366639472676) (lf 13745439023113)) (node (lf 136902151184567) (lf 8855464061865049227292) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101288663) (lf 9150620990736868098106) (lf 15101288663) (lf 15101288663)) (node (lf 3473723) (lf 792708305369038856) (lf 3473723) (lf 3473723))) (node (node (lf 1318945) (lf 105557411561496) (lf 936857586492899398) (lf 1318945)) (node (lf 125907840311491) (lf 981902372551442472) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257831) (lf 8486484168583169130568) (lf 15638257831) (lf 15638257831)) (node (lf 3506545) (lf 7674566187574735667212) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 155659) (lf 3506557) (lf 882806691430170636) (lf 155659)) (node (lf 1008911880453062800) (lf 1035922479140667416) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 127008023060679) (lf 1117019159478976552) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664621465800) (lf 8486466156383682871372) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1138699) (lf 100064886702120) (lf 6051252714582900473878) (lf 1138699)) (node (lf 6862972516324592599178) (lf 1053962166686400536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301381) (lf 9150620983040286703660) (lf 121510062301381) (lf 121510062301381)) (node (lf 974931) (lf 9150639029324633423974) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 1026922978950807610) (lf 828759098794573850) (lf 1543675923)) (node (lf 1080969475564880044) (lf 9150422815860589019164) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430036119) (lf 9150639002936354357302) (lf 14430036119) (lf 14430036119)) (node (lf 3227927) (lf 7305586267904576503816) (lf 3227927) (lf 3227927))) (node (node (lf 120409073868947) (lf 1117012563684425818) (lf 7453250308979743342630) (lf 120409073868947)) (node (lf 4094009373) (lf 900819985864507432) (lf 4094009373) (lf 4094009373)) (node (lf 6913040483) (lf 9150503900445091135552) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 1044943974328483848) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204363) (lf 102263909990424) (lf 828744804740546580) (lf 1204363)) (node (lf 55528088969251) (lf 864793387331960856) (lf 55528088969251) (lf 55528088969251)) (node (lf 4899512329) (lf 8043618180232095678508) (lf 4899512329) (lf 4899512329)) (node (lf 7315742821) (lf 9150611993433217990732) (lf 7315742821) (lf 7315742821))) (node (node (lf 81000834017446539126980612) (lf 128652189450280) (lf 7453232285785140805654) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 1117024657037197336) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712209) (lf 7527136373262611120182) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 936836691275677728) (lf 7986798647) (lf 7986798647))) (node (node (lf 1243006692703223812) (lf 1053947875249963072) (lf 7305658338692754096160) (lf 1243006692703223812)) (node (lf 12416606373) (lf 8486403079600620503068) (lf 12416606373) (lf 12416606373)) (node (lf 50033349713947) (lf 8412616119798322495546) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195173) (lf 720650711330979848) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663781805736280076) (lf 1080990363466727526) (lf 1044946175365038118) (lf 85837127663781805736280076)) (node (lf 106115288670369) (lf 1035930175722176552) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134604257418382426180) (lf 8855446067257749012544) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3318163) (lf 5682272791614206427148) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 126453166161944) (lf 6272613642368306118676) (lf 10000343173)) (node (lf 56628540153895) (lf 1026926274868150296) (lf 56628540153895) (lf 56628540153895)) (node (lf 1044949476249747592) (lf 7896107278036934131756) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906676941) (lf 9150593984532266614870) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187975) (lf 1008900883859898412) (lf 7674737329858134196246) (lf 1187975)) (node (lf 3288719403) (lf 7084324429206577840156) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353681) (lf 9150485880549023481910) (lf 132506252353681) (lf 132506252353681)) (node (lf 14020074998952721350716) (lf 5534653800828964536328) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 84023517546404981246148614) (lf 1053952273296474184) (lf 891800691847708704) (lf 84023517546404981246148614)) (node (lf 11437512780695877238806) (lf 8265123215508996046876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321693) (lf 8855419042361449857082) (lf 6510321693) (lf 6510321693)) (node (lf 3457325) (lf 6494001586253917896712) (lf 3457325) (lf 3457325))) (node (node (lf 2214846491) (lf 918820090991050776) (lf 7305793455477668479024) (lf 2214846491)) (node (lf 15235342531) (lf 1008916274136809512) (lf 15235342531) (lf 15235342531)) (node (lf 1044961022799544484) (lf 8633995070778330677320) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3359083) (lf 7305604284502109274124) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1368199) (lf 918820095219302428) (lf 7674638249566820237332) (lf 1368199)) (node (lf 26940786647049) (lf 1008918473160097816) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053962173196812426) (lf 8265105209906579554348) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 202317723467824) (lf 9150639022727563657306) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 5435957257) (lf 1008906381418037302) (lf 828752501724708890) (lf 5435957257)) (node (lf 62125695672361) (lf 8043600157037493141532) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569923) (lf 8412697182392592056374) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 6272559592575707807752) (lf 3293449) (lf 3293449))) (node (node (lf 1677910025) (lf 981902375839809622) (lf 7453250307880231714852) (lf 1677910025)) (node (lf 34638710399003) (lf 9150620974244193681436) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794263) (lf 7527172407557188288576) (lf 1794263) (lf 1794263)) (node (lf 3244351) (lf 7674638242969750470664) (lf 3244351) (lf 3244351))) (node (node (lf 53330676293657) (lf 119852807553048) (lf 891820483057057854) (lf 53330676293657)) (node (lf 15369576645) (lf 1080981565829988392) (lf 15369576645) (lf 15369576645)) (node (lf 127008828350631) (lf 8412724213885960978504) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424627) (lf 738667308863750156) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548883) (lf 9060024331) (lf 909804095509348364) (lf 548883)) (node (lf 2886000675) (lf 837769590141796376) (lf 2886000675) (lf 2886000675)) (node (lf 8486466154191170060422) (lf 6863008545114027376684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13355992207901063921706) (lf 8412697194487219961932) (lf 13355992207901063921706) (lf 13355992207901063921706))) (node (node (lf 614411) (lf 109960223064104) (lf 720658407912374294) (lf 614411)) (node (lf 8633913991695749628042) (lf 1035951066443415576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130306155323533) (lf 7084387493895012302902) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 666609718516678668) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 1116994971229945914) (lf 936833390257618970) (lf 10134659219)) (node (lf 1080969475564863632) (lf 8043645193033766928412) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6510272537) (lf 7896071256936496496698) (lf 6510272537) (lf 6510272537)) (node (lf 3408153) (lf 6051225685288554807304) (lf 3408153) (lf 3408153))) (node (node (lf 8043618171440365453450) (lf 1053965467167572064) (lf 7453277330577507614758) (lf 8043618171440365453450)) (node (lf 34638576148527) (lf 1026920777309929512) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913024067) (lf 8486466149786613104704) (lf 6913024067) (lf 6913024067)) (node (lf 3490125) (lf 5903624713299868942348) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 109960491499544) (lf 1044917586854330388) (lf 1597587)) (node (lf 10773348923200854310916) (lf 981886979388424216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 110514274869385) (lf 8633913990591875072044) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194637) (lf 8855491109851092566092) (lf 7584194637) (lf 7584194637))) (node (node (lf 112711552835717) (lf 136348770959400) (lf 828755799991205910) (lf 112711552835717)) (node (lf 130303739125925) (lf 864776894657396764) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192781) (lf 8486367065097252634678) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040040) (lf 792724802137096230) (lf 2040040) (lf 2040040))) (node (node (lf 1220755) (lf 918844280247222279) (lf 6494019613846566944800) (lf 1220755)) (node (lf 12349489316) (lf 7896125283639350624284) (lf 12349489316) (lf 12349489316)) (node (lf 104576584816600607743361050) (lf 8043699252721969889338) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227943) (lf 1044923083607244808) (lf 3227943) (lf 3227943))) (node (node (lf 88521223397517) (lf 1080992562489983082) (lf 7674638261661448142890) (lf 88521223397517)) (node (lf 12953452704) (lf 918839882200645672) (lf 12953452704) (lf 12953452704)) (node (lf 13134604257418382180388) (lf 8855464081656258527296) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3514795) (lf 6272568601973985820684) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 131950724382744) (lf 7231844334202947633172) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 1116998268757737496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829040083011) (lf 8486403088396713525292) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175161575) (lf 9150639020528540401750) (lf 16175161575) (lf 16175161575))) (node (node (lf 1433739) (lf 1080958477897957420) (lf 6272613645666841002010) (lf 1433739)) (node (lf 4228243499) (lf 8043555121041219354652) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898653840) (lf 8412634131997808754742) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3195139) (lf 6124949611188743929864) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145171) (lf 1117002668079775816) (lf 7674728328156437577760) (lf 118209782145171)) (node (lf 101717107859607) (lf 8855419025868775440412) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853197) (lf 8634085135074296856634) (lf 14832853197) (lf 14832853197)) (node (lf 3309873) (lf 7453232278088559411208) (lf 3309873) (lf 3309873))) (node (node (lf 4228112411) (lf 1026906483658555416) (lf 1044949474571059248) (lf 4228112411)) (node (lf 1613893) (lf 1117002666804314152) (lf 1613893) (lf 1613893)) (node (lf 1612353544697692230) (lf 8265105225299742343240) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3506539) (lf 6125039685380314759180) (lf 3506539) (lf 3506539)))) (node (node (node (lf 40133852209157) (lf 981870490002604060) (lf 1044943975133790228) (lf 40133852209157)) (node (lf 1333091880732491784) (lf 1080976068271767576) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 42336231399437) (lf 8265123224305089069100) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145169) (lf 8855464099248444571744) (lf 16175145169) (lf 16175145169))) (node (node (lf 9731940489) (lf 1080963975187660854) (lf 828753601236353050) (lf 9731940489)) (node (lf 62125695639569) (lf 8855256896282189807644) (lf 62125695639569) (lf 62125695639569)) (node (lf 14161584277) (lf 8412724203990356328502) (lf 14161584277) (lf 14161584277)) (node (lf 3293453) (lf 7305577260705321746440) (lf 3293453) (lf 3293453))) (node (node (lf 2214797321) (lf 1053959969609433174) (lf 7305703376888051138596) (lf 2214797321)) (node (lf 94905178115550791936065562) (lf 837764092583575592) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123159933796510) (lf 8412616123096857378880) (lf 123159933796510) (lf 123159933796510)) (node (lf 3375425) (lf 891813890416492552) (lf 3375425) (lf 3375425))) (node (node (lf 87046201075363972919787536) (lf 128649974317080) (lf 1044943978355015748) (lf 87046201075363972919787536)) (node (lf 13758931077) (lf 1053962166686400552) (lf 13758931077) (lf 13758931077)) (node (lf 136904835916005) (lf 9150593976835685220424) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408249) (lf 828753600296828940) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138821) (lf 85771235328024) (lf 1044943974596919308) (lf 1138821)) (node (lf 15235063971) (lf 963870381587218456) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 8264961094718503436332) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 8412724216084984234060) (lf 15906726059) (lf 15906726059))) (node (node (lf 1663115) (lf 117656804573224) (lf 6272631657866327261206) (lf 1663115)) (node (lf 26941055131661) (lf 1035953265466703896) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 8043618185729653817398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1728691) (lf 792716005641420822) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 918839886428602432) (lf 6125057710773940551712) (lf 12013723795)) (node (lf 1532083) (lf 8633941003393546321948) (lf 1532083) (lf 1532083)) (node (lf 8120967241) (lf 8486367067296275890234) (lf 8120967241) (lf 8120967241)) (node (lf 3293467) (lf 828747002958528520) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236557) (lf 1117015862219309152) (lf 891813892429758502) (lf 18143888236557)) (node (lf 11732412989545260630046) (lf 1116992771199516712) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789603) (lf 8265123235300205346880) (lf 15369789603) (lf 15369789603)) (node (lf 3342673) (lf 6493920523659648335884) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409359877) (lf 117657073008664) (lf 6272586620770541846548) (lf 1409359877)) (node (lf 11611185285) (lf 1053944574500093976) (lf 11611185285) (lf 11611185285)) (node (lf 128107132035269) (lf 7527136367765052981292) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315497005) (lf 8486484176279750525014) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046280383705464964) (lf 864785695783780396) (lf 7231916392896497319958) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 981870486713860124) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556937) (lf 7527172402059630149686) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712007864) (lf 96764875489328) (lf 16712007864) (lf 16712007864))) (node (node (lf 1220741) (lf 963880280748900424) (lf 7231916398394055458848) (lf 1220741)) (node (lf 1499191) (lf 8633995046589074866204) (lf 1499191) (lf 1499191)) (node (lf 14698504347) (lf 9150503897146556252218) (lf 14698504347) (lf 14698504347)) (node (lf 3408169) (lf 828752500516749320) (lf 3408169) (lf 3408169))) (node (node (lf 121506840682637) (lf 1117024658043895920) (lf 909820588183765034) (lf 121506840682637)) (node (lf 5570601027) (lf 1026926274868150312) (lf 5570601027) (lf 5570601027)) (node (lf 130307497681093) (lf 9150620994035402981440) (lf 130307497681093) (lf 130307497681093)) (node (lf 3457381) (lf 1044917586317459468) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221798021) (lf 85771235426332) (lf 1044923084412551188) (lf 13221798021)) (node (lf 819750800901554310) (lf 1008916274136809496) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221763) (lf 8043699245025388494892) (lf 120410282221763) (lf 120410282221763)) (node (lf 1925351) (lf 8634085152666482901082) (lf 1925351) (lf 1925351))) (node (node (lf 783713206245867654) (lf 864791193073483830) (lf 7231844337501482516506) (lf 783713206245867654)) (node (lf 1450159) (lf 8633850931400998748188) (lf 1450159) (lf 1450159)) (node (lf 5839151123) (lf 8043744286519220420662) (lf 5839151123) (lf 5839151123)) (node (lf 3449251) (lf 7305541231908302716936) (lf 3449251) (lf 3449251))) (node (node (lf 963870385950048390) (lf 1008918476045942860) (lf 828753601907441700) (lf 963870385950048390)) (node (lf 101167352037526) (lf 8634085118581622439964) (lf 101167352037526) (lf 101167352037526)) (node (lf 15101304989) (lf 8634103149472806371386) (lf 15101304989) (lf 15101304989)) (node (lf 3522871) (lf 765686707604766728) (lf 3522871) (lf 3522871))) (node (node (lf 1319071) (lf 1116978477548142616) (lf 891820490707484740) (lf 1319071)) (node (lf 97926681079912863791333380) (lf 1026932871938015272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257891) (lf 8855401035659521736776) (lf 15638257891) (lf 15638257891)) (node (lf 3408241) (lf 720652910354235404) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79791760533807327459983364) (lf 1053928084040663068) (lf 6125012669280108625942) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 1026938369496236056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947140) (lf 8634085127377715462188) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057856689) (lf 9150621011627589025888) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805715081) (lf 864793392096739386) (lf 7674593216869081333786) (lf 10805715081)) (node (lf 106114751783085) (lf 7527109337371195686940) (lf 106114751783085) (lf 106114751783085)) (node (lf 14094467220) (lf 9150593966940080570422) (lf 14094467220) (lf 14094467220)) (node (lf 3260687) (lf 5903633718300100444168) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 1117010364661170262) (lf 127555698196516) (lf 50031738724379)) (node (lf 12550750362) (lf 963864884028997672) (lf 12550750362) (lf 12550750362)) (node (lf 6510223393) (lf 9150485886046581620800) (lf 6510223393) (lf 6510223393)) (node (lf 3522881) (lf 882780298319216648) (lf 3522881) (lf 3522881))) (node (node (lf 123705863938193) (lf 837764092583575576) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630279) (lf 1035951066443415592) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 9150611991234194735176) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539321) (lf 6494019602851450667020) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 828759097855049740) (lf 155653)) (node (lf 1008911880453079196) (lf 981879282806915096) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 98531217821732469624815622) (lf 1117018059967332392) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664621465828) (lf 9150666034429723279432) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 900799099506311300) (lf 94567328481320) (lf 7305604289999667413014) (lf 900799099506311300)) (node (lf 129205167038635) (lf 1008926169741606936) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323595) (lf 8855464070661142249516) (lf 130306155323595) (lf 130306155323595)) (node (lf 958547) (lf 8855491123045232099428) (lf 958547) (lf 958547))) (node (node (lf 14027202705) (lf 981886982677020730) (lf 7453250302382673575962) (lf 14027202705)) (node (lf 132503030833297) (lf 8486340029205837201436) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134471) (lf 8855473083357955145782) (lf 14430134471) (lf 14430134471)) (node (lf 3227925) (lf 828744803935240200) (lf 3227925) (lf 3227925))) (node (node (lf 102814874558611) (lf 1053962168901124186) (lf 6494019617145101828134) (lf 102814874558611)) (node (lf 4094124061) (lf 1116987273641295912) (lf 4094124061) (lf 4094124061)) (node (lf 123709890896033) (lf 8486421113790339317824) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211591) (lf 1044942874816839688) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204359) (lf 100064618266648) (lf 6124994653782087483412) (lf 1204359)) (node (lf 15235113123) (lf 1053942375476805656) (lf 15235113123) (lf 15235113123)) (node (lf 4899528713) (lf 7084387488397454164012) (lf 4899528713) (lf 4899528713)) (node (lf 1062978719843958954) (lf 8486529206778466173004) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 42334217805837) (lf 125353654517800) (lf 6494001593950499291158) (lf 42334217805837)) (node (lf 33538393350181) (lf 1117019159478976536) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465227) (lf 8855274924974350483510) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 936833392740794394) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 1026926277217255488) (lf 6494001599448057430048) (lf 1220629)) (node (lf 12282388627) (lf 8043681221830785957916) (lf 12282388627) (lf 12282388627)) (node (lf 1549291054145536024) (lf 7896107285733515526202) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3178785) (lf 6272613635771236352008) (lf 3178785) (lf 3178785))) (node (node (lf 51129505521677) (lf 1080989264223535204) (lf 7674728331454972461094) (lf 51129505521677)) (node (lf 11806208975238779502624) (lf 981886979388424232) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15772442787) (lf 8412724209487914467392) (lf 15772442787) (lf 15772442787)) (node (lf 3440987) (lf 7453151215494289850380) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630618117) (lf 125353386082328) (lf 7674539170375017906196) (lf 4630618117)) (node (lf 1368103) (lf 963875879145439256) (lf 1368103) (lf 1368103)) (node (lf 936859236700815496) (lf 8855301941074556616748) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175177957) (lf 8486511197877514797142) (lf 16175177957) (lf 16175177957))) (node (node (lf 647215) (lf 963864887586111532) (lf 909828289865531414) (lf 647215)) (node (lf 1062944631225090188) (lf 1116978477548240924) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353737) (lf 8486403093894271664182) (lf 132506252353737) (lf 132506252353737)) (node (lf 958573) (lf 15570763893) (lf 958573) (lf 958573))) (node (node (lf 47832447000599) (lf 1026930675532202056) (lf 891813892027105312) (lf 47832447000599)) (node (lf 11437260579116744491030) (lf 8412679153700431380508) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6241869901) (lf 8412697184591615311930) (lf 6241869901) (lf 6241869901)) (node (lf 3195179) (lf 7674584199774221926408) (lf 3195179) (lf 3195179))) (node (node (lf 990878240020267148) (lf 837755296490422296) (lf 909828291610361904) (lf 990878240020267148)) (node (lf 15235326147) (lf 918844280247222312) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 8043699260418551283784) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424615) (lf 828747003226963980) (lf 3424615) (lf 3424615)))) (node (node (node (lf 581639) (lf 864776899690758172) (lf 6494019607249497178132) (lf 581639)) (node (lf 26940786663461) (lf 1117002666804314136) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053954476615417994) (lf 8855355984270085161004) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 202317723697232) (lf 9150612001129799385178) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 5435957261) (lf 963870385144250422) (lf 6125057707475405668378) (lf 5435957261)) (node (lf 35737416622121) (lf 7379517370382741323804) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698602707) (lf 8855401025763917086774) (lf 14698602707) (lf 14698602707)) (node (lf 3211529) (lf 5903624711100845686792) (lf 3211529) (lf 3211529))) (node (node (lf 1677910037) (lf 1117004866834595916) (lf 1044926384021225508) (lf 1677910037)) (node (lf 16711688377) (lf 9150611967044938924060) (lf 16711688377) (lf 16711688377)) (node (lf 1843419) (lf 8855491099955487916090) (lf 1843419) (lf 1843419)) (node (lf 3506491) (lf 7231916385199915925512) (lf 3506491) (lf 3506491))) (node (node (lf 35736342732825) (lf 109955994943512) (lf 127556637884486) (lf 35736342732825)) (node (lf 15369543875) (lf 1008923970718318632) (lf 15369543875) (lf 15369543875)) (node (lf 128108608413863) (lf 8634058121173113978952) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539313) (lf 6272631652368769122316) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 286731) (lf 3539325) (lf 909828289194442764) (lf 286731)) (node (lf 1335331) (lf 1053936877918584856) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 1080992560946429992) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117024664621449416) (lf 8855401037858544992332) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 106507) (lf 102263641554984) (lf 6125039690877872898070) (lf 106507)) (node (lf 8633859947400709554314) (lf 1080983764853276696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323589) (lf 8855491092258906521644) (lf 130306155323589) (lf 130306155323589)) (node (lf 974899) (lf 9150666050922397696102) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 1035930178205564986) (lf 1044931880908357658) (lf 1812111379)) (node (lf 1080961229026328720) (lf 7379562406379015110684) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118211594469526) (lf 9150666024534118629430) (lf 118211594469526) (lf 118211594469526)) (node (lf 3277079) (lf 7674521149379438624776) (lf 3277079) (lf 3277079))) (node (node (lf 6862900449933387776138) (lf 1026943869403299936) (lf 1044928583178731558) (lf 6862900449933387776138)) (node (lf 35738356244535) (lf 918834384642424872) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 8043744292016778559552) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 1044949471886704648) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335435) (lf 105562176487448) (lf 675621312126959636) (lf 1335435)) (node (lf 55528357437477) (lf 900822184887795736) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436416009) (lf 8264979109117012951084) (lf 5436416009) (lf 5436416009)) (node (lf 7315742797) (lf 8634112166567665778764) (lf 7315742797) (lf 7315742797))) (node (node (lf 95118293082253) (lf 131950455947304) (lf 7674593214670058078230) (lf 95118293082253)) (node (lf 97318390292645) (lf 774704900767809564) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 7896071254737473241142) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 127554087198752) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243008891726479364) (lf 1080969472745799744) (lf 7453232291282698944544) (lf 1243008891726479364)) (node (lf 12416606357) (lf 8633977032190565351452) (lf 12416606357) (lf 12416606357)) (node (lf 12765696388745191374922) (lf 8486403096093294919738) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3309861) (lf 7231844327605877866504) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663780156267462668) (lf 1080990363735162982) (lf 1044949473899970598) (lf 85837127663780156267462668)) (node (lf 106115221553312) (lf 1080966172666970152) (lf 106115221553312) (lf 106115221553312)) (node (lf 13134604257418382426148) (lf 9150593972437638709312) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408225) (lf 5903633720499123699724) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074084997) (lf 128651921014808) (lf 6493974571253223391252) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 1035933474257109016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1044949476249731208) (lf 8043681230626878980140) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906676909) (lf 8855464093750886432854) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 1026915282369413164) (lf 1044943975268007958) (lf 1302673)) (node (lf 3288719399) (lf 7379472334386467536924) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898653896) (lf 7896125297933001785398) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1941725) (lf 5682227753418909384712) (lf 1941725) (lf 1941725))) (node (node (lf 84023517546408279848181766) (lf 1080973870792310856) (lf 127554086748192) (lf 84023517546408279848181766)) (node (lf 11437512784544503480342) (lf 8412697168098940895260) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241755165) (lf 9150566947541339553850) (lf 6241755165) (lf 6241755165)) (node (lf 3522861) (lf 828753600028393480) (lf 3522861) (lf 3522861))) (node (node (lf 2214846487) (lf 963856087935844376) (lf 7674737344151785357360) (lf 2214846487)) (node (lf 14161633475) (lf 1026930672914726952) (lf 14161633475) (lf 14161633475)) (node (lf 1062975421309026468) (lf 8855355999663247949896) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3391851) (lf 7453178237092054122508) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1630343) (lf 963856091224653852) (lf 1044931880505704468) (lf 1630343)) (node (lf 1333091880732508196) (lf 1026932871938015256) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1679437) (lf 8412679162496524402732) (lf 1679437) (lf 1679437)) (node (lf 1657386792527724592) (lf 9150666044325327929434) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 3288604689) (lf 1026920779927552054) (lf 738675005445144602) (lf 3288604689)) (node (lf 62126769446957) (lf 8264961085922410414108) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569875) (lf 8634058111277509328950) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 6493920521460625080328) (lf 3178765) (lf 3178765))) (node (node (lf 18143619751945) (lf 1008923973335646294) (lf 1044928583044513828) (lf 18143619751945)) (node (lf 34638576050203) (lf 9150638988642703196188) (lf 34638576050203) (lf 34638576050203)) (node (lf 14698602655) (lf 7896107289032050409536) (lf 14698602655) (lf 14698602655)) (node (lf 3277119) (lf 1044931879700398088) (lf 3277119) (lf 3277119))) (node (node (lf 87045020344130017658339344) (lf 123151745089560) (lf 936857579513495614) (lf 87045020344130017658339344)) (node (lf 13490495621) (lf 1117010363385823272) (lf 13490495621) (lf 13490495621)) (node (lf 15503777959) (lf 8486511190180933402696) (lf 15503777959) (lf 15503777959)) (node (lf 3539315) (lf 1044925282898968588) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548899) (lf 102263909990407) (lf 127552744570892) (lf 548899)) (node (lf 11208532131) (lf 864791188308672536) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575462789254) (lf 7084369473998944649260) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13355992207901063725098) (lf 8486484170782192386124) (lf 13355992207901063725098) (lf 13355992207901063725098))) (node (node (lf 1155211) (lf 109960491499560) (lf 7305631311597431685142) (lf 1155211)) (node (lf 1417261) (lf 1053965465221333016) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 7379535399074901999670) (lf 121509793800333) (lf 121509793800333)) (node (lf 111830139851395718072385586) (lf 666609718919331852) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 1116994971498381370) (lf 7674737332057157451802) (lf 10403094675)) (node (lf 1466419) (lf 8265006121918684200988) (lf 1466419) (lf 1466419)) (node (lf 8120885321) (lf 8043645209526441345082) (lf 8120885321) (lf 8120885321)) (node (lf 3195163) (lf 6125012661583527231496) (lf 3195163) (lf 3195163))) (node (node (lf 8043618172539877081226) (lf 1053965467436007520) (lf 7674638259462424887334) (lf 8043618172539877081226)) (node (lf 34638576148511) (lf 1035927976698888232) (lf 34638576148511) (lf 34638576148511)) (node (lf 15504023779) (lf 8634040102376557953088) (lf 15504023779) (lf 15504023779)) (node (lf 3178833) (lf 6051198665889813790732) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597603) (lf 112159246352408) (lf 5903651739295679725588) (lf 1597603)) (node (lf 11611185315) (lf 1008908577555300376) (lf 11611185315) (lf 11611185315)) (node (lf 128107132035271) (lf 8855274919476792344620) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584194605) (lf 9150639015030982262860) (lf 7584194605) (lf 7584194605))) (node (node (lf 112711552966797) (lf 819749699509993516) (lf 7453250300183650320406) (lf 112711552966797)) (node (lf 130303739125901) (lf 900805692213231644) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192777) (lf 8633941017687197483062) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712007864) (lf 127554489851942) (lf 16712007864) (lf 16712007864))) (node (node (lf 10537312389) (lf 918844284206678088) (lf 828755800662294560) (lf 10537312389)) (node (lf 12349489300) (lf 8043699236229295472668) (lf 12349489300) (lf 12349489300)) (node (lf 14832853147) (lf 8265060181606887161914) (lf 14832853147) (lf 14832853147)) (node (lf 3260711) (lf 6125057697579801018376) (lf 3260711) (lf 3260711))) (node (node (lf 86322065875085) (lf 1080992562758418538) (lf 1044931881982099498) (lf 86322065875085)) (node (lf 106115221553312) (lf 963875879145439272) (lf 106115221553312) (lf 106115221553312)) (node (lf 130307766132963) (lf 9150611986836148224064) (lf 130307766132963) (lf 130307766132963)) (node (lf 3375461) (lf 6493929530858903093260) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 136348502523928) (lf 7305631310497920057364) (lf 13221601413)) (node (lf 127005338427555) (lf 918844280247222296) (lf 127005338427555) (lf 127005338427555)) (node (lf 58829979623499) (lf 8633977040986658373676) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974507) (lf 9150666042126304673878) (lf 1974507) (lf 1974507))) (node (node (lf 1302663) (lf 1116987274648551468) (lf 6493974574551758274586) (lf 1302663)) (node (lf 4228243495) (lf 8264916049926136627228) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898621072) (lf 8633995060882726027318) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3227907) (lf 6272523563778688778248) (lf 3227907) (lf 3227907))) (node (node (lf 118209782210711) (lf 963882479503720524) (lf 7674737335355692335136) (lf 118209782210711)) (node (lf 101167352135846) (lf 9150566931048665137180) (lf 101167352135846) (lf 101167352135846)) (node (lf 14832853149) (lf 8855446063959214129210) (lf 14832853149) (lf 14832853149)) (node (lf 3359031) (lf 7674593206973476683784) (lf 3359031) (lf 3359031))) (node (node (lf 4228112407) (lf 1035913683047514136) (lf 108863999754302) (lf 4228112407)) (node (lf 42336097181763) (lf 963882476215304232) (lf 42336097181763) (lf 42336097181763)) (node (lf 1612353544697692198) (lf 8412679177889687191624) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3539307) (lf 6272613637970259607564) (lf 3539307) (lf 3539307)))) (node (node (node (lf 22541666230281) (lf 1008892087766876188) (lf 7674755343157132083220) (lf 22541666230281)) (node (lf 1400875) (lf 1117004865827602456) (lf 1400875) (lf 1400875)) (node (lf 51132727140421) (lf 9150566939844758159404) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175145137) (lf 9150612004428334268512) (lf 16175145137) (lf 16175145137))) (node (node (lf 10805715085) (lf 1080963975456096310) (lf 7231871359099246788634) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 9150404801462079504412) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832672917) (lf 8486511180285328752694) (lf 14832672917) (lf 14832672917)) (node (lf 3162383) (lf 7674512142180183867400) (lf 3162383) (lf 3162383))) (node (node (lf 10330320810210796666888) (lf 1053959969877868630) (lf 7453277329477995986980) (lf 10330320810210796666888)) (node (lf 102816351084699) (lf 864785690750451752) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 8486403099391829803072) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 909828288926007304) (lf 3408193) (lf 3408193))) (node (node (lf 106113677910173) (lf 131948911853592) (lf 1044949475913236548) (lf 106113677910173)) (node (lf 125907840311429) (lf 1080983764853276712) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608659657) (lf 8486529204579442917448) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424633) (lf 7305658327697637818380) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 9060024344) (lf 1044946173620207628) (lf 1204357)) (node (lf 11476983971) (lf 981884780365135896) (lf 11476983971) (lf 11476983971)) (node (lf 4899528773) (lf 8412535047308448284716) (lf 4899528773) (lf 4899528773)) (node (lf 130307900137643) (lf 8486511192379956658252) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1155085) (lf 119856096297000) (lf 6493992586751244533782) (lf 1155085)) (node (lf 33538124898341) (lf 1053967664244621336) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707800064226900869260) (lf 8264979114614571089974) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15168323762) (lf 101165137043478) (lf 15168323762) (lf 15168323762))) (node (node (lf 14161207443) (lf 963875882433953856) (lf 6272631663363885400096) (lf 14161207443)) (node (lf 1466531) (lf 8855301932278463594524) (lf 1466531) (lf 1466531)) (node (lf 6510157849) (lf 8633941019886220738618) (lf 6510157849) (lf 6510157849)) (node (lf 3375389) (lf 693629113566707720) (lf 3375389) (lf 3375389))) (node (node (lf 33537319477275) (lf 1035953267949748324) (lf 909828290939273254) (lf 33537319477275)) (node (lf 1581121) (lf 864793387331960872) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 8412697187890150195264) (lf 15772475619) (lf 15772475619)) (node (lf 3178841) (lf 828743704692031500) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483101701) (lf 119855827861528) (lf 828747003763834900) (lf 2483101701)) (node (lf 15369347237) (lf 1080966172666970136) (lf 15369347237) (lf 15369347237)) (node (lf 114912455598217) (lf 7896071249239915102252) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177963) (lf 8634058128869695373398) (lf 16175177963) (lf 16175177963))) (node (node (lf 7527046286980976582794) (lf 900814492534374444) (lf 7305703369191469744150) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 1008892084880736284) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724066449) (lf 7896107283534492270646) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007723) (lf 891809491094913072) (lf 1007723) (lf 1007723))) (node (node (lf 1237015) (lf 981894679258415176) (lf 7305703374689027883040) (lf 1237015)) (node (lf 34638307680295) (lf 8855355975473992138780) (lf 34638307680295) (lf 34638307680295)) (node (lf 120410684874907) (lf 8043744288718243676218) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424553) (lf 738665109840494600) (lf 3424553) (lf 3424553))) (node (node (lf 121506572181645) (lf 1117024658312331376) (lf 7674737340853250474026) (lf 121506572181645)) (node (lf 5033746499) (lf 1035933474257109032) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 8855491103254022799424) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506533) (lf 6051225687487578062860) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1105927) (lf 774704907143184412) (lf 6272640663966070390804) (lf 1105927)) (node (lf 1035923583015338118) (lf 1026930672914726936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206375243971) (lf 8265060173910305767468) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925295) (lf 8855446081551400173658) (lf 1925295) (lf 1925295))) (node (node (lf 1187857) (lf 900819990092513334) (lf 7305631313796454940698) (lf 1187857)) (node (lf 11745452199) (lf 8855211860285916020764) (lf 11745452199) (lf 11745452199)) (node (lf 1761491) (lf 8265105215404137693238) (lf 1761491) (lf 1761491)) (node (lf 3482023) (lf 7674476113383164837896) (lf 3482023) (lf 3482023))) (node (node (lf 963870386419851398) (lf 1026932874555457612) (lf 747687702258040868) (lf 963870386419851398)) (node (lf 100617260679318) (lf 8855446047466539712540) (lf 100617260679318) (lf 100617260679318)) (node (lf 1810637) (lf 8855464078357723643962) (lf 1810637) (lf 1810637)) (node (lf 3359035) (lf 7305676339897124077576) (lf 3359035) (lf 3359035))) (node (node (lf 10671579287) (lf 94560953106456) (lf 909834889216999492) (lf 10671579287)) (node (lf 13490495683) (lf 1035940071326973992) (lf 13490495683) (lf 13490495683)) (node (lf 128108608643271) (lf 9150548940839411433544) (lf 128108608643271) (lf 128108608643271)) (node (lf 3441009) (lf 7231844329804901122060) (lf 3441009) (lf 3441009)))) (node (node (node (lf 79791760605864921497911300) (lf 1080949681804935196) (lf 6272586621870053474326) (lf 79791760605864921497911300)) (node (lf 90068884532267569981440010) (lf 1035945568885194776) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939107644646129676) (lf 8855446056262632734764) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057660081) (lf 9150639026026098540640) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879456905) (lf 864793392365174842) (lf 1044926383350136858) (lf 11879456905)) (node (lf 132503030849709) (lf 7896044218846057807900) (lf 132503030849709) (lf 132503030849709)) (node (lf 120960373522580) (lf 8486529194683838267446) (lf 120960373522580) (lf 120960373522580)) (node (lf 3293455) (lf 6051207670890045292552) (lf 3293455) (lf 3293455))) (node (node (lf 85231410240267290920763402) (lf 1008926172358901850) (lf 127554355183652) (lf 85231410240267290920763402)) (node (lf 102816283967642) (lf 981879282806915112) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585320401323032608) (lf 7896125303430559924288) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3547567) (lf 891787497708175368) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454621) (lf 864785690750451736) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630151028807) (lf 1053965465221333032) (lf 56630151028807) (lf 56630151028807)) (node (lf 136905372803301) (lf 8855473093253559795784) (lf 136905372803301) (lf 136905372803301)) (node (lf 3187075) (lf 828755799320117260) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 792710504392294412) (lf 286725)) (node (lf 8265006124671624773776) (lf 1008900880973791256) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 118210990497987) (lf 1053968763756265512) (lf 118210990497987) (lf 118210990497987)) (node (lf 1080992019110461640) (lf 8265105227498765598796) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 109960357789828) (lf 100064618266664) (lf 7674539171474529533974) (lf 109960357789828)) (node (lf 102816082649251) (lf 1026940568519524376) (lf 102816082649251) (lf 102816082649251)) (node (lf 121509793849541) (lf 9150611975841031946284) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007735) (lf 9150639028225121796196) (lf 1007735) (lf 1007735))) (node (node (lf 7674638256168252833928) (lf 1008908580172857402) (lf 7674611231267590848538) (lf 7674638256168252833928)) (node (lf 132504104607889) (lf 8633913981795782049820) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134423) (lf 9150620988537844842550) (lf 14430134423) (lf 14430134423)) (node (lf 3162391) (lf 675614715057192968) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 1080983766665396314) (lf 828755801064947750) (lf 120407060603027)) (node (lf 4362575917) (lf 837769590141796392) (lf 4362575917) (lf 4362575917)) (node (lf 123709823778976) (lf 8633995066380284166208) (lf 123709823778976) (lf 123709823778976)) (node (lf 3227975) (lf 7453376393276635529224) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335431) (lf 100064886702104) (lf 6272568606372032331796) (lf 1335431)) (node (lf 8338730055520019054755) (lf 1080963973643681816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 7379535393577343860780) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 8634103159368411021388) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 126452897726504) (lf 828753600967917590) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1080992560946429976) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 9150422830154240180278) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 792721503602212896) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182728842672787832836) (lf 1035933476472012864) (lf 828753601639006240) (lf 10182728842672787832836)) (node (lf 12550824099) (lf 8265042150715703230492) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 8043681238323460374586) (lf 1794139) (lf 1794139)) (node (lf 3244321) (lf 6493974564656153624584) (lf 3244321) (lf 3244321))) (node (node (lf 33537050976269) (lf 1117018060974129252) (lf 7674737338654227218470) (lf 33537050976269)) (node (lf 1441187619047604256) (lf 1008908577555300392) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8634112179769926238370) (lf 8486511185782886891584) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473755) (lf 7674512144379207122956) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630814725) (lf 125353654517784) (lf 6051252713483388846100) (lf 4630814725)) (node (lf 30239321546787) (lf 981890277923356696) (lf 30239321546787) (lf 30239321546787)) (node (lf 8560226109437932765320) (lf 9150449846254446313516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175177933) (lf 8634085150467459645526) (lf 16175177933) (lf 16175177933))) (node (node (lf 81605370723245044590002182) (lf 981879286095626284) (lf 127555698081814) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 6715389547731715719196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085524113) (lf 8633977046484216512566) (lf 123709085524113) (lf 123709085524113)) (node (lf 893021) (lf 15570763899) (lf 893021) (lf 893021))) (node (node (lf 84022336846697872777953286) (lf 1035937874518523976) (lf 909828290536620064) (lf 84022336846697872777953286)) (node (lf 11437512784544503578662) (lf 8634040082585348653084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869853) (lf 8486484160886587736122) (lf 6241869853) (lf 6241869853)) (node (lf 3244331) (lf 1044925282630533128) (lf 3244331) (lf 3244331))) (node (node (lf 990879889489035404) (lf 864776894657298456) (lf 127555698294832) (lf 990879889489035404)) (node (lf 13624729795) (lf 963880277192015912) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040516) (lf 8265060189303468556360) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3457383) (lf 693631312589963276) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122439) (lf 900805696441352220) (lf 765693304674533396) (lf 1122439)) (node (lf 22542605918217) (lf 963882476215304216) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173263995018) (lf 9150503889449974857772) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 202317723697200) (lf 8634112174264247173210) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 2214731785) (lf 981884783653765174) (lf 6272631660065350516762) (lf 2214731785)) (node (lf 62125695688745) (lf 7527091322972686172188) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134467) (lf 9150548930943806783542) (lf 14430134467) (lf 14430134467)) (node (lf 3227913) (lf 6051198663690790535176) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768329) (lf 1117004867103031372) (lf 6494019616045590200356) (lf 18143619768329)) (node (lf 136352328261814) (lf 8634112140179386712092) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843415) (lf 9150639005135377612858) (lf 1843415) (lf 1843415)) (node (lf 3522875) (lf 7305703361494888349704) (lf 3522875) (lf 3522875))) (node (node (lf 53328528777241) (lf 112155286634520) (lf 936859785516154954) (lf 53328528777241)) (node (lf 13758963909) (lf 1026938369496236072) (lf 13758963909) (lf 13758963909)) (node (lf 15504007367) (lf 8855419050058031251528) (lf 15504007367) (lf 15504007367)) (node (lf 3359091) (lf 6493992581253686394892) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 936849886958714892) (lf 548875)) (node (lf 2617548835) (lf 1080958476085461016) (lf 2617548835) (lf 2617548835)) (node (lf 963880284776317062) (lf 1117021358502264872) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925227) (lf 9150548943038434689100) (lf 1925227) (lf 1925227))) (node (node (lf 221195) (lf 102263909990440) (lf 6493974572352735019030) (lf 221195)) (node (lf 8633913991695816810634) (lf 1117012562409111576) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724033677) (lf 9150638997438796218412) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007715) (lf 9150666053121420951658) (lf 1007715) (lf 1007715))) (node (node (lf 1812127763) (lf 1053944576715079738) (lf 909828290133966874) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 7527136358968959959068) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510272585) (lf 7379562422871689527354) (lf 6510272585) (lf 6510272585)) (node (lf 3293463) (lf 1044917586049024008) (lf 3293463) (lf 3293463))) (node (node (lf 8043492070650799079562) (lf 1026943869671735392) (lf 828759099599880230) (lf 8043492070650799079562)) (node (lf 35738356211759) (lf 963870381587218472) (lf 35738356211759) (lf 35738356211759)) (node (lf 6778806339) (lf 8265105220901695832128) (lf 6778806339) (lf 6778806339)) (node (lf 3195211) (lf 5534689831825006821388) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597579) (lf 105562444922904) (lf 7305586274501646270484) (lf 1597579)) (node (lf 55528088969221) (lf 918836583665713176) (lf 55528088969221) (lf 55528088969221)) (node (lf 114912455614661) (lf 8412553061706957799468) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742765) (lf 8855473095452583051340) (lf 7315742765) (lf 7315742765))) (node (node (lf 112710479126669) (lf 131950724382760) (lf 1044926383081701398) (lf 112710479126669)) (node (lf 97318390292621) (lf 819740897712603164) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 8265006136212335362102) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 792723702625468452) (lf 2039929) (lf 2039929))) (node (node (lf 10537312403) (lf 1116998269764829248) (lf 7674593220167616217120) (lf 10537312403)) (node (lf 12013838485) (lf 8855337961075482624028) (lf 12013838485) (lf 12013838485)) (node (lf 12765696388745191374874) (lf 8855337977568157040698) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3162407) (lf 7305631303900850290696) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663781805736230924) (lf 1117019160485757030) (lf 828759099868315690) (lf 85837127663781805736230924)) (node (lf 12953518256) (lf 1116994970222805032) (lf 12953518256) (lf 12953518256)) (node (lf 13134604253569890156580) (lf 8486529200181396406336) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473761) (lf 6051207673089068548108) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221568645) (lf 128652189450264) (lf 828750302298767380) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 1053947873035026456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 8265042159511796252716) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 9150611998930776129622) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433745) (lf 1053936880133685292) (lf 6051252716781923729434) (lf 1433745)) (node (lf 4228259887) (lf 7527046286976412385308) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229187940496) (lf 8043699250522946633782) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1933532) (lf 5903588682303826657288) (lf 1933532) (lf 1933532))) (node (node (lf 84023517546408279781031942) (lf 1080973871060746312) (lf 7305793446681575456800) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 8486484144393913319452) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 8412724206189379584058) (lf 15101305051) (lf 15101305051)) (node (lf 3244337) (lf 7231871349203642138632) (lf 3244337) (lf 3244337))) (node (node (lf 4228128799) (lf 981870486713761816) (lf 1044943977012838448) (lf 4228128799)) (node (lf 15235375299) (lf 1035937872303685672) (lf 15235375299) (lf 15235375299)) (node (lf 1062977070777794724) (lf 9150503904843137646664) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3441003) (lf 7674539165976971395084) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122313) (lf 963856091493089308) (lf 7305793440084505690132) (lf 1122313)) (node (lf 1333088032240467976) (lf 1035940071326973976) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 44535388921925) (lf 8855401020266358947884) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177961) (lf 8486529217773582450784) (lf 16175177961) (lf 16175177961))) (node (node (lf 5436088337) (lf 1035927979182309430) (lf 1044925283838492698) (lf 5436088337)) (node (lf 35737416572945) (lf 8412535038512355262492) (lf 35737416572945) (lf 35737416572945)) (node (lf 14832787653) (lf 8855419040162426601526) (lf 14832787653) (lf 14832787653)) (node (lf 3195149) (lf 828743704423596040) (lf 3195149) (lf 3195149))) (node (node (lf 2214797333) (lf 1026938371845161046) (lf 828759099465662500) (lf 2214797333)) (node (lf 94905178124558541550665770) (lf 9150666010240467468316) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794207) (lf 8043681241621995257920) (lf 1794207) (lf 1794207)) (node (lf 3309887) (lf 101164197068808) (lf 3309887) (lf 3309887))) (node (node (lf 87046200935750735069642768) (lf 125351036780568) (lf 127556636950590) (lf 87046200935750735069642768)) (node (lf 125907571875973) (lf 1008926169741606952) (lf 125907571875973) (lf 125907571875973)) (node (lf 1044962122311188646) (lf 8634085142770878251080) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3252619) (lf 6272640659568023879692) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154362793995) (lf 7305793435686459179020) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 900819985864507416) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575395639430) (lf 7379517379178834346028) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 109412288167125515646877738) (lf 8855419052257054507084) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1269899) (lf 112159246352424) (lf 1044923084546768918) (lf 1269899)) (node (lf 26941055131685) (lf 1080987063388209176) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 7527109351664846848054) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859795) (lf 720652914045222924) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 900825487650652224) (lf 1044946174559731738) (lf 14161191059)) (node (lf 3959873587) (lf 8412580074508629049372) (lf 3959873587) (lf 3959873587)) (node (lf 5839069209) (lf 8265006138411358617658) (lf 5839069209) (lf 5839069209)) (node (lf 3244315) (lf 6272586614173472079880) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 1080987064931844192) (lf 1044931881713664038) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 1053942375476805672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772459235) (lf 8855401031261475225664) (lf 15772459235) (lf 15772459235)) (node (lf 3211601) (lf 6124985642184786214924) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7158066364012550996100) (lf 112159514787864) (lf 6051225691885624573972) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 1026922976333217816) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614601) (lf 9150422824656682041388) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693645) (lf 9150666036628746534988) (lf 7315693645) (lf 7315693645))) (node (node (lf 6346382602072256233604) (lf 837764098019508268) (lf 1044928582104989718) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 918820090991149084) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 8855301946572114755638) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2039992) (lf 127554489901094) (lf 2039992) (lf 2039992))) (node (node (lf 10537312389) (lf 918844284475113544) (lf 7305676353091263610912) (lf 10537312389)) (node (lf 11946721428) (lf 8265060165114212745244) (lf 11946721428) (lf 11946721428)) (node (lf 14698569931) (lf 8412634134196832010298) (lf 14698569931) (lf 14698569931)) (node (lf 3309863) (lf 6272631650169745866760) (lf 3309863) (lf 3309863))) (node (node (lf 121506572230805) (lf 1117021359509012586) (lf 909828291207708714) (lf 121506572230805)) (node (lf 4765294659) (lf 981890277923356712) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425541) (lf 8634112159970596012096) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391845) (lf 828744804203675660) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074183301) (lf 136348770959384) (lf 7453205263087864905748) (lf 11074183301)) (node (lf 127005875298467) (lf 963880277192015896) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 8855337969871575646252) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974503) (lf 8412724223781565628506) (lf 1974503) (lf 1974503))) (node (node (lf 1433735) (lf 1116987274916986924) (lf 828750302701420570) (lf 1433735)) (node (lf 11879702699) (lf 8412490002516081475612) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 8855355989767643299894) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 6493884492663606050824) (lf 3318163) (lf 3318163))) (node (node (lf 819742003734659206) (lf 981896878281670732) (lf 1044943975939096608) (lf 819742003734659206)) (node (lf 101167352135830) (lf 8412724189696705167388) (lf 101167352135830) (lf 101167352135830)) (node (lf 1843421) (lf 9150593969139103825978) (lf 1843421) (lf 1843421)) (node (lf 3408183) (lf 1044926382142177288) (lf 3408183) (lf 3408183))) (node (node (lf 10805829787) (lf 1053928081825431576) (lf 111063023042622) (lf 10805829787)) (node (lf 55530505183301) (lf 981896874993221672) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400238163494748198) (lf 8486466154184659615816) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3285391) (lf 6493974566855176880140) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926082057) (lf 1026906486276390940) (lf 5903651740395191353366) (lf 40134926082057)) (node (lf 58827831877675) (lf 981902372551442456) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928820162629) (lf 8412724198492798189612) (lf 59928820162629) (lf 59928820162629)) (node (lf 16174948529) (lf 8634112177562782056544) (lf 16174948529) (lf 16174948529))) (node (node (lf 11879456909) (lf 1116992772206690358) (lf 7305658335394219212826) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 7084387479601361141788) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14765670596) (lf 8634085132875273601078) (lf 14765670596) (lf 14765670596)) (node (lf 3211535) (lf 1044916486537379848) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 1080981567373705302) (lf 1044931881579446308) (lf 1269787)) (node (lf 12550815914) (lf 900814488306286632) (lf 12550815914) (lf 12550815914)) (node (lf 6510321697) (lf 8633977051981774651456) (lf 6510321697) (lf 6510321697)) (node (lf 3440961) (lf 936849886690279432) (lf 3440961) (lf 3440961))) (node (node (lf 123705863954589) (lf 136347495235608) (lf 1044949476047454278) (lf 123705863954589)) (node (lf 15369543813) (lf 1117012562409111592) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803303) (lf 8634103157169387765832) (lf 136905372803303) (lf 136905372803303)) (node (lf 3449251) (lf 7453232280287582666764) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 9328459800) (lf 5682272796012252938260) (lf 1335429)) (node (lf 12013854883) (lf 1008906378532012056) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 8486322023603420708908) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772442827) (lf 8634085144969901506636) (lf 15772442827) (lf 15772442827))) (node (node (lf 24740957921293) (lf 123154362794024) (lf 828752501456273430) (lf 24740957921293)) (node (lf 24741897609229) (lf 1080989262411497496) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 8412553067204515938358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 991349) (lf 747682208390889498) (lf 991349) (lf 991349))) (node (node (lf 12013756563) (lf 981890280943468608) (lf 6493992592248802672672) (lf 12013756563)) (node (lf 1466515) (lf 9150449837458353291292) (lf 1466515) (lf 1466515)) (node (lf 8120967193) (lf 8855301948771138011194) (lf 8120967193) (lf 8120967193)) (node (lf 3473693) (lf 7305604282303086018568) (lf 3473693) (lf 3473693))) (node (node (lf 15944730714125) (lf 1053967666190827620) (lf 936849888703545382) (lf 15944730714125)) (node (lf 35738356162593) (lf 900822184887795752) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 8486484164185122619456) (lf 15504007363) (lf 15504007363)) (node (lf 3342681) (lf 666609714825691148) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630585349) (lf 119856096296984) (lf 693635710636474388) (lf 4630585349)) (node (lf 125905692565637) (lf 1116994970222805016) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595131529) (lf 8265006130714777223212) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726117) (lf 8855419057754612645974) (lf 15906726117) (lf 15906726117))) (node (node (lf 7527046286980775231620) (lf 900814492802809900) (lf 7674638250666331865110) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 1026906483658653724) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353741) (lf 8043681236124437119030) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007707) (lf 936845487368699952) (lf 1007707) (lf 1007707))) (node (node (lf 30238247673875) (lf 1008916276754251848) (lf 7674638256163890004000) (lf 30238247673875)) (node (lf 34638307581975) (lf 9150503880653881835548) (lf 34638307581975) (lf 34638307581975)) (node (lf 990912328639266970) (lf 8265105217603160948794) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3457321) (lf 7231862342004387381256) (lf 3457321) (lf 3457321))) (node (node (lf 720662262378037388) (lf 85764591550488) (lf 1044946175633473578) (lf 720662262378037388)) (node (lf 13356277955) (lf 1053947873035026472) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 9150639008433912496192) (lf 130307766132933) (lf 130307766132933)) (node (lf 3539301) (lf 6125012663782550487052) (lf 3539301) (lf 3539301)))) (node (node (node (lf 73735) (lf 819740903416971292) (lf 6494001592850987663380) (lf 73735)) (node (lf 1035927981061849222) (lf 1035937872303685656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314784459) (lf 8412634126500250615852) (lf 129207314784459) (lf 129207314784459)) (node (lf 1892527) (lf 9150593986731289870426) (lf 1892527) (lf 1892527))) (node (node (lf 1140957193) (lf 918834388870463542) (lf 7453205266386399789082) (lf 1140957193)) (node (lf 1433771) (lf 9150359765465805717532) (lf 1433771) (lf 1433771)) (node (lf 1794259) (lf 8412679167994082541622) (lf 1794259) (lf 1794259)) (node (lf 3547567) (lf 1044912088490803208) (lf 3547567) (lf 3547567))) (node (node (lf 7896026205551422750854) (lf 1035940073810214988) (lf 7305658340891777351716) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 9150593952646429409308) (lf 12953526455) (lf 12953526455)) (node (lf 1810589) (lf 9150611983537613340730) (lf 1810589) (lf 1810589)) (node (lf 3391803) (lf 7674611221371986198536) (lf 3391803) (lf 3391803))) (node (node (lf 1302683) (lf 100059182333976) (lf 936856486981271620) (lf 1302683)) (node (lf 125907571876035) (lf 1080976068271767592) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608643239) (lf 8265123239698251857992) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457393) (lf 7305631306099873546252) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79791760605869320014209030) (lf 1116978478555529244) (lf 6493947550754970746902) (lf 79791760605869320014209030)) (node (lf 96218878664867) (lf 1053959967663112216) (lf 96218878664867) (lf 96218878664867)) (node (lf 100344827939109294114897932) (lf 9150593961442522431532) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789224625) (lf 9150666047623862812768) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14026940553) (lf 900822189384204346) (lf 6494019610548032061466) (lf 14026940553)) (node (lf 132504104607919) (lf 8043618171436002656284) (lf 132504104607919) (lf 132504104607919)) (node (lf 14765555860) (lf 8634103147273783115830) (lf 14765555860) (lf 14765555860)) (node (lf 3326223) (lf 6124994647185017716744) (lf 3326223) (lf 3326223))) (node (node (lf 85232590831888008332066826) (lf 1008926172627337306) (lf 7305793448880598712356) (lf 85232590831888008332066826)) (node (lf 102816283967642) (lf 1008900880973791272) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101305041) (lf 8043699256020504772672) (lf 15101305041) (lf 15101305041)) (node (lf 3178821) (lf 7305793433487435923464) (lf 3178821) (lf 3178821))) (node (node (lf 123708011454609) (lf 900814488306286616) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687899719) (lf 1080987063388209192) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789388489) (lf 9150620998433449492552) (lf 132506789388489) (lf 132506789388489)) (node (lf 3219847) (lf 765688906628022284) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 1044931879968833548) (lf 548869)) (node (lf 1008911880453079184) (lf 1026915279751708696) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127007083520195) (lf 1080990361923141672) (lf 127007083520195) (lf 127007083520195)) (node (lf 1117020816129425608) (lf 8412679180088710447180) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 109960827576454) (lf 100059182333963) (lf 1044919786011836438) (lf 109960827576454)) (node (lf 129205167022243) (lf 1035947767908483096) (lf 129205167022243) (lf 129205167022243)) (node (lf 130305886871749) (lf 8855473077860397006892) (lf 130305886871749) (lf 130305886871749)) (node (lf 974947) (lf 9150666049822886068324) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 1008908580441292858) (lf 1044928582373425178) (lf 1204243)) (node (lf 864788446912544912) (lf 8855274910680699322396) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 118211661586583) (lf 8855491097756464660534) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211543) (lf 7231799291609604079624) (lf 3211543) (lf 3211543))) (node (node (lf 120409073885339) (lf 1117012563415990362) (lf 765703200279183398) (lf 120409073885339)) (node (lf 4362575901) (lf 864791188308672552) (lf 4362575901) (lf 4362575901)) (node (lf 1859683) (lf 8855355995265201438784) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 7674737322161552801800) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597575) (lf 102263641554968) (lf 6493929535256949604372) (lf 1597575)) (node (lf 1351717) (lf 1116992771199516696) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 7527109346167288709164) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194667) (lf 8855464088253328293964) (lf 7584194667) (lf 7584194667))) (node (node (lf 81000833945388945089052676) (lf 128651921014824) (lf 7305658333195195957270) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651620) (lf 1117021358502264856) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302214727) (lf 7379562420672666271798) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 101165808132128) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182728842672787832836) (lf 1053947874981527616) (lf 7231871362397781671968) (lf 10182728842672787832836)) (node (lf 12550824083) (lf 8412616103305648078876) (lf 12550824083) (lf 12550824083)) (node (lf 51133398212635) (lf 8265042167208377647162) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277089) (lf 828750301493461000) (lf 3277089) (lf 3277089))) (node (node (lf 85837127663781805736280084) (lf 1117018061242564708) (lf 1044943976341749798) (lf 85837127663781805736280084)) (node (lf 1441187618913386528) (lf 1026922976333217832) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1876069) (lf 8634085138372831739968) (lf 1876069) (lf 1876069)) (node (lf 3490139) (lf 1044916486805815308) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9463472261) (lf 126452897726488) (lf 6125039689778361270292) (lf 9463472261)) (node (lf 30239724216359) (lf 1008911876090232856) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044945627757707400) (lf 7527172396562072010796) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175177901) (lf 8855446079352376918102) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187979) (lf 1008900883591462956) (lf 7305793441184017317910) (lf 1187979)) (node (lf 1433647) (lf 6862963500321660567580) (lf 1433647) (lf 1433647)) (node (lf 132505178546321) (lf 8855337975369133785142) (lf 132505178546321) (lf 132505178546321)) (node (lf 892989) (lf 5460866824533992112136) (lf 892989) (lf 892989))) (node (node (lf 84023517438318590189256710) (lf 1053952273028038728) (lf 127555698163744) (lf 84023517438318590189256710)) (node (lf 11437512784544503578646) (lf 9150548916650155622428) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321741) (lf 8634058113476532584506) (lf 6510321741) (lf 6510321741)) (node (lf 3309867) (lf 6272640657369000624136) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 900805692213133336) (lf 891809487940730928) (lf 1302559)) (node (lf 14161600707) (lf 981894675969933352) (lf 14161600707) (lf 14161600707)) (node (lf 1062977070778040484) (lf 8412634141893413404744) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3539303) (lf 7231817308207136849932) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1237127) (lf 900805696709787676) (lf 7305703368091958116372) (lf 1237127)) (node (lf 26940786663433) (lf 981896874993221656) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058123378647646346) (lf 8043744281021662281772) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657386792527724592) (lf 9150621008329054142554) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 3288473609) (lf 1008906381149601846) (lf 6493992588950267789338) (lf 3288473609)) (node (lf 35737416605737) (lf 7896026204447548293148) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 8265123229802647207990) (lf 14430134419) (lf 14430134419)) (node (lf 3260681) (lf 6124985639985762959368) (lf 3260681) (lf 3260681))) (node (node (lf 2214797335) (lf 981902375571374166) (lf 765702100767555620) (lf 2214797335)) (node (lf 1531963) (lf 8855473069064303984668) (lf 1531963) (lf 1531963)) (node (lf 1843359) (lf 9150666026733141884986) (lf 1843359) (lf 1843359)) (node (lf 3162431) (lf 7453277314084833198088) (lf 3162431) (lf 3162431))) (node (node (lf 53330676293661) (lf 117653515862040) (lf 127557308973136) (lf 53330676293661)) (node (lf 125907840344261) (lf 1035945568885194792) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007335) (lf 9150566955237920948296) (lf 15504007335) (lf 15504007335)) (node (lf 3391859) (lf 828752500785184780) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286739) (lf 85771235328007) (lf 127555697999884) (lf 286739)) (node (lf 2885984291) (lf 1116987273641295896) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 1117024657037197352) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13355992207901063921738) (lf 8265123241897275113548) (lf 13355992207901063921738) (lf 13355992207901063921738))) (node (node (lf 352267) (lf 105562176487464) (lf 828750302432985110) (lf 352267)) (node (lf 8633913990596238000266) (lf 1026943867054456856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510062301325) (lf 9150666019036560490540) (lf 121510062301325) (lf 121510062301325)) (node (lf 811091) (lf 675614719150833672) (lf 811091) (lf 811091))) (node (node (lf 5570256915) (lf 1080966174479351866) (lf 936849887898239002) (lf 5570256915)) (node (lf 1080969475564880016) (lf 7896071240443822080028) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8120967255) (lf 7527136375461634375738) (lf 8120967255) (lf 8120967255)) (node (lf 3326231) (lf 5903651732698609958920) (lf 3326231) (lf 3326231))) (node (node (lf 8043618172539944263818) (lf 1035951068658057312) (lf 7305703377987562766374) (lf 8043618172539944263818)) (node (lf 35738356211743) (lf 1008906378532012072) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181492323) (lf 8412679173491640680512) (lf 7181492323) (lf 7181492323)) (node (lf 3457357) (lf 5682263784414951669772) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335443) (lf 109960223064088) (lf 7674521155976508391444) (lf 1335443)) (node (lf 10773096719422698307588) (lf 963872580610506776) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128106595147973) (lf 8486340038001930223660) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194661) (lf 9150621000632472748108) (lf 7584194661) (lf 7584194661))) (node (node (lf 112711552868493) (lf 136348502523944) (lf 6494019608349008805910) (lf 112711552868493)) (node (lf 130304007577771) (lf 837755296490520604) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843418185) (lf 8412580088802280210486) (lf 62127843418185) (lf 62127843418185)) (node (lf 206716307161204) (lf 792724801734443046) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10537312403) (lf 1116998270033264704) (lf 1044926383752790048) (lf 10537312403)) (node (lf 12416491669) (lf 9150485866255372320796) (lf 12416491669) (lf 12416491669)) (node (lf 12765696388745191309338) (lf 9150485882748046737466) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3211559) (lf 7674566185375712411656) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397525) (lf 1117019160754192486) (lf 792726997066711082) (lf 88521223397525)) (node (lf 12953518240) (lf 900825483422728232) (lf 12953518240) (lf 12953518240)) (node (lf 107598678076771388835266596) (lf 8634103152771341254720) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490145) (lf 6124994649384040972300) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 131950455947288) (lf 720657308400746516) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 1080969471201902616) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829174317131) (lf 8412616112101741101100) (lf 58829174317131) (lf 58829174317131)) (node (lf 8855504637150434525356) (lf 9150621006130030886998) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302667) (lf 1080958477629521964) (lf 6125039693076896153626) (lf 1302667)) (node (lf 3154468903) (lf 7895981168451274506268) (lf 3154468903) (lf 3154468903)) (node (lf 1080978823225868432) (lf 8265060179407863906358) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3162371) (lf 6051162634893771505672) (lf 3162371) (lf 3162371))) (node (node (lf 118208171532435) (lf 1117002667811340360) (lf 7453367399271520305184) (lf 118208171532435)) (node (lf 101717107957911) (lf 8634058096983858167836) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810651) (lf 8486511182484352008250) (lf 1810651) (lf 1810651)) (node (lf 3260721) (lf 7305658325498614562824) (lf 3260721) (lf 3260721))) (node (node (lf 2080595991) (lf 1008892084880637976) (lf 1044946176036126768) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 1080973869248479272) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 8043744296414825070664) (lf 1892455) (lf 1892455)) (node (lf 3457387) (lf 6051252709085342334988) (lf 3457387) (lf 3457387)))) (node (node (node (lf 22541666164741) (lf 981870489734168604) (lf 7674737328758622568468) (lf 22541666164741)) (node (lf 1333091880732508168) (lf 1053954470104891416) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 44535388921869) (lf 9150548925446248644652) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177905) (lf 8634103170363527299168) (lf 16175177905) (lf 16175177905))) (node (node (lf 5436219409) (lf 1053942377691824182) (lf 6272640667264605274138) (lf 5436219409)) (node (lf 62126769446953) (lf 8633895967397272535068) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832787605) (lf 9150566945342316298294) (lf 14832787605) (lf 14832787605)) (node (lf 3244301) (lf 666607515802435592) (lf 3244301) (lf 3244301))) (node (node (lf 1677893641) (lf 1026938372113596502) (lf 792723698531827748) (lf 1677893641)) (node (lf 94905178124558541550665754) (lf 819749693805658152) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1761439) (lf 8265042170506912530496) (lf 1761439) (lf 1761439)) (node (lf 3350935) (lf 882806691161735176) (lf 3350935) (lf 3350935))) (node (node (lf 87046201075363972919820304) (lf 126450682626072) (lf 7674737355146901635140) (lf 87046201075363972919820304)) (node (lf 15369609413) (lf 1026940568519524392) (lf 15369609413) (lf 15369609413)) (node (lf 132506789404901) (lf 8855446071655795523656) (lf 132506789404901) (lf 132506789404901)) (node (lf 3375481) (lf 6494001588452941152268) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 85770966892568) (lf 7674737324360576057356) (lf 1106053)) (node (lf 12013838499) (lf 918834384642424856) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 7527091331768779194412) (lf 1646665) (lf 1646665)) (node (lf 15906726115) (lf 9150566957436944203852) (lf 15906726115) (lf 15906726115))) (node (node (lf 1400971) (lf 112159514787880) (lf 6125057705276382412822) (lf 1400971)) (node (lf 33538393350187) (lf 1117015860944044056) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854109071898132676) (lf 7896044233139708969014) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859763) (lf 720652914447876108) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 918839886160166976) (lf 1044949473094664218) (lf 10403111059)) (node (lf 1499315) (lf 8486367050803601473564) (lf 1499315) (lf 1499315)) (node (lf 8120885273) (lf 8412580091001303466042) (lf 8120885273) (lf 8120885273)) (node (lf 3277083) (lf 6493947543058389352456) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 1117015861950873696) (lf 882806693175001126) (lf 18143888236565)) (node (lf 11732417495893667069982) (lf 1080963973643681832) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789635) (lf 9150548936441364922432) (lf 15369789635) (lf 15369789635)) (node (lf 3244369) (lf 6272559594774731063308) (lf 3244369) (lf 3244369)))) (node (node (node (lf 872488965) (lf 117656804573208) (lf 6125012668180596998164) (lf 872488965)) (node (lf 15369281699) (lf 1035930175722176536) (lf 15369281699) (lf 15369281699)) (node (lf 128106595147913) (lf 7379562415175108132908) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693613) (lf 8265123247394833252438) (lf 7315693613) (lf 7315693613))) (node (node (lf 7526974222789667537028) (lf 864785695515344940) (lf 828759098526138390) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 963856087935942684) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901350691461164236816) (lf 9150449851752004452406) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16712007864) (lf 101166881873968) (lf 16712007864) (lf 16712007864))) (node (node (lf 1286293) (lf 963880280480464968) (lf 828759099197227040) (lf 1286293)) (node (lf 12349374612) (lf 8412634117704157593628) (lf 12349374612) (lf 12349374612)) (node (lf 14698569883) (lf 8855355991966666555450) (lf 14698569883) (lf 14698569883)) (node (lf 3326247) (lf 6493992579054663139336) (lf 3326247) (lf 3326247))) (node (node (lf 88521223348365) (lf 1117021359777448042) (lf 127555698245674) (lf 88521223348365)) (node (lf 5033730115) (lf 1008911876090232872) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425509) (lf 8855473088855513284672) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424613) (lf 7305586270103599759372) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221666949) (lf 85770966990876) (lf 7674566191972782178324) (lf 13221666949)) (node (lf 127005875364007) (lf 981894675969933336) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 9150485875051465343020) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974447) (lf 8486511200076538052698) (lf 1974447) (lf 1974447))) (node (node (lf 1433759) (lf 837769595577647158) (lf 720660606935629850) (lf 1433759)) (node (lf 11879702695) (lf 8486276978811053899804) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 9150503894947532996662) (lf 6107619411) (lf 6107619411)) (node (lf 3350935) (lf 7231754255613330292744) (lf 3350935) (lf 3350935))) (node (node (lf 963857191810515078) (lf 1008918475777507404) (lf 6272640672762163413028) (lf 963857191810515078)) (node (lf 828762948696850582) (lf 8486511165991677591580) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101305037) (lf 8486529196882861523002) (lf 15101305037) (lf 15101305037)) (node (lf 3424567) (lf 6494019600652427411464) (lf 3424567) (lf 3424567))) (node (node (lf 10805829783) (lf 1080949679992307736) (lf 15570763838) (lf 10805829783)) (node (lf 11953832472922519257092) (lf 1008918473160097832) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1612353544697462822) (lf 8634040106774604464200) (lf 1612353544697462822) (lf 1612353544697462822)) (node (lf 3375473) (lf 828750301761896460) (lf 3375473) (lf 3375473)))) (node (node (node (lf 79790579942186610048679940) (lf 1035913685531148316) (lf 6051225692985136201750) (lf 79790579942186610048679940)) (node (lf 90067113590792198824411146) (lf 1008923970718318616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 8486511174787770613804) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057856721) (lf 8855473106447699329120) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14026940557) (lf 1116992772475125814) (lf 7453232287984164061210) (lf 14026940557)) (node (lf 91882494649641645491159056) (lf 7379535384781250838556) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14765670548) (lf 8855446061760190873654) (lf 14765670548) (lf 14765670548)) (node (lf 3244303) (lf 5682272789415183171592) (lf 3244303) (lf 3244303))) (node (node (lf 50029859676187) (lf 1117010364392734806) (lf 909828290805055524) (lf 50029859676187)) (node (lf 12550815898) (lf 918828887084204072) (lf 12550815898) (lf 12550815898)) (node (lf 53332555735073) (lf 8855337980866691924032) (lf 53332555735073) (lf 53332555735073)) (node (lf 3473729) (lf 127555697967112) (lf 3473729) (lf 3473729))) (node (node (lf 106113677893777) (lf 819749693805658136) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412634141899923931268) (lf 1026943867054456872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404873) (lf 8855464086054305038408) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473785) (lf 1044926382410612748) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597573) (lf 94567060045848) (lf 5903633724897170210836) (lf 1597573)) (node (lf 15235080355) (lf 1026920777309929496) (lf 15235080355) (lf 15235080355)) (node (lf 5436416071) (lf 8855256905078282829868) (lf 5436416071) (lf 5436416071)) (node (lf 15772442795) (lf 8855446073854818779212) (lf 15772442795) (lf 15772442795))) (node (node (lf 42334217707533) (lf 123154631229480) (lf 7305649325995941199894) (lf 42334217707533)) (node (lf 33538124898317) (lf 1117018059967332376) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854107422429315212) (lf 8486340043499488362550) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958565) (lf 765696606900404250) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 981890281211904064) (lf 7305649331493499338784) (lf 14161240211)) (node (lf 12550856883) (lf 7527172387765978988572) (lf 12550856883) (lf 12550856883)) (node (lf 8120770585) (lf 9150449853951027707962) (lf 8120770585) (lf 8120770585)) (node (lf 3490077) (lf 6051252706886319079432) (lf 3490077) (lf 3490077))) (node (node (lf 33537051025429) (lf 1053967666459263076) (lf 127555698212902) (lf 33537051025429)) (node (lf 1441187619047702576) (lf 918836583665713192) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15504007331) (lf 8634058116775067467840) (lf 15504007331) (lf 15504007331)) (node (lf 3359067) (lf 7231790286609372577804) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 123154362794008) (lf 7231817312605183361044) (lf 1409392645)) (node (lf 15369281669) (lf 900825483422728216) (lf 15369281669) (lf 15369281669)) (node (lf 128107132035209) (lf 8412580083304722071596) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726093) (lf 9150566962934502342742) (lf 15906726093) (lf 15906726093))) (node (node (lf 647185) (lf 918828891312324652) (lf 1044931880639922198) (lf 647185)) (node (lf 1062946280693907620) (lf 1035913683047612444) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085556881) (lf 8265042165009354391606) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007675) (lf 127555160989744) (lf 1007675) (lf 1007675))) (node (node (lf 30238650343447) (lf 1008916277022687304) (lf 1044931881311010848) (lf 30238650343447)) (node (lf 65425170161703) (lf 8043744272225569259548) (lf 65425170161703) (lf 65425170161703)) (node (lf 1810525) (lf 9150548933142830039098) (lf 1810525) (lf 1810525)) (node (lf 3522857) (lf 7305649318299359805448) (lf 3522857) (lf 3522857))) (node (node (lf 990879889489084564) (lf 774704900767711256) (lf 101166881423408) (lf 990879889489084564)) (node (lf 13624713411) (lf 1080969471201902632) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132901) (lf 9150666030031676768320) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359079) (lf 6272586616372495335436) (lf 3359079) (lf 3359079)))) (node (node (node (lf 188423) (lf 837755301926486044) (lf 7305658332095684329492) (lf 188423)) (node (lf 1035927981531652230) (lf 1053952271081603096) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314768067) (lf 8486421102795223040044) (lf 129207314768067) (lf 129207314768067)) (node (lf 131957100691630) (lf 8486529214475047567450) (lf 131957100691630) (lf 131957100691630))) (node (node (lf 2214731789) (lf 963870381587218439) (lf 7674566195271317061658) (lf 2214731789)) (node (lf 1433767) (lf 6863008536317934354460) (lf 1433767) (lf 1433767)) (node (lf 1728707) (lf 8486466144289054965814) (lf 1728707) (lf 1728707)) (node (lf 3383707) (lf 5534689829625983565832) (lf 3383707) (lf 3383707))) (node (node (lf 18143619768341) (lf 1053954472319729740) (lf 7453232293481722200100) (lf 18143619768341)) (node (lf 16711622839) (lf 8486529180390187106332) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 8855473085556978401338) (lf 14832738461) (lf 14832738461)) (node (lf 3440955) (lf 828759097586614280) (lf 3440955) (lf 3440955))) (node (node (lf 1302679) (lf 102258474024984) (lf 127556503666756) (lf 1302679)) (node (lf 13758931139) (lf 1117004865827602472) (lf 13758931139) (lf 13758931139)) (node (lf 15638257863) (lf 8412697192288196706376) (lf 15638257863) (lf 15638257863)) (node (lf 3482023) (lf 7453205258689818394636) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79174032212100) (lf 1116978478823964700) (lf 828747003898052630) (lf 79174032212100)) (node (lf 102816082665643) (lf 1080981565829988376) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082885) (lf 8486529189186280128556) (lf 114912724082885) (lf 114912724082885)) (node (lf 1085497268139327664) (lf 8855473108646722584676) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11879587985) (lf 918836587893719098) (lf 828755800259641370) (lf 11879587985)) (node (lf 106114751766673) (lf 8264979100320919928860) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 8855464076158700388406) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 6272568599774962565128) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897410068490) (lf 1026940571136852058) (lf 7674737337554715590692) (lf 85232590957989897410068490)) (node (lf 4362575931) (lf 1026915279751708712) (lf 4362575931) (lf 4362575931)) (node (lf 15101304993) (lf 8265060184905422045248) (lf 15101304993) (lf 15101304993)) (node (lf 3195205) (lf 7453367386077380771848) (lf 3195205) (lf 3195205))) (node (node (lf 864779649745649808) (lf 918828887084204056) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98530627489893313900199942) (lf 1117015860944044072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899593) (lf 8855491107652069310536) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375485) (lf 7453250294686092181516) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p38474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da95bc1d700ce4ada9a5c5a100694d2624684cea5a7039c9695347892248b29a2c2410c921b329a1c0f3012602dc05a920f04014d0603381d702a94cfe32682bea0ab41540cc81971f4541567ef819d20a94cf616680eb073a0bca94fc06703ae4a7a97cc1d100c20cf497c533b808e03c491d53398b820fda20ac06b08294cde32082c08edb1ea43b650c3a3360cf4861525d8096497299ac08b01c20a9402080a4a66704240af8144a66302540ee9326a65f075c06c532d8426090290bc4090a151d0e3a1827a8df3025c90b45298a52149c90c40c58df20312995c04b24794ca621b8082a64f040c06c52cda59a02a294fd29f02a94c960338157253f006c94f532381ee0712990c08f25ad4c7e3c086e08daf017404886d7260d4c763f1877b0ef20e9a98dc0690866178c20952efa5de07c2127c24f01894aa616792a88f1b1ff43c65319812e0b5406c44658132119298bc0ff04014b0606292c1028d4c5603482d701b14c4e21384b4a61f0744046930ea6230cf439a530f821a0cf496b530d806e02a2985c6e50e894c1e251805d07764c1a984c05d260f108420046f7818a1bdc372807a8dfb1bf406253058dca1e5a978c16525e11bce37980c4a5574aac12647e790061f9c34953038cfa0c3a963c05d04ca00ec03b474d8dca1d3295ac16501ca099c1658734a5630e7417b473580ba4ac43d487350496003c00292b4a5630174374870d258d093e958824e8ed71f543b553018cfa0c2a97fc7090e294ae600a80c525721b423a3c7a90e8d4bf633992308f171dbc3c552cda59a031237ac6f501894aee1b580c5257605ea917c0c5096a48bc37952dba5b607aa97dc6e50ddd4be6086814484ef0dac13b52f78a82135c29652a380d24a8a97ac08f04ed4bce1c282e7074d1d76401875ca5e3017407281cb03d60514977c7090e494bb619782c2a5d71d1c3d486f0a5a3024c07a82b525a14ba63f98774a5cf089c19a52e585ae0962971c6af0d921fc440188008e7b1f7c39e407f8196034c03f52a385ae4a8a3d0c8030f411dc6177839e8eb71d6c40687708fe71fd43f946fb8df60312970c39f0dbf1b7c3ad52df83f60ec296ec3b3254b03cc9524743818a4ae43a147418ff61d02398c7ed0e614b6e39286e58fda1b92969c06104ce4b4a96cc16503d54b5e02f80c52582053296ac80d0eb54b4e01c80768ddb1ff437652198d261b2490c87e4a55f1a4c95787b2a5a3014405a52cf8ffa1d0a958d2b10e614b2603092c8a59b1bcc3fd86ea8daf1e2c06286d70df94b2e37b80c48f0b1fb43c252c984220932963c07700060512962c04b247101fe024807ea587026406c47518ea20312384c7ed0e114b0638492b18fda1bda3a8c6f9249e051236ac6d50ea14a9604981b725491c163fd8704a54f01dc06292a70dc11c5e3ea87168e5b4ac439652bf839e051295ec7fb0e591c4e3fe87128f031fec3c052bb8e264ae63fe86f4831f02540c752b782220552385c70b0faa1cca95ac14500ee4ace38292b18ff61b82380c7fd0e014abe40687e488d3026423452ad8daa1cd23e5c8030f954aae39a80c50daa1bea954c21104954a9e3fd86f2a54b013c05a52a384260962042c06501091f7633286db8db61f72040c04d01014a86500851313f94a7e07c807e832702540c9529d87ca1d662ad84f48dbb1b743ac529b843a087c34d52998bf21ac23b8c77107414a5e05684a0a52b05e40d346d98fe61b643ba839ea5270c5c19952818d9215ec9408800a5230d7c35a528f86c21ad2946d24300691b7e36f8770a5170bbc641528989b64a12943c4db0aba4a1609b84f6a5071dc43a9c80d0ea54a0640187aaa4ff1544366527d82860d1a3f4c7e90d251e7e3cf880d0e3549ee08083b28ec71e9c3d88762a4f320343cf52778bea1ac293ac6010d6149ce29692718d261e8c3fa87e8a4df0ddc1bc8325051549b6934869a85fb0c1417e80d8a4d719b43665269805e00c42d252678abe02b40fc81c0a4cb088c16e828aa4c70b6c145477d8ab619241f784968d9f0f5c00a877d0ff61b3a930c5c524bf1b2c27a4217842e08541bd525d80ca03ec03f525b8aae0eb41015259878a118292bc0cb0a1615c292ac1df0a1215c23b3c7fb0ecd494e20f8f88a4a31e1c927c7d50e15493620785db8bb61a6a925c3190661492631792478d3e16c4922c6c90f6e1fd44025243842e490610c869a881b01ac206523f8aae127291ec0f92477019403f42098aae1282101c2090196080a91cc065087e020a91bc64d0d9948d62c084d2a467019421e8082a46303fc1d4830ea45f1fec3c9446181321182916c5830d9948ae2be86cc8aff0764100857f0d9948a604c83bf2451020603280fd08760202914c47f08c1489e27284e70d32488c19852258d920e7c40088030ee5488e11f823700694886326921f8abe1b3290ec5430d7a114c315921b8a561b243cf9219901a1ffa90bc2dd0519485610d82888c271af431584530c25484e34e86af0b5648463f887b590061ed23a4c6c90e921f7c403520f8c9a48362ab86cca4171af42a184530a61482626280d8a40f047c0c65205a40a0dfc1c38b06a40b2c6c1c18d1ca407137c2708034a40318cc175866aa3ff1afc18a838b06fe0db28fec21b05b609828fdc6310a8e11e28fcc24904d547de25784b31c41) (ReplayFast.packedGroup 6 0xd2e08080f31f490d0e1a1868b069505ee0e7810d02f550ee2158078a87304240868f8ea583017c9605437821206740e7817b25fe051a985d30b25e950d602c8034a867167434d54318b96192432580bc841f0b24107829504f10c4615c80f501710c2618880cd061150be2af80b3038950b62c485aaa8571e743d954298b121ed42d554278aaa1b32a12c55509e9508e089818aa8430f9427e541f89ba4a72a0ec4dd09e9506e31d86cca8330f1420754178f621f32a0ac7eb28271b6c335541181ee02e29ecc5fb27b1503e34b85caa81b153c26e84f6a79318a49e4540b89ba13eaa04c23b0669501e2fe85c4a80b0c6419a540387de13eaa00c3e927ff136c27c53fd87d213f29fdc4c30b094fe63f587c50c294fde26d84f6a7eb0fbc2e553f385060dea9f8c71f10094fbe2cc80348f2b1dfc3ca53ed826a13ea9f5c5990b2e00d29f4c7a90ffd4f9e2a686cca7cb155c99953e38cae03620fcd2e9074107d60fc81f501b14f8609b8334a7bf189436653dd86020ec29edd2d50e354f662ca85c6a7af1e3c3d253d585064f4e18c8374a793024404793c8a7a30c641ba93cf85ba197a9e6c7f30f994f2e0f381a88993132406c53c98b1618529e3c09301e603629e2c5510a794f0e02980b6a7830dac1cc53bf88ca11a41df8208a77b07649ddc10101b11fd601f805f01be4eec3fa87050dd54eee0d080a4a7730b341ce8394a76f0b341ce86fb0eda0e529dac0e108e2010c40551c98ab207128a7c423085247227efcfdf08ee453a9d9c047016d4ec616c86750cbd4ebe0ed811703154eb6326849ea75714dc90353a981f648ce0269232a74f076c0aa52db873a073496d53a583a60cf40a253a384824e8618d8332a6cf18f49b3539f86560f029a5c5a3269517962f2869aa73b169434d539b8126070a9ccc55d0d994e5e1e483c70d354aee3c583fea3ab023c16892ba8e87023c168836b0e8506e624781b9016d430e86191d48e5b0834963872d04954e5618b8330a607040c9815393885e103a9c8c581040d4e3e0ef8154a71b18fc311538ba5060e7a9c4c9f1270f18fc90f53858c4621e29c1c0fb24a54e0600c923aa6ff16542e2537d85b219cc185537b891e1b32997c067265d4de606b81fe8cf719ec366537781fe1334267867b24594dd62ad86cca6e7191436653718c8a487a9b7c59b0c454db626d929ca6d715e425a53698c820b0a9b3c5950c454d6612085b70d3504969ac8124a47303f491c53658ab613da8fdd36301e647ea9b1c6770d990aee15d86cca6c34b543ff535d80660fda37ec6f30dfa1b843c5935ca6bf490c120535d80f6001c1ff535b828e4d6638286fea6af1d943495355877a10529a9c4ff0b9e10529a8c3b508014d1e3bc86c8a687130c33f53338c7e1b32994c649243d4c4e052930f8dde4c363818124a6130ef41fb52cd81ee123405c52b582020802958c6c90ef20e821e1c55704090f061e183c10d354aae02882bb092a02e292dc0f924a7012491d524d82ca4afa8fdc4d3268e133a406c04f036e4d0a405c08b2599202603092aa849f0184127480780d6493236bc4a70dad09de0478276900703a49894801859a4ac23fec2d3261d1fee2af925a8feb072c99947ed80d64ca23f4c1cb25691f7e25293088fab022c98647cf8856494a03dc05d00f501de02e807680f3017403c407d80ba01f230ac6bb0c29184635d86108c1f1aec307452f8d7a14ba295c6bd0a5516b634f85ac8b5f1a7c2d7417b811a05ea125c061049502a604580a884f3023c13c417d811a05f20bfc08d02fd100e03184028803018c20040a58116029222bc09108ad0ffe03183fe84a30184128424d80c209320a6c05f0299051e02f81468293017c0a4414b80be052a0a2c05f0289029e04580a68f9312c48fd427b811e09ea357c69d0d5d0db635f836c8a631af4298452d8d7a14b21b8c6bf06e10dbe35f836e8b631a7c2d845a98d3e16a22d5c69f0b551f0e3fa87e88f6f1fd43e147578fea1d5a39dc7f50e751ec63fa87b68ef7200c40040158fda0052381c7ed0e051bce3fd86f28ef31dec3bc47658ef61d923a5c77b0e951cfe3bd873e8e431dec39047af8f621eba3d3c7b10f4d1e463d887908e3f1ec438f47c58fbe1f3a3dfc7df0f891e3e3ef878e8f731f7c3dc46d3901a1b4a3d4c80d0f911e7640687be8edf1dbc3ce47998ede1e62395c7a90e551c9e3ea87268da31ff4368477f8ffa1dfa394c7fd0e511b2640586c8900b2024364480190021b223ffc7ff0d911fae40386c88fcb201436446938fd61a4a369c7e50d25005636980148da31b4400a52db81ca017496d534f86d607441688394a553018495452bf821a017c95f52e580d24b9297bc6bd25ed499604b9264a4c7025c9315235820248d205ec093017902e604980b884b301a412c44638132118a233c09908cd0986034826084bb01a412e425b80d2096a12fc06904bd0a4604b82908513025c144428b812e0a2a146c0970519485604b9214851f025c147440f80d6103a0aac06702a9056e033815a82bb019c0ae408780ca021a05bc093016d02d604980b48177024c05d415980ce05620abc06702ad020e0328082a40f0254903418d812a06320c5c0950315064604a8190882301ac208441380d6104a9a6c3c508194b1607e92c4a3fb01a48fe52dba5b6)) (q (ReplayFast.packedGroup 6 0x25c0158095207209d44548fc121c6090419793672476213443c899303ca41d481981611e1d22a614980d1018e024c00c802b012a0c2c36686450c76190c4af887911520904a5a899ea073034401582590526031c04c8093012e02547df907b21de440c81c90e5054a43f4185867b0d9a44043229105067a11bc46e5039812e0254868832f209240e40af88189f83024c04a829d052a3f027f4cfe9053245baa43c2751d3d3f9604c8093097a1272337d49b06c641f4a3f83810d7e1b34312866f1fca521c824854504ea52bc47794b78d4a52c634e92e2a95f05e414980d1018e026400c809700564d9c31d863f04820c2ca5c90e3112e08ac4ad54878c4a0344015825910ba1a94a4388790c7e52f44345487852603440638099012e0ec4859830b0c8a21a27f2d49b06c641f4a3f86cd0cde3f942b18871130609d48244fe586c641f4a3f86cd0c4a0a4c06880c70132006404b802b26ce18ec31f82410616158c472897f12aa1a947f25049812e521ca578199033a4122a57d4870126025c7cb81971fa552ae04980971fc6066488d466fa4fa031c929802b065e034412c8093012a19bc42e888911ca05e4a5588dd014652c47dd54ab9112034401582590526031c324863f0c8a23ac18594aa8cdf189493e80c724a60cbc35294af296619bca5b863b1fca21a444b895502f208ac8714fe5812652f443889851136028c174822b1fc952f61c086bf0d3a52ee2a192e2a973024c04b809502f2028c8718fc1052a3efaa5bc099012e0254a5588591136225c45494a382f2528a337c293018e0344337830aa91305e4a4454b5814608ac7dd54b38526031c93e94af01a2026404b83b10616190c31d895b12fe42cc4cf54b19f7a0994765475f86da1d7c3f986aea95f0a4c06880c70c8a52b618583b0a957025c11590e328f609d48b28f3504ce455aa3dd47b10f151f62ac81fb03813cee1158f3aa2b7026404b862d0c6e51f279dc09721c652a41b5915b1e76099c8b754a9a2ce426419e9156a94f114c295527d813202542a79084a04b4094815501da03a3e340cc901ea04b40941b5901ca3731aac93e507da936244c83e947f10fe05e44c4854f1226526c83e947f10fe05e44c48099012a4212859c27508a642cc8dc547f8aba4442859d0b3067a4622888c093012a43e609b81c2a1cf162c13a84530c29438e0498097012a3eec872829921cd421626e853ca0fb41f443f88f701a2031c015809504b2438c46a949d294a157c2ac947f12ca26644dd84d10962444487c833d210952960498095065e070aa4ec093012e025415e82c307521b2c0e050e39162031c00c90e324765272871d4a5012a41dc87154a5852602640498019012e00ac04a832f0482070c9b3855f0aa626dc4b28989294709d4a50c4532205438e14980990032025c0158095294a528283ec0990032025c015809521c60a4c83e94a3294b09049b389b704ea4402a51d07d21c603440158259294322c40638019012a48ec875949d8132025c04a822b134e4d9c4db82751e2a0994877507da1c623dc06880c70132006404b802b012a41f412c88b120ee08ac4d39367247626dca4f827521dd438e1c188f7062a2354a50949ca0ef438c19e9076a943235447b80d1018e024c00c80970056025442a907d057a0ea491d82591162527c8678f1302ca41e2a4fc33d1dee099483b507d81a200ac12c819511ee024c04a832f20fa0ea4a4bd497067a407483a81a11f5141f645880c7003248ec42a80cf012a0ec4100856512f2050c83c8ef704ce41f2a4ec0c70126006404b809506de1d7c3d888551e360b0415e86250c96190411389a7209e26da78dc3a9210248ec86b81651e35526e067802902a952662fd86b08bb3176434d549781260254867903703423ef2a4ac7eb0db6198a74fc6bf012e02541b88e9f26c1524e32086cca923191c16047618f8a1d82a47c7dd0fd552363f5948b8f7216a2a44c24921f5521e0498097012a3efc86881a1207152163e28610a907024c16080c7061d520611d82c290ef14fc3658093012e2174352838b10c621dc42d82c1058651fc170887b0d5e1fdc36d86650c5e08ec43a48778d4a1a7435f838110ee21ec31992e2a7d31fc4357487787021afc32a865310ee21e42c7862d04ea4fa4308547f8d96024c04b83010581518635f838128c151f64af936712b551ee0bc8982a8f31a5c19a546ba8d626cc31988cca8d7189c31688d0a09f162c2d5503d812602547ecd03d28d6413c0ce8fd8a8ef1d743aa503da07a435aa3ac6dd0ff151ce269849c9f9b06840cb8fcca8e30344063830aa8df1b6c3f5546d8f6a1dec34685aaa07b40f40d08fc4a8d7065c0cc8f9ca8d31ad4489546785b6086c12d44ed81fe519410992e505ae090418586430bde164c2e283170d9a13b434d546585ae5172a31c0530171518631682750ffe4b541b642218442088c34d545f84460deaa2ec21304b5516e08184d0a7270ef49c9545981fe0ea41835457821a4b02879d0f708e243ca808c46d08ee4042a2ac557090e1b32a29c0ff03b20362a28c2d50556513e10a8288a89b480ca19544b8c5e50b2a24c5b1288f484435743c989ca0f2434d52898ab24a22a22c46f08da3e7aa21c38505d648929e6d3cd0c215106332943f8db61fdaa1ec5890b1e33f2345c1691f19) (q (ReplayFast.packedGroup 6 0x23927d4c69d291d26ce3ec866488e71cf443d80d1005609641d482e1130a3d1c35286bf0d3a26cc312864d0c8211cc1c1927d25c63c6e2a5854512a911ce35286bf0132024c04a887510d221e4357858b0fe21fdc3da86db0b5219ac2398477202252c41b48fa893671a9404c8093012e0b0c113832f0d5e1fc43da896110ea18bc2d5904f0b0e4e124c2c093012e257e325948090f70344015825907523f8c049809711e621ec4af864b25d9257e7f183a910f6024c04b89a3065e257c161487b812602540de887b12c3412481e836b1f81257e7f188ad07521afc06380990126006404a86250d96193432082b7038225844d9887b0b160e0c2a5923b10a2257c3dc85a907a249f44c281791f5243cca4f8f1a92bf1a743f5473d8126025c16082bd0c4a1b2c32686410c96089c35f869d294a1cf434386a511ba23ac42e85ab0706152c922473d8d7e1abc3f887b512be413c4ad873d10e9257e35f887912be1cf61c1866e83370d8c83e88d70d4a4fa404f88b50336526c1b1907d11ae3d1c42f86a501a2024c04b802b012a1ed412c888d0d5e1fdc39e86db1fa6089c7ef82c105c20ea4135903d1f820cf480e8197033a3eaa7f1c093012e0c04a484fdf8c4a1904325890d209e24227e9c093012e0af416182e106021894332890e8337526c1b1907d11ae027c45a8f4710be1a9406880990126025c015809524fa240c35e854504b23f4c48385550d9a189432686410c96191c47f890d12120cbc48784530b160af435794b105c20ea43f887f70f6a1b6c2d4866b07a23f7c23b819b1f513f4e28e88289e8f52741978093012e02540de81c3075221de36582c0813f0d8c83e809f11ae51fc43b4f238aba43e24c9c093012a51f243bc8890d3a217c1c48877120e152444f87f10ef61af4454d27d1205227e35286ae9113026404b862d0c6e24349b3890890ef217c352927d0aaa240c36685450d7a0e2431294b0901f15549fb475f8146257a050d04503323e4a04fc36320fa526c0498097012a51fc04f880f0ebe028442c927d0ab6226c44b817901463efa050c099012e4d9c068802b04b2033c063809301420cbc44f8877075208044c9854d0aae22a4819888901463fa476982671fd9222604c809710ba42cc4384877a092217443c8877062a14fc34e946081432224068802b04b20a4c0638019012e025487291571e4645941338f3522d648f404185fd01413c8e04a809721ca0344015825928b23f4a444c0d10056096414980c7012e222444f8f231e8e09a48c5937d23053c8e0688093012e09947fe8eff1da651647ac8f23067a066442e489f818e4e02444c29301a2031c0498019012e02547df90ef054a099487e91071e2a0c2c2fe80828ebf203c04f949b06c641f4a3f8889113e0a4c015801904820e0404b875f0456459a3afc8eb0d4a0c543af489f852600ac00c824101a209640638097012a227c115887511d648ec2a7897f02f2527c877489f81a200ac12c80c70032025c04a90e5295245ac42e937d295648f47fc4889852600ac00c824101a209641c086bf019e031c04b88591112228c18a86371fc60dc40bc94a9113615342a88201113d3f8e29f869d26c1203e04f949b06c641f4a3f80d10056096414980c70132024c00c809704ea203ca2c8fe326ce09049be900506d6404c14e917aa00b0a4c01580190482034412c8093012a3f1444488eb045643b27e2cfa9053a41dc8754fa99f523ef419e8fc49fc714fc1c086bf0d3a23bc43c88a91f82048c2ad895f0c72028c364872103553f060498095292e40f2407c09f28fe203c1d848ed8d4a1a8447648a98a9e51ea407c0cf018e1554100409fa9360d8c83e947f07021afc14980990032025c015809f075248f4454899304ea3f0440790e2932703440158259012e025483d90ef21fa440478a833d1fc522a600c923d075251fc068802b04b2025c45489931ff240147fe8f4704d2460a802c85902f249f444d4ffd84ca098c7ab4ff981a200ac12c809722ae4594a548f351fc7099c444499391521b3400c923d0752034401582590526024c04b832f04824d142df864313263f8c8008097012a0674051902520b60cf446e4fe98126025c7fc819d20c53f8e04b885910f60ba48d949938126025c83291af230e3ff47ac819d04ce2162454c3a907021afc14980990126006404b802b04ea0dac4548fe9101f09049b388ef10f21a9440748a9853a0a54802480f8d9a189404c8019012e00ac120934526ce257c337c54b2961027ea4d836320fa51fc33788a92072027c197904910321474439409f915240e41c086bf052643448b7809f28d6203c0bc927d12fa23942a494b6901f0e0435f809710ba2164439887b0d4a0ba435794b122621fdc2bb94128143025c8b294ab10b20ba443d409fa2de22a4868903901a200ac12c80990126022404b86cd0c8a190c4c99105113e4594a5591691fc6455c88d909905962174407885910d2113c228809f0142072c0868245257145be454903901a200ac12c8293018e025c18586cd0c861914882889f1fa752a4a55885c913f024c04b822b10b2227c40e889703ca028c7e9510581a200ac12c94b311d5434614980d1018e434281cc29301a2031c81c90d1a83652b281cc275132540ce434817912a9264e93e947a91530a4c06380990032) (ReplayFast.packedGroup 6 0x3d724cfc1cf021a05324cdc3cd0d35266616782509327015c22483f69307074c0a6498181e2020a4bfc1c12392044c0c949738c3a0f34231496f8fd61f1430749698f8a1e924afc06904b600ac06c495b8fe21ed42d4490f8a8a1af418a817924e51e7e3cf81a8921719b4358490989b61a6a475c63511d5241e20a844691ff012404248f389ee13f4477c4df07ed23b62c585a891d70f542d4447d871211f2474c6cb038206fc02780b88f77164c474478f8f221eea23ec63901461fac3c7847c91af0c740988334916b163c30748a98c9a02cc16048a387ba0fb401a48898c6e0e1411582e70551204e02980bc88a3026404b936e889f261404e4245813e1ad412242a18f7a1cfc1354245813a3f8c12289850c050916068802b04b202747f1809f048a23cc45680891355091604e8fe30132024c04b824505420d049b386410c46228c16082c30b0e18bc17082270cca091c2d5434181a2197a150c8ed013a3f8c06882a10d5e1fc43da865f0132024c04b93670c82188c4cd82c30b0e18bc11385aa854303440158259013a3f8c04f8099012e022432f9367054218bc47542a18132024c04b93670c8223ac16082c305c2089c14fc6652896091e3d887da848b03440158259013e26bc47b88b1011309248cf4037911a00dc113809d1fc6243c46b8099012e2614484862f0112243432086230b0e166c2d5890b0f661aa4124879d0ba5022604e8fe3121e2614484862f111a00dc113882911ae0a4c04f949b0126025c2c585ab0f7a1ee439f87f7011211ac32682c105c209ac1388247048a01cc14f90b11f6a4bd497587d4853f235c04f83410d5e51a2044c0992936027c46b80d10056096486188ff08a622a201bc8291026235c04e809f2936034406380990126022400c80970056025416186cb0c9a190412c888d247623fc486803706621a6429e890308a6466c1328f72806f45dc8ac8fe7213a3ce4228844f048e091409f813d01ba00dc95c419b834a491a04ec09d0336243c04f88d7116a526c06880c7005622341748259061642dc8c6833d237d066e04f809d0336244c34e88d7116a2224150895b120e227c47787f112be1dec0498097236e0a7c807495f8d76194c486495b813a0a8404f88b50126264c3af885f11fe028c80748ef8a8222a2150c09f013a235c068802b04b2223415082490caa242a150c8b50132024c00c8097005646147f8919b05320a748c691590cf219f412085c1093646748cb846d11fd027604f86b511de264c150809d013e235443f895b12be158c4c4495f91aa1d7c4dd86330702264c43f831502f215149f29487136d256e049809512ca028c2b1895b131123be04e819b013e0a8418a88ef24fa262446a8093012a257c791887e92bf259404980950146256e0bc8fc291df26642ad88ef266626da477d27d1312150446a862d04ea156c93e89890702024c04a8e9f02f243e443f48e98be61712465c6a90b1e4862464c5c70d2e0cc2462c22b0b61230e31590e6916712bc33148798b121a7c90c45278d320cca150c09d11ee066e04f86b4813b027c0cd809d28fe0a8442e852711d11d7e2ab88ca8a4f49f42aa88e502f2024c04b809521fe3f0c13a80a311de4ccc46e42a1a936027c0cd809d28fe49f4293875f0542509c4be42a18d3a03440498097005602542a28179062a0e0435f90ff1f8641fc15086c90eca0dbc19e825921e11d7e0cd809d2936027ca3f8527062a0e0434e86bf0126006404a86250ebe15140bc86c91d3e3f0c83f876505320a741b7910921d20cf41d784ed21e11d7e04e927d12fa20f493e85650a2e25a2293d27d10e621c4a13875f0d4a0e0434e86bf013e149ca5d88688a4f1d7c1c0869d0d7e026404b80950c7e21e413a86af21fe46d43f885270ef521ee25c858490eb190c366409d813a21d23afc099012e1d7a43ad47f0a3a20623afc62d0c6e21e49b3887488e7157c24e43938c72456a04ec09d0a3a209204ed27d2936027c0cd83930d3a15241c086bf013a18dc3ff879d0d4a11cc0bc875f09b6142c1fc8659130216242e8475f8a1e25a2239d49b013e066c1c98549013a066c1c083150c6e3a7c2d3949b01a2024c00c802b012a196413082411f890e4e34e854907021afc04e86370ffe49e40ca927d0726260ca3d92f70a321d7a1c9c3810d7e18dc3ff87a904ea0e462c58610813b15241c0869d0d7e02640498089012e025423988050f5e147428c850f013a1d7c9b3894312de49f426d897f253a05e44ad80a31f85027618a854904ea518487f90b11ff646d41c98391013a0664a2b84a30af51d7e0ca8093012a25cc4a4927d09b651ec94e875f1f8511ce04c80930c4a18e4319862d22b611cc2ad83ef093d11ce4d18653133d10ee826903b03323e6a0cdc8b3013e526c93e88c5087615742aa885b02f2066a21dd27d118a026404980951042444442d81791f86443483f81431186136c0cd94250a3e05a445e8f19253a10ec45f846f221d066e42d8821019e031c04a88c90402079486a409fa9360d8c83e809f033611cc459947f10b621ec1c186a50d7e4f7c93e88c5119b1514a5848cb8c8a3f9243dc85b07061a9435f869d0a7e156c45f92e30e7b026404b86350c56232c9b388cc88e7024c04b873d05c221ec239895f0d7e23ac3178f4710ba0e0c7d4854524fa)))) (q (q (ReplayFast.packedGroup 6 0x1cb6132872c9e57418c2be9363028210a483185810afa105c06a80c900d6133c795914d20e2453c861d237061541c60358067218e01a48d087e9067a47a2795c0c9082e430c2674edb8afa122c36649a391560bac447448385c2099c8724141a0c606f420b806b00ca120c79589a3205a3e1c7c484251efa0194035832f1e7e13cc0338f091f0e035402d8027002e16143668f0f0b7a48c41fb905b1eca11aca2a84950c9a03bc1658f851db2128c02082a51016207c0a088c093473cac032841700ce107c20d8f0b1f163e0428084f300ca03540138017004a16143668f0f0b7a48c41fb905b1ed21254326863f1182268c76d4f2b80d601947b8841f1ee9120e831806b00ce01942c084831ee23c0c793856522dd120e83184830192105c2678f2b082e03242678f0f24553cae795806b00ca3dfe7c4841b1f053cae2be93629daf005ca0888098c8e1b32241d063037a430c19784bd0b0215f4241922b00ca01ac79f80691e9e035406480250c9a18fc248830b05163b647b2907104c62202241c41701aa0324034806700ca106c7a68f071e563cf47c1820d03961b3424186490c9a12447bf860506163b5c04884a70b9e3d8c06f82631011430e245922b20c541c614c82a51e6941be14c880aa0db0354064830e8cef061c7a34483819219dc24184cea0c744147589062a0bf0cf48f5502d80d601a486191a49de710ac8fa41bd9de601ac0328ef1037a10ac83741bd80ca01ac7798ef100ce40b420b80c920e2417c2be858102d210a4836940d230645ec035904120a606f48bb8fa0a0bf4414779907100ca01ac778806920be105c06484d30cfa46148334ef388463bca8c2c2671139460e06980c9004606348e4917ba6c64d228bbc199102d3bce7799177101e3ac28bbd1051de6203c831c83f0a3e265a779c41720c601940338edf1de63b8c8b7c1670a0220da779c581083e3bca8b6c7870f0a493c9658009028d44162b99104a2d3162c31485aaa2cf164c2e351658d2a142a812d0251ea9458630586090b26172a8aed36309a5456e2c485a8a2af0b4c988507180d641c28a5c55b27ed44c682d8976a237108c8f15111a3be10748f15101883a477286dc1a122013f267e490db033a3f727e4c1a1032e3f22887c06b00ce424c0b090529dc31544770510d89b6156ca01510784ca206a882ceb10a32146c42944a18c9a02cc2504f0f804e005c322864307ed3b860698023243e0632766c54f0d993b2e7658ee31d8e06647704ecb9d963b340ce8f0e9d9706840cb8ecaa2034c3c05350f9a1de3dc2462c6430b8904fe31b88c4827b04fc09e92b8a1df108421391d8a09b0d84359501d86c61aca808c64b0d993ac675890b110353ac683b90ef2022099c758842b21fe12a40358065203a41340b4882f21f23ff287fc35f06b1413606980c9040e0354033908d061e49d4868501d8af205c441f5011a1de3ac425480d3019201ac03380650d6a0d7c103901d1e123be420f85792022413487cc5f9089140768778eb101a60324032820721f220fc2bc8f2706be3ff486885f9203943e606980c9040e43bc75884a901aa01ac03286b502c6059c771832f1e3e434413184490c020c3c79250ef9d6212a406980c900d601a40338065040e4344224860121de43cc77e81671e4143ce034806702d205c484550ef8192035418780d3040e01a4415883f109e15e4177912293530bbc1d348f191e209244d450eb8a02425a873c91b05de25d2872c06b00d201947a790e3a2ba09a48c750c380d601a4032841f08563d3a83dc06900ca3d4c8b0826923253ac606990770192081c35880d5218620ac40d907b21a249d42ff85f9061e213c421884705de1a7c317866b0fb21ed4a258265107e0324034919322463ac4268857503ce205c3bd83852442207a868d05b20c541ee40d882b20b641ec83182ef24ea213a861c0d320ee032410386b500d2019c85890c302d205bc0b8901f21160cbc1329088a1870354034806700ca430c0b3816d1dfa3c2c76f832f1df6098c78693031e01430e06a806900ce01947908f2f1df2058c771832f1e3e098c79893031e493b9677281631df542c644e851120b6226283ecf0102c63baa83dc0d501a60324032905b0ae2418c26e9275253a0c3c2688f68a0ef0d8c35a506580d2019c03290651dfa05bc811506580d201940b481631dcd3cce034806700ca3ccc0b49096a0c7418c832896b0a3624da832c5110a2a24f2831c83f105e143441b505b80d6019c26d850aa09b239c124898ea093239c4c7824911393ff640d8ffd104540f62ad9332a077059c781503982be3c0a819d03302ca05ac8145033a09a058484750318192134c32284cc8ff7032426984cd0cfa1fec9b1502584c63daa80ec0651e61404e0b2816b2061404649e882f03d22452802c33d22953ff61248846935f26bc7984ff980d2019c18f835a9fe301a40328f8b235609948c04fed80d201947a5918d04d245627f4c26704ca45b27f3c64b0476503c1984fe580d601a47efc5930bd90d66034806706b13f4e289850f1122130c44e4fc5839a4ee2404c2cb10113f0694183a09ee71a5434c82249ebb0a447a3c31f06ed3c8e1da841b07fd3a7e00f8027005a00cc90184f89377178ca2e49afa27e099c89745378a6e064a4d5d29b04b1268e14982990516) (q (ReplayFast.packedGroup 6 0xd2376c3bd08191b462ef840e8b07086c931457da1c6099c76b4493860e191c187449181fe07fc1038307061e123e2ac880889070a0c15f43d785ae096a071c0530169010e2128477008612941da80e31e461e0c3bf83d681c7109423b804301c614441eb879509690f4e046810d039e4ae21e1c085003e103217ac6350b510ad6350858912b61aba01cc6352425005600a80390846019c0328417083e106c7858f071e1e509c83142ad84ce06e6134909682830c5c19a41298ab613ea06ec649241902a6397824c814f14e40c6408b839603ac9604039828200540b18501024620dc407883f1d62146442940158da201ac01c8015082e3cac88d85810ff500e600a86d1082e0324035808b014e00e421591cb239a03742c084cc8073029c00a81410da202a4084816100d601a401c91a725a61b8438293a523d900e6054810902c2022c01c8417037240b496986e30e0204a20dcc1230192009c00b80dd099a133c1fb880f0bf6170424188991fa622ba06ecf0f01921224916915c8153039c01c806b082e01a40338017004a429c133842b02de432403b90cb0dc61ba437686d501ba3edc0dc846b01520a4c152916f213d06e6033806b00d2429c16580c9004e005c26783f70cc2170417a82a5213d03760648017037247ea053c0150da2050403580dd014d07b61758385074d037609180dd0b0613f206ec4172062105c06980c90d9a48b4266855f0401022e04580d523060372093d1f1084e47d206ec41700d63bcc78781bc811701ac20b808b01ba4ddc77940dd81aa4bf2053c42b085247ba045c3a90d9a034c064855f07850056368814100d601a405391432252049c89d801501ba0ae404582b5223e09940648017016e01ac20b86cd112a1564266889d095a454a045c0dd057201ac366848f0926022a06ec06b01aa032400b80b50172157c8aa86cd0cf20c2a00ac06b0246443c01c8fdd01ba00540f686ef014a0a4c0358067212601a489480d501920c1c1ae8823067a45220f6c01500d6019c84981090246443c01c930c811745342139152802b01ac7ee80dd00ce424c08480692252048c887803901aa034c0648023032a3f240c583672292074c169833d274a4c4438682650eda447c1ca839b060e0a4c155913500d201ac8948211059e0374045841700b6009c00b92f50e8a1d1c37280150de24b1c3ea911f08d60f4c8aa93392299049e0a086d1014e01ac09180692252099c887881a814f1b440358067014e0ab42488127039610ac86441278da205040b580e5007201ac0348067220a07b439286e50e0615f49698127214d15f603580672176049e0848126892315f424882ad014e1b440a0806b00d2019c8d290c902121bfc1cd905f25e11bfe0358ef320da19e49cc4491855a1b440a0816b102d0ab605386d1028205ac07280d3019201ac03480670046005c0ca81a1032e15f48d290c9202e444c0e580b503160a4c1b3849125a20ab48bf91bb258e0834167930a8923019c03590c900d246948e5849104ce4c448f5457d88561b42248c06b05960b4c8e340a7814e072c033806b0392420c368814102d6048c20b86ff245615f44798491038a205a37fc06700d6105c06484cd2062134c8658ee126c5029e3688141082e032437f84cd09a63c247b8855b08d601ac9b1867b02d600e480c91cd014e4bec9694f718192105c818937b09993c26064841709a61334368806b028201a47848ff3091e4d8c8d34f0980ce01ac03490a702120324266846b02d600e486d4483890601ac8728ed784ca45c237fc6d102823c243928f710dfe1b940b5803900d601a40338ed7214e04249864ed78dfe05ac091841701924b4c40b8f850ab23b5a7c2c0d5019201aca1784bd091a0c2c8a74f718da205040b58123239223cc40b4f098ae61b440a0816b01ca07b4479c06b02821b4437f81a1082e48ac787842920291bfe0ca80c9002e02dc2468557024613f2368c14111e61bfa053c1a1014d037e04782110da1029e06f80a68dff019403580671e12058c091940d0dfe3b6406480171ee202dc05a864d0d9a01ac032848f09263e1c2128f7c9ee3019403580671e12058c09188370aba4fda37fc06500d6019c78481090dfe3c740e7935b1f091bfe01f806500d6019c784810900d23d3c0698023031a065409386ff0e0a4e947bd48f3828201940358f71082e465c8638f870f9e10944798f7c9f0b00fc0ce812691e715542c2806900d601947a780671e12035436691831eca0b2c47981d31ef523ce032806b1f0e048c06a805b002e00942c286cd230616f47b288f301de483c235863f28aa12541458f851db23d6c251803f20dd431e863814100ca01ac0338f09232e1604796815f0212048c20b80c9233a133c235855709fa123476c803f21b7037c86d519d8282019403580671e12465c2c08f2d02be048c25e8417002e144c429857d0bf623ca8cdc69509f5465e2868513231f3ac44cb51878ab6136c27d51858b7e182a8c1c6792461124606484911daf3b5c267517b85960b3c7ab5177867a1fa28b7c5c10481441e13a91fea18f01ac0328f889e57108c21591e0837b10a48f841418282108c0de814100d6019c795902d08564784864832f02d2441c8bf5071859e4b22795c1410852418c2be841700d63cac8f886cd1e1f03242458f0f099d) (ReplayFast.packedGroup 6 0x50862af8137284154c618c9524aa5f163ca96c6a90492174aa95c137038954a64b4860eaa4f0b749e950858aba061c8425525830e0dda987c3c107ed38969878e24aa474e5c20a55218d3e4ae2a8fc2df135554462589510aa3b1b6c3bb551b89ca488aa8cc11b02b1545e2888e0caa2b040426851cf88a6473aa89c5f10d6150fea1f866aa68b0e140f493450d915446174866aaa1f0ba4332550d89ca1a6aa85c1751ee1523e175948eaa1349e429655078266541611f8334a93f12c4a4f5503896212b46bb5501a9de53fe02981c2a9fb0bac33254fb87da17223ebc79d0fad53e617582e9176d501e3219406a4e349c490554f785be0962a7ac5930b914bae32192eaa9e7190c2e654f183d20e9aa77c1bf038603cc05c54ed8d7a1aec72c54eb8b261a6aa74d4e90c5618b462d54e99c3a18e463c53cda79a1abaa73c2e7073d52060679480a8e7024c04c80c728e520be00a882ea9cb53341ba54e3812a0dda94bc101252d53862ae94dca9bf163c30854dd826e13f2a6dc37706f2025ca6654d9941e144463754d7812a025c1bc54d5951a144471f54d38a3a143c28c8a54a9a3533401a818306ed533ea6785170a3e3742a67ca590a2629daa66c325064e00d29cdc0952735532e2cc8224a993081c0e0526f86f2025c93754c7837e070c0798206a98b1af435d8e68a9871af435d8ceaa983151c2a08ccca97f11a424f54bd85de32da937d26f05ba0de2a5dc6a30d4a336aa5ac375213f427c34d54b38ffe49e490554af87de52b61df8462a9570c94a54c5990d3552962ff86b098c33184315862d0c4e318aa4fc4ad18a9322e645862d0c4e323aa4ed49d0c5618b4632549d991a18e471946b78be21adaa4bc4d509e9524626d84f4a90f10342f6548181ae49baa3ecce70a86333aa3dc31f06e951ae3bd8e318ee60e9a645ce8d0c663232630cc611c6218e46454b398a92151c59c4e83877e119a630c6310c663182640ce830c6618bc6404e839d0618dc6454b4f8a9215045a7511f8a92447aa34c637056951862a385411c213eae0a18faaa8b3167c34d545781ea02d2a2ad4551cba15145ae54558a8215245a954238fe64ce2a09c64526e91f4e2a08ab88f232c442a08b1288f71f4c3e887210f2211eaa08c4f528070f449c2447b871211ea9fcc54f09ba13d4a0683bf27df015c1fb53ed9b56152458e53df8a8e2d5a2f7c6430b2617bc2e2447b814611ec0d583d1024613ea9ecd3d9167a151c5ae53d98a96152471053b3a766151c2a48b36a7834f046bf854b16254f062a3854916194ee62a58abaa76738642a58b54a74f153c26e805900aa13ea36cc6d90d5d4e16314944711d94e061139212a6f718dc3bd52978abe4a5a9bbc7b10ee94dbe1159212a6c31e743f7535b8b121a8490953498b9a171c1f993eea68b1de4979453b8a761a6a99cc6a10d5d4cce02880bc93370f2c4cd530f8c524c3a712ce250c6e18d46304e25990218e4712530f8c5a18ac62e530d80a202da985c1e725614c06131839ea5fb18ac3148e18a5f718ac3148e28a5e303dc05b52ed8c5618a459b47fb8ff60b12975c5930bde171a971c63505694b4e1e28462a593135c90c52c7802a24f295cc6bb0b1618a494ad2450b5525be35d858b0c5225ba939c51314b549960f381e3151d450e8a18b14a4c7146428e8a5aa42b079c4ea51fb8ab60fc49f647cd8f9a1ec447651f1802a253a48ac0151229251e00a8946a3db1d8c1b851eb81fa020a8ecc02708d10f361e68468a39b0b748e6506fa0de1a04341861523ab25a4298506f8ffe457493c906ea39b0a440198468a38f076c08b818ca37f040426951bba7e206b28dbc5890c5e52328d7c7cb0fb2198a8d3c103061d468601a8327233b139c34d51979aa6512c6a75183a68e0e8a2e8c3fd0ba145fe3e187cd0c2945ce31794b0a2df1d941b8515d8d764fe28aad4170b5545363138e86a2930bbca0a514383ca292289ac01510c9447e0f381a6a227086c16d82909363079c6df49a19d1a18bc742499d933a189c31489a0933b267431789b092ff15644bf447d8a9611f2887c1d123a91d0e0e88742a20b0b449e046d781d21b5a7eec0ff1fb9049e25481268e4b0e0c39244838c82120a06fc06101bd06f621181bca1c7040c980427785a209da400c0eb10011f5602c87d4814f077405344a18abe128286dc2d925f922d631388b4a193045c9d350c78c864f623f6c0fb0fd926060ee85368e7b18e439e4047808e2602853c1dd2755427e30f9264a1270b6c90a508388ca118c26e83bf09f541be34785309ecf0b7406c4f419ece3d0413391729ecf098c1328f66a0c70b841d8505f84260962818c3d1284940b626e9424a03308ac31b942ca02f0b5c12f5015845618dc136942d0f6a1ce27f9c111003600c48a583f69fbb0ea41024fd3842609727dbc62f0b513e162ca863d0b8d3dc618c837688070ed42014f2b852a4cf2787c2dd0c42197a4ccc21113313c261bf8383161d3c1e7838f090c6218bc7124f099e0e3a0c31a8e309e0f189c31586291c4d3bce2aa84f6824f108409347cf9de61f3c7c54ef388463bca770cf311dba3c343fa8ef49daf18bc2d8895b848e199229bc11f0a6d23ce10682d304951fee07893b28fab0aac2e08795842a09023a2c1dd28451c962a292948e031a6c1e086ff8b3e))) (q (ReplayFast.packedGroup 6 0x12a422283d1107e512409e82e488030bc42eb898b08ae01ac03490ff0bda57844cb42f188ae005449e85f9132e20fc28b905b12d50b96170822704c6439209ec9950c5e1a9435787f70db6198c33282f10fe21f2c00a84570b9e2054252813d076a10043c287970cb212d44c8846d2aed04f617282f10d4a1abc3f787530fe21ed431794490b5208a411682630d22163409e83488baf115c2eb85f3258d175e7f284568b23164c03580692b25115e8c78995131e035432f86a1002a1abc49e87f70db6115c49082ef0cca189431986310c5e231c4ab898b07ce16549df445781aa197c4c786a1132a1abc3fb87bf0fe2577c82485d30b12262c31e87ef0ea6239c348834506921644347868d0bae1e843f980150d3a183441f88e7028625ac366853f0ad225ec296852b02ea129c7b883ff120a1e0c1b4878d0fca18c422b55e18b36264400a893d0d2a0324035806700ca45944b5929d0d4613449c283d10885577e1ae8358abbb0fa43dd55bd8bd6567a88fc387223d44160e89104ab1f02ccac7487b8aae21eaabbc6292aed0e463148390a39b18848e648ed8c5223b29fac64927e9513632595bca83b153ca0e53b78066513209ec05f0279232e35d88ca8a531af4294475180be1d428b6c1cd276d126e02f916c8933126c3658498a987109c01e8078a8db1ccc3738077000a09329bdc04b2519452634f937a9a0f1a7ca364cfd85fe0be406c4ceb8a861f925cacb952bbe334e2aa8584972b288c5ca8cd3097233142b295ec972b15945ca40498092020a5cacce1144633ac5ca95dc99d757846704b958986341c31884a925321ad4a528cfd172a1a7c32f856319d6530c2a195eb2bca4522af6c51519c150fea1f86aeabc70bbc91255dfabc6577c68455e38d6a578caf5c363196557a616e956106f204740c655e38aca33842b18ceb09ae578c68381e12bd22bbc1c38545172a0bbc1d387730f4214b40ba81791ee23282af4c5550d9a1894af18d070d62155409b8b951de613f4177869907a216f44ad833519fa579e11385b0abcb0dfca938ca0abc7159467095df1a1249d4af0ccc50a2a288aaefc5652bbe33820fcc1f90d5d577e28b8a22abbb145c68455db875a514e16c9452abb307f41d855d7abae3a343188e32abaf189c3158e34abab0b1416182f90521574e0268084a993025404994c8aba3024c04c849eab9f025404c853cab9b05448b255cb82a2103c28555c986424672ae3c38b073d57162cb83e30b89570e0b5815f1e015706ae085190a3a20c2ae0c8410a3e24faadfc5170a3e24e28e4c1fb23914b361fa92ccab7b166411a85c6ab7707540c955b98646064a17dc2c3058a0bec14855b5930213da7f4c23f1fd107060e281c1025a56d2a6cc31728650a9e13a82a6a073536463e5033a0663c9c81c8eecab6f0f8c26f84faab6b025401a54c9818e033ca6455ad813256b2ad9c0c701a20c1a146c2d50519138e271869aab63076c0ab55af86320ccaab9ce3f2ae63942ad6c3bf006956ae1e58460aa3756a48ce951aa9cf0e14a7355a9862e1a6aad3c36b13bd06162a984eb030a118c29e4fe9a44656747f454d386421a6a8acd59d0d353fa609683329e970ef4ace4f399e963ce47f49158a99f534ca6755a582361a6aad1c12d0069567618d831d00694b361f1959c86430c84ad14f5f80a64b327a5cf4b1ebd568e1918034ab430054448559f85be096aacec1372b315646ac894c6ab370cdc19a831706c9566646b8335063600d27a5c26904c63d2aacbc137066d56564ef851d174946367bb91c504ce467a097c55d240600d409784f688e702cc2394f5fa31a3fa47af55938be217b2ac8c1d9037d563e2af93acab1b0464285558b84221d0a75ecebd282925fe0fa80d9015625faac4c2d9061d061e1419589030e0de2ac4d3290b2a1904141862308c20efc9dfc23b0b9548fe9df923ea9c74dc4a715587ab0e312428f8a00ab0f144c28b89fcab0b4e3c28555839ad6329c0a18a3eab03005445d557d84e655f2abfd25b088555f62268614aaf707d42c25579877a1042abbc58b0c1d55d62618448aae7114c70654e3863204dc19a94e32a7e1564366864f09fa0fc424585852a4e090401281f4aae3193c366556f87a20ad2ab6c1fb0ab21612ab5c22b2a8152060c09480aa1354243ff5535aa6a0aa2ab4c3650661559e2ac86cca55f4abca25556583020ddaab1d44b1b71558616e8374aabf12fc06c555d8aba13daaadca8f0a2e39024b4c96924155566287851d14f1555e17e83b28a5f183c4b4852ea9671aec2a194b2aaab1a6c37fc59d0dfd554ea2c8034a92f0f44a4b55518d4a4dbaaa7c3df09f5553602c83f7006609029b7c58b0c524dbaaa5c50f0a3a29d2827c4e528651b6631b862919190a6e17586d8852f18dc34f82970ef61ffc95c87d90f52199414a8390852f0a5c3ec87b50f96413c14d83908f9b1f341c8554984e61842aa3c365066555161b2924aa7af1ef439f91f888f34f5c23c554384e64f4a8aac35f22a954fe943953eaa8318a4177895b209d54fe7b89531030215c2a9ec73b04e154ee3d8944aa2ab04dc19942a38aba524214bc58b0cca0a5c1519155072154e617594f1870a53c2640cc810c4e18b43148c82aa6f1aec92288ecaa6b1d2c3de531da63a19aaa99c2470cd552163f5858b2909) (q (ReplayFast.packedGroup 6 0x1a6c27b859f00ae04ba3a2c53f032a152c2a28a691506137427b874527891f4629f8841027a54fc4e7854b0a8a29a454184dd283a13dc1ef83f1299a04c438047cdac7a138c547869f108204f436587d10c7e19345498a05107e0f4424387cd146654fc4e783892a6e151454184dd09ee0f7c1f893c5299a044c38047cd8fa21934502863f152609d441f83d12c7a138c3e68a8e854f0e04153483f89c62a3c32a8a9524be2a5c3e8864d140a18fc54986cb2c7a473c52c89eb04560ba49b791690d461ef43da8a770e7e1f64204827100da20fc335525f8fa21934502863f1526195454a84e3151e1ac42fc89eb14b208ac17491690f7a1ed439f87d904e210ac32a8a952c7a19aa3e8d25f09ba2a0c34c84d514d219542718a8f108204f4b248139026e480c4e786591526193c22995770fa21e9c905817502f228cc140837aac931a6436584fd066a016490186590466193a92fc6cb108204f492f964907b60facace8701026213dab24c4e32c922a5c92f964f00b20fdc01894d90d9613dc02b83f7077a5614a67564f91ae138cb248a9724be1b2c420813d09ee533c02b870107ee0c5cb26c3bd2b09592692f86cb2c92015c27b564989c6497c94c83f707821b2c27b832b0d694d7600e935cac8f013c05e5643845627aab1ec4e3151e18a4ad4c6591525138e271963d1d7f164c32483ef0b89138ead48a9713d6195454a964314d218c4b1e9641140a5924b238a4706ca0c241c2831729d63afcb2594b10d46138c53b564b8a8613745415647ac9256a454b8655152a590c534863106ba591ab24d63d2c8204f442086552c864714aed8308ac8f2874a20889eac8b4b94951963b86360cc2ad4d4a514d2195454a8a59095e590c31885932c8a2a5c335963b2b515916b218a690caa2a5452c84af099658f48e886b306c6590418456438caa2a54b1e89eb05d22814b20c64b0476459ab1ec655152a164c2f985f12c7a2a5ab1fc4af0cd5571e18b8319143a28cc1bf95c6ac7b2964b1d95eb14d218c425786632b531f6c3f9889f2b522872af5c55b07de13d28e7d63b09e9138e32a8a9505de2a5c2c9839b2bd6192c31e864906122a4c53483172a1a138c23391cf150557ae09e88410caa2a542c985c522ce016411386591526189c33287db0e7609ac12185ed2bd610241908a592c7653aaae4d5c900690d5e9ca833300aa04f442089090b3a167c01a815106ae57362f495ccabb7576c1d7563b882e136ca675533aa6616c28b1c1dd06ed2276124889ca04b458c8128f44a2c7458c133826522e9458e8b18269232903be07380eb01de3cba7aac2631ea90bceb0e826905e558e61ea813eac6f15342ac818ca90b1574a42562f901e1554a53c05709e93f0e26b94a68a7714ec1bd40a78c820a0c1bc83750d2e047405386228e5758bc3958fc2ac6b19242e656338aba13eab18c09705ba4eeab17c1a11f853ef60d081971f7958b616e8290ac571aa412485d6a5c347fc1c592e0a1b345e48e28263233d3f6e2ad84fc9f8f3f1c0ce81971fb53f1e7e381a121b141068208fa0a0a758ac7ca5051803e020a81fd03f03324142820d05303324102b15d0370332411a7e1cfd7032e3f0a395c19d21a91bc639586f0ac53099c7fb561d8076587281dc1712075589e0b881671e0158960b881671df551b6133946cac473c0421190baac4300b41fb561f84420a223a6c21b0bc2096a179c74d05e542060e69080ac3b09a403b561b8d9a122cb0cc67b2c2f040c267539fa73e0fda216c42d0dd9585635286a31975584e06584ceac23191c3228c5701463732b04c01b2c110dbe18a836eac1f4c649e9560d83ba062aae1c1df02b505ae0b595c31dd5582e706814319ad582601883f6a5df072c9778144a3a7083412650f58a0243d28ccd199067a474a040c0810b09581e5ab89d303d22c5ab02caeb157609245ab56038b2617c42e3560184360b6c12c55ff8096033491d55fda98e075c0df55b1822e56c2afdc0f9040d57e61e28414abef4cb4afac31706ba015419955f3abe607a40f389caabe7290c0f28b0ea6d7107c9b540a981be02a2af8c11102b157be16f825eabdb0c6434d55eb8b3a102c2f655e5826e4a4aaf0c1372819577e25783d50cc6091c17a5155862e4552ac9c46d0cc5521690184f4a797139c28553bf86ba4a4a97bc545258f0e0c3bd51af86ba4e5222bc58b0f721f1422b85aa8e370c542a4838327960e2c38d92d506dd463e8d7860e8ec70164ad6452d8ec614b287fc69f2909439674290498c6a38ca4cbc6450c9a0c224cac50304411bde02e86f693234a6c12e498f812e024c15e88829317178c9c9497b894a1404791496b812e0b6c06c4957894e0eec1ff416b82d60594813493d81ce01ea3ddc3e90c961eea490c30f1e710e561698394920b151c3bd48e782f24bda463c0d50c82191c32f489d862a0d1241fc4a90885205620e91f28f1b0fa4a03415f82c2057c7984783a8561752172c1e3211504f644e813d05ca265c00a92751279175e18a838b0689163631487b50f9650b422bc391044e09cc15f42e585ca263c35086af0fee1efc09e806900ce194c4c8858f0ba64124200c31706b50bc60a190ac85cb195409ec2f1027a1ac44cb413d8802239c00a893d05e226542eb898b0c5e01ac03286a50d5e1fdc36d86650cc6) (ReplayFast.packedGroup 6 0x1e144ab84ff0e9a072c0e48f8d2b623e3a3a6c2c900c6024425180ed0de61e4c07684a326d6511421ec43d2ba50b2616382c905963e5c3a68f94acdf0a547cb566d81f20d2c763841f04d200ecb30415d82ba3e32b35c213043a0cd2b34d6651f2a0b2c07c92331f3e4cac0438f93087e08341318fa512f61e24956824b2ccf0cf47ce566585be178412d801d2479598e21f8086a64b13fc2808f8d03ae4c92b30c0e900f552b61a88f9aa58b4b147d3447f88fe52b2b2fcf912cbb07347ce53119f1a1a2c988565ba8ce3e5ab2cc2691f25595e1ce8f9cacab108c76352ff822e4bfab29d0c925ff3e3c0e88f9c82f7267c97f817aaca317cc3259160a11f10bc36840ab81560712474c64511d1351e35d8d468e574ce49b0964e88771cac21d45038a064a6a793cf2702d2423ab27c5890ba9407e0b4816f02e2407a96cc0e525b1121624286cc9dd33ba40b18efe9f5b3eb414e82951f653eb67d682992135351e35e86bf1a8d41ceb27907308e23e92b27c47708da3e8ab25c165029556f6ade85eb00661052b24c1cb0a02052ab1cd46728ca0b0ab14d2c1093600441ff5179a2f2467c1328f769dbb401cb148edc9dc30774299818e8feb58f44d78ee12c72099c3fa5639ac723fdab21d6492c85401684a9005225d5926b2481e903ca2ac2b24cbb703c62aeab21c9eb13c2079c4de563da0d63bd413390608feb401c3fa90beac731fd485655c7823a062a024c0fd009152ce1c3837f15ed46b631a8c469fff0e141c38aca9f7f108420c8f8292fb0134041492981f6021a48fc62b296524660f3872490d321a445c490d84ea46b247dc6bf0d762432439c38104ea0bac97048718c92571a0d3c8050e3e069a434c8631252247c48c88fb038309d404c8093012e02540518fff1f7e114c0bc890c80430084049802d003200ac29f927d12fa070443885430a8221a43af887292fb15242a28f1b0ebe25f2ae3c55b07de5742a94c3e9292125662aa93fc92071af435f890292ab54a44ac854112a954a62a1854712f9460e1bf9182a8870d741aa51418126025c99b50d388a618aca94852aa19b1904228496f8d3e25ba860c633288541168a08165218140d68258fd5033a434a050c0a120693f3e7e790cd033a4112820c54907061afc0f3946a9f9306747e84f35a9ae0912769cfc920813b3e7698f351d9e0a5476a4f3585320a7479b4ed39da63cd41528f56a69319249a455a98c9217128cdc55b07de466c9fa558d8d7618ac2a5877aaa6f00c4274960d27895376a6e8d410a922bf2a6ec5450a822bfa3c8c7910a9215146cc54dba9b60a04a7254db806a0624a6d5367812e02649b344838506120ca24c2c31cb303d405b42358b3208d49fa4b4f969e2d642a28e58a883492cad78055239d4f361c485490ef54f0e92e83b2a7033f8c04e52f78c5e5122974c6dd0f8d4ae60228a90a50b4ba499c40f1888e1124078848d891a4f0a92fc5892919475e07494c2a3ab18a4a9b41f98d4a07e2347c7530ffd131e263867e81e303dc07884488c2714bc22986130d1e4752297c62b08a6150c29751cf85060a1c12048b5a33e431419e91d68f9b163c9e6474586c6576a1b9c373214e52d230ad5931169138e1c586bf06fe4892054c2e108ad01163a28a1d13d61f3432a8a952c7a138c547869f0152136c0228a97113e18543f88a0527323b343e589cf15061af497b8a3306324f4c141869b04e62a4c420c5870c2120feac6958481531d1450e8655152a138c54789eb2c7a29dc41f8a0504560ba430a8a972532296405487390fb209c4215866a8153138c547963d0caa2a544f58745143a20fc5028615152e4a6452c87cd0f6a58e4054461585d208ac44f87f10f6a185241fc745143a1f34b1e84e3151e1a7c0228a97113e1b343f88ecd273214fc2ad87a11506273c53486bd09ae4bdc519852b014e114c54940458caa2a542718a8f13d61f34b1e869f25324e6452c89cf008a291c17783870d9a3b3429f855b150629a435e84af282901161b180448e8b138c54789eb008a58f434f8841027a1d14113822b140a0d7c1ae83172b362a5c41f8a770d461abc3f888d7027204dc9db8035139e516412a84dd1ee62a0c14086bd25ee28ca41fc0450e8a0d741af82272b36210409e83171212235c09c86fe8fa3166c48447458caa2a542718a8f13d601141ae8a472a8256a230ac5ab0d0e0d5ea2086ae808b011435a8a96821f08ac8b440a9a6ea29a2022d5a90e8a138c547858b2c7a011450e8317272a089c90986a306ae29da022c615140a28cc3e884e3151e162c35d860d0caa2a543e6963d0d3e173c41f87b911da16ac113804506620cdc18d81230152291c36695d50a7e026c0dd86c9139e1c840d581790a9e2a0a054c3150d4a0e2c35787f10fde1fe43ae87e70ea61de48ff836f0772175cae382c90422043c17780a8907f1a943fb86ae8fa31f343a28a3307064e644e747458e8a1a943518a1d14ee0c7c1ab474589c62a3c2c5963d2702492a30ac61507120e044e7953f146518562718a8f0d3e1854b2192b88c2b185429f83d1283a13f45418545026e273a30ac4e3151e58f434f953709c62a3c47687b30f5214fc2c5963d0fa228cc13a8615089a1d144e791cf107e53728e7c699250920fe29f8841027a20fcb2584db14d20f94a67483f8782))))) (q (q (q (ReplayFast.packedGroup 6 0x3e5c108836b221e441413b869b0e8605fc1c4833f0676161c31685288e670184306869b0c3e1cca3a7c0610c1a1884399d58b1f2d130617b8fa1094a3e9426084a71f45130691c84c10ca6118a17bc5090829031687181171f1e07448288f9500c2023408d8119058e031417b84a509463e847d185090bca57e217bc0310232046c08b8f8f03a2023416390511f2a018487180c50052008c07380d90e9e1ccc0178fa506964c9c07e8f911f323b1c1ce826705ee198491a8fa1094e3e8c91c85cf20e23e5c3109072a473197c30ec61d0d3548d62f2967b081d438e011802901ce036c06c507386ee0a42828d4ad005e0962795c14d24a2255a163d66b058e3c8e01795a68bcf179c34d47df8bb23e9a3b4c0e702ad0e5e7c881cb0672036c0638f9905be039c0368165020a3e7494f839d072e3e9c3b485e10dca5174b42478bacfa519a008c1d300be03a40b2878b12fa1b8437287810e0a592c0a284ff002256f47d084a50fbe0b442e7965a92fb03a4a1d478b83a6001c001803b028a3e4c38794650f16173c3ef85eb1f4107ae7ce81cd1f2203fc7ce81d31f1a07447c78117039a3e44073965307520d3c0ab820706ea15840c940df8dc610cc21c8f9d1f423e7c16983b512fa3e5c10880df020e0b644be8f971f3a19f437387270dc21d04073930321c648c41cd82931f224bd413b8171039a0d9c7c7967503d525f616a9690927b099c49e497b813212a407382d901f6110a4b9c78b1f3e03a4073897d1f4212944bd8f2326d63e3427f846b12e60c8e0ab95c3064656924becfa70af2078407484370bbe4e4c7638f9f02e2530c37387272cbe595c0f844b581d212a47d19073094612d23f6c0e705b203ec00c87ed1f4d021e21f8103010d24c616c80d88f27098c9628f928edf03940b88078896f173c25b8f9505ae405c187830b2c72192c30183611f3512de25b8ec70b9e1294074806301ce0b6432f860d1f3a15ac98c80d91f2e025410887431f1d15ae16980671f1a074c19e8f9b21b641b47c8839b02ca0e5c3b4876b0e1248d406244b781ce48cc7c8808381060b6407d449b89360ffa10ec0fd010d076e0ed801f1f4e48e4075c01f0fda3e649198f9101d60f147d18091077a3e7c7d2849920e6128c2bc8425096a24c43c996731f39077eb328f9483b71b447d340eda466059c7c840e783b63b1c076841701ce3e94065897d084a3e7a0edc0ed01ce10ac7d241c7a9863e7a076c21d1f2a039c7d280ed1f3a077c7c6833d03b23e440ee94390ede3e842518fa3078a03a42bc8167274a4bbc3878f2b0f32198425b846b25a64964328856b082903b67ce80e71f4a03a40ed80ed1f22071c97c4f2b8196035c1cd839d061e3e620e3c21d1f2a01840738fa501d23cac0e382d325961cc419e8251001e059c3a84f2b811a5a4a076c0e71f4a03a410e8f95038e48cc0eb81d51d8e3e347c794391f3a0234169833d2d0e1d42074c0e901da3caa0edc5cf0ede3e840ed8ec72cf21dbc7d080cb20a2103a0edc1db043a59ae7ca964985a63e720edc5cf0ede3e840ed8f9f27263e9a0edd68701ce3e9410e8f9500c2071c01e94c32cd61b8412487050de602340048f8f028a076c7c647fd807a3e7a3b7d2f901ce3e94252821d1f2a14043b78f91246607547638f8f1f3a03a43fe476f8a02039c7d2841f0af2059cb24870f0ede148a073c0e71f4d59260b3821d1f2a599cb2440e781ce3b1c21f80cb010d039e7ce80e725f3077c7c640e7ad0e08747ca80e725f25a4e0ee8f8e81cf08747ca833d05a63e9c0e380d70e1a1db495680e704ce3e64981839b072d039e10e8f95067a3e9c0e380d722ae23cc95480e71f263e5c7cc96918556438ab47c67509a55a2e1bf92e0acd75a1c10e8f9500c2071c953808d1f1e076cb35568984420a42b35d3111f394da607580e71e573e449198ec6843b0874a56966a843b5a24065801d247608747638f8d02ca3caa10ec21304363e5c10e968b1f2207547c7837d1f3a0dac9b4968d9f2e3e4c7cc82bd052a2dc2b45d68b2cfa032c06b825b003a48eab45c0d71d8e59f4a2e968aad13035cad3d67d04b5100e2018f9e9e573e7476382132d16086c7cb821d1e563e440ea8f8f06fa569a795c21b1f2e3b1c109968b1f2600ec07280770dd21b547959688a6d34da47d3568b9f2609a4b44cfa726d23e62b43c68b02e2075c7c8566b81ae59ac12c53698196035c33985e126fa197ca339368ad0b58747c95669ac02023c7cb56658bc63e9a992c5011f194a7e1668f9902064c5291ac009028948ce7d396851f4248cc7cc90db1f3548ce91984a51f4a10fc3389234a46703e49198f9f2cca3e5416493251e4659a43c48f8d255a4a7c19c932b2d0e3e4ab42c4372d095a1e106824b04c63e6c7cc90db1f4d5a1607c8086ad070dac0bf499f867a0944385899ead03201c7d351d384ca474a959d2b32c9559fe0b281551f1959f62f08fa6acf750d47d25679886e3e9a041c0190132031c7d18fa7010610fc7d284370e9a3e8207dc06501f60362b3bc3672ceb06540c55673839a0b3437954459f1e0d9c0c542d1811e0b44965543588663e9a3cbc3c128691d3620f80ed00c6128c04887971f320b243a6965d25951e5e9d494451f3e03ec07684a32476006c9b587970f0a255c4bd84ff1f1a59c60ef81568e9b) (ReplayFast.packedGroup 6 0x4b6c31981f1071215d4a4a40c5a6d2134c2b98f9d039a03120a3c0e702323e5413387931d8d0396073923302023b1c07282671f2a046616f85e112bd039608093690ce204640a48f970dc21d040a38f9505be03920a4d2331d8e0404338808b01ce037c03e807b0d1600f40ab8f9f0872203c26940df8852108c7cf80df1f41051e04592bd25520ce49a096671f1904669198ec7020219c4073809705ba58c4997806b002a3e347d0868b0a0201f498f89571f463c3c31085cf08fe100a072c0e700d217844b5945d0cbe3e5c7c9860d041d037e1de908e810f3e9c338810305b2046404384cf022e040c86140878bc23e540438ec70b9e105c21c8f9f007a3e6c86d8f911f3a03943b782d30dc2037c95e91d31f25046616c81031f4e19c407393b112be3e547cd90db1f223e7418581cd05a619043668117082e10fc21c8ec71f3e03940b8803d00f2037c7c982c304ca4c640339310822f133c2ab84d2818b0e740f840bf9f223b1c0b280c5022e3e6433a8f9d00d63e842538fa3017e030c0348f9501aa032419e872d1f260c2c15b86cd2456120426840c58232039c12680c4823300b404c8fa31f4e129c7d085df0866103a08bc069022d03167c88ec71f32046407380d9018a3e541cb8f9d073a3b1c08c8165017e030c82f8fa71f26178417991fd2cdd046616f81179f2a03168bb8f9c811700c40a38fa1022e3e3c08e811f0116129c7d185390c3a11a2045c1171f1e03147c682c7020e008c01480e703b6077c08c80d902923e941a5933101fa3e447cc8ec702ca022a0a4c17f02923e420bfc1471f42107c0bf92331d8e03147c682c700be076c0ef90e30232071c37e417f82fe3e54011802902923e4491994531d8e099c7cc414983be046487181db018a3e341638107039605220efc1df03b605fc7ca80c51f1a0b1c08382dd1f3a3e5c0e9833d2641077e9b482d91f31076e0a38fa1018a4c920bfc2df1e45046608b8f8f006200bc04780911f2e04647d1414982ce4b0208cc621052206242344117822e04647ca80c51f1a073c04681471f420b1c08380230052039c16c90e301b203ec07f81031d8e3e447d28165094a599c3a84117818a3e3408c8f952cce3e647ce811726d204647ca8149028e3e840628f8d004600a407384a501b23e9407e834b1d8e45dc7c84117a6d204647ca80c51f1a073c0a38fa1058e041c01882dd1f3a3e5c19e836b022e05240bf84a70a4a3e8c32d8468823300bcb3e811926d20f5c7cc4119acfa076c01781190291076e0a38fa1018a3e340118029005e039c2528fa505be4eec993826101b203f41cb8ec68293051c7d080c51f1a02340e78107058e140496b4147829203147c681472cce3e520a3d6650062103cb3d80c51f1a051c0e3c1d31f39051e0188415018a071c763868b01d213fc7c68107028e493c37394c31f3e423c7d341c780620cfa076c0ed1f19052600d81c703b63e940a491eb1d8d052613d8f9926d200c40e3840f0b9e103406282c70d160524927946d03bd09ee0ed8fa5004600a4073824d820624c20edc031038e103c2e7840d018a0b1c07481db1d8e09ec0a4868b08563e64386924f049a4ab43738f9500f20014128427b8062071c20680c5058e0524386924f0d164ab421586e707760bdc7ca41c7818a09ec92786e706763b1c0e38f95049a3e64a1a8fa50d160eee9b494c31f3e09de4c58fa6849b00bc16b8276838f0cec763827b249e1b9c38692ad082e0b1c17b81c71f3202fc126433b84f61c3c3cc8417246610d42188f911f4a3e7c2bc84b512e61fb47cc41c7818a3e9c219842f0d16071c7d242f784ce24f4002824a84f709ec7ce4149818a3e3408384ff0d16052213dc0c51f1a041c0e9814501db03b43458ec6849b03147c6805f058e041c018827b05ae0b547ca8f9d1f2e074c047824d259603a47d29435081a103c27f85cf13061c2c4cc427b818a3e3416381070062008c01480e701b203ec06d80ff1d8e3e440b281cb028a1d44927808d00021b9c7c78079023a047c19d42778bd6096a126c7090e6205349a9899882330ce412e41178e321db43a387150e62084419e827704960b9c9a740c5806214a406282f71f41031606282df1f2a0b747cb82110036033416c8f990df63e9c08b8f8f1f3a0dac08c837d25fe046c083802f2d1a09340bf87190e8e09dc1499358849b006c06280cd05be3e5416c8f990df60b747cb84c104220b1c126923b1d8e01849b492ff022e3e3c046852504f61b8c37a84a7094a0fec7d18fa5127a48a43fe427b8a4a031416c8119022e0b741be8f8f1f3a3e5c1b5801b019a3e6416f8f950df65a3410882c71f4e48ec7638031005e4b3c3bf827704f60a4c306824108d2169c2e08fa31f3e0eec229841d007a0f6237dc26724763b1a260c0c505be3e5403081171f1e3e7416e8f9706d6084416c8f9926d24bfc04682c7020e00c43978731259e1c4c965827b02fe129c30684c08a53046c08c87de898314942348fa2867f59e4207433b882e5a02062cf9d023604643ef80290046039c06c80c50e2e438c08b8f8f03a241447ca811b0232041c018802f09820cec7d1874f20e611a47cb85252d050cee01890e3022e3e3c04682c703a241447ca80610232046c014802301ce036426086fb0e8e03143b58717020e00bc748873320e6)) (q (ReplayFast.packedGroup 6 0x3b1c02e800501b6000437986e100163e7c066808b01ce4a9cb3f8f9120be01f47c9400b801a3b1c01e8076800300247ce80131f1a001406680c90116023c048800100163e5c7d180791f2608543b18f9f010601dc37092bd010e417c7ca4087867a092a041c005019a0034763826704b23e5203bc00501b60034763808b01ce020c03b834b03b501e600480131f1a3e740068ec704d201e47ca833d110d01e6b3480099f3a002403c8f9480fb021c002407980f2023c3c58f9680f30ce40098f8d03a6001406d80cd001a3b1c02e86f325961b8439187850e12037c03c807d1f323e7c04182691f4e3e4c4dd945d1f42173c0bf40df80263e340e9800501b60034763805d0116039c7d2834b02063e447cc924d073a45b47c7967725b101f60098f8d03a60034763805d000a036c37986e10192031c04584a900f23e640828f9b069a01f47c98087acda09dc7d0407d84261e5a03cc005001a3b1c07f821c80130ce40098f8d1f3a074c00280db001a3b1c02e807d22ae1cb41338f931f4e3e640818fa50007002437992cb0ea21b843988003001e530c03c82511f3e10842e793931f41002600281031f4a004c7c680db001a3b1c04780091f2e05143ea924f1f3e1b9ca61407d81da004e06f8f9500fa021c002801301fe3e4406d800d1d8e017407282651f263e740e682d30de6023c7cb945102320e6c074407d800a004c0818fa503de129403e411981be3e540068ec701ca09947c98fa700260aac339830881cb037c7ca80e50672021c3b38005002603fc7c8811906ce3e740e682d30731046606f8f95010e4af4072833925523e5c00994511f2623cc7ce40e981be3e540728339010e1d9c002801301fe3e441b38f9d039a0e52072c08b271d021e3cd8005002603fc7c881031f4a07bc27f800d1d8e10ac0b885790a45004e0f7801300fb14247d04013810e07bc27f807d0dc21e0413d8f9901be3e54165800d1d8e001413392bd01163e9408284a507fe004c1258339268101f60068ec71f32037c7ca826703de001406d80c9018e022c282842301ca01ec7c9803d00fa490c3cb8f9e81bf022c07394ad02a9020e01e84272cc101f604580e702aa0d3c7cd4005810604647ca82cb26d200347638267000a001e06f8f9c800b00147d0808b01ce14240ab400581d2020c08c8f9505960034763826726d2039c21084a5000e3e5c04b82dd01b2019c7c681c71022017437992cb0dee1bf43708731000a01f40a1824a800f001c7ce415d8a660632003c1191f2a084404784a5001a3b1c21080830596099c9b4805d0116039c00392cb0dfa1cc427f815d0495001e252800d1d8e108404181191f2a0b2c133808b01ce074c7c681eb04961cdc95e86e1127a001c0ab84ff257507ae0e982c6828f0ca43cb40e9810e3e92041c00d1d8e3e647d3826101063e5416b85e3028d020e0438fa51f32098403580e70106128c7d182d92585020e0f581f11f2e0b3c047800d1d8e3e6c0438fa501d23e64130806b01063e9c02e80e725961cc44cc833905b203ac06c82f3a9ae027a0f5c1f11f3607ac7cc41f19f3207c4130c08704c10b262678117246d09ee006965484c33e8404180e71f4a09847d1827b1f2e025c98c93151f2a019c7c6800d1d8e071cb2486d684f73e84041800d1d8e3e941308fa3260e1e2495681191f2a0b3c4cc827b0dae0b1e19c96531f1904667d380e7023109867d28261058d057619c833d02b90b1e0738099262a3e547d084a501d23e9c0068ec700ba0b6406c856b1f3909ee252800d1d8e03a402e82731f363e740f5833d05a21cc44cc42618ce63e9a10ec0111f21083e210966081073e9c04180ea83b759fc7c840eb8ce65622041cfa70ce63e9c9be80831f2a173c7d3800d1d8e017407382f9010e3e9407480eb03b63e84035842f1f3e00f40f88f97059e084406c8095005a02647c784151f46142425183b707a63e320f8c06b01ce4c620edc0871f4a12dc7d340eb85f2021c7d28fa701d612dc7d040eb8b9e039c03580d9005a103a041c5cf01ce0b5c4af400d9f4e077c0068fa1086e03ac368400d83e23e6416481df1f4a03a49198f9101063e3425281cb02ce107c28081db001a58a20edc167083e076a0f8c9292752077c7d292331f2210dc7d0874d12f63e8a041c0831f4a077e21f821c810748cc7c8965d24663e4407381df01063e620f7c08b0ed1077e04580e703be3e847cd8437078605540428507069e007c40341df83be10f47cf41df876a10649198f91094a0b24074857900c648cc7c8808b01ce055c0aa84ff06723e741ff839d0f0e1e14393876b259607bc7e2808d032a51120edc1cb0a02126a0bfc4a508324d420a3c14701ce257a0a4c0e702920b5c0a3895e82933e640a4841509fe14242818f8d0d160eec370870504ba0ce40e3814a829300ccacf4147a02e03fc7c881031f4a00467cd833906a23e340088f9c81cb00ec06d876f00f63e4413480ff1f31037e7c681d3262103162ca85ca810f031407e8ec7010e3e647d38f9b01ca051c7ca82671f224da42548e911d26037c0b8807d0dce1ba439386d50292278a0a3c0cd0bc2097c1a883971f1903167d380871f32051cb318ec701ca3e449b4867109523a44749817101be01f437386e90e4e1b54062814988723e7c01e8f9d02e2073499e8801073a) (q (ReplayFast.packedGroup 6 0x1b0e009869f189e1654196869a867f22ec45e869f189e004c31085950d861a6c34f8c4f002618f445d88bd0d3a315c19f8c4706320c7461292232b8a56dc2fd854f0aaa15746258c4d09962b2c0bc949f1d451b0e31e80870d991a0e34f8c4f002618f445e88bb02721a0c196959d07c60312341c8bb117a1a7c62780130c421a062ca869a8c4318f434c84df09c2488c06284f10669004e45d88bd0d3e313c19f8c470d861a0c3408c530c42312c345817500262b2c0bc8f711849004e3108c4b0d021a0c36188bb117a1a7c627833f188e314c34581750aba04dc00981db29dd18862a7869f189e188443a8c548c431a7c627869d18ae1884a898c508d17114c34546218cc21a7462b88bb117a1a7c627833f188e1b0c3408563189a132ca4f824b0fb62dd43db952d182a0d7c76040138c42004c62546218d3e1884627401398a622ec45e869f189e0cfc62386c30d061a0422980130d1725a43074013917622f434f8c4f067e3dc461281791596004c09b95b709f6488c966462189ba14f4a5784f4867f156c19f83ef027204c49f593f52446137c27a461d82f20dba308c22726b515ae35a83630ad630da2bac1e70d7a1b2439083bb223e542c612456b96ea15d462386350c221a7c2b5868d0b121b243f58c510ef21b6c93b8c5505de19ac1d384a9293e07846698c4c8ad715d43088c470c6a1a7c26d88bd117615ac62586bd0fd61ee42d483d127fe0d7c098813906565614aaa85eba72e103a2b5c5eb0c22311c31a856b2839184662385470a8631342b08c4a8bd7169c36585e1a7ee524402b939e8ad70f442b54575a50e3ffa2b5c69f05ea1ee43f586bd1d9a312a29cc3172a350d1694183448a67079c98e4529a82a1dec2bc8e308a4718f406245098d7e0c543f345078fb61edca9645038b121a9c34944ed8ade4f8a260c5e12bdd12de25b8ac906fe2b1a25bc38507022bd225ac389070e30f2253c389070630d224dc06b1e95026e04d8fad21320a948574481a72e103223fc0cd26f111e607980ba88e71afc9634155abe215bc0aa443580aa01440e14205818e033c102443184ea01f2201c7e507ff1a342d443fb913a0f66974952c86db18443b0836c87af0c5ca6c955287a7191c76643c5a7d60f0e11d807687770e0c9f88724876f08ecacc43b5822606321d1c04f25e10e6608981d503190e5e0798395809e02da1a7d39708210d3612491a8869708ec043c6cb010e503c19a433f8ab60fbc8cd84fb046e08fc901433b89d613a491142f7871647fc36f83a285af12bc98e42d380660b4616e8288858f0b1c1688f2504ca448a168c26904c63c82163d11d1e3e099c88c429d8c8e23a213dc02f0036090213bc04b01090986a9a85aa84a34fac2e4424f8c820a0c161424b8962198a10ed6370d99083e322920c83e318a487f4149826605220f7c647060219fa0f5d4790b91076e34c950482530fc409441cd8b2617cca7d41c7abea46ba0bfc4091fbd052e18b91af06ba4efc1d683af06a601542764149847250120a2cc8f18fa12c463240038006401c7f582952001046670a86351cc103b618f95b881d303a4814816f1e0503a60b481631dd9039e06b825a81cb0c041d640df9d2a3a5c8dd40c38c8e193426740c18c5e162433182470b5102fe2a1862b08a611e47e1408fa0763c9a045c4db2bd5021e1f183f509e65662041c31d025a502203ec62729bd01e61f28fda80ef192c2e5407187a2579a01ec3852291004e00d812d29dd004609c93a72809003e11c813906690036064929702021d8c24e400b8c9a11ca004c69706a5001e19b804f0376156c05b400580ca04ba001c00323660a748ba4003854a0a648b54001800259ac0018f910002030c00280c7001a3b1c0738f9d059a4a7c7cc8fa50022002a001c001000a03fc7cc82cd1f390006009800501b600347638001000600f41a5800f000e3e52001c0091f320034763826700063e5201ec001001a0024002810500263e3400680be800700247cc800d1d8e000cb2c4009807a00040048fa100263e34002800d1d8e040c07f8fa51f22128c00781651f463e541e28f9d067a3e9c2ef84150aca15e450e403d800200247d080c100263e3400280db001a3b1c19c803d1f2a01c42518fa3078a01dc07f8f9102ca3e9c2ef908f082a3e7c27f92b3298501de0008339007a3e5406080131f1a001406d800d1d8e3e64133868b0e6901c60098f8d000a00347638fa50696040c7c887e91f3100f619c80091f4203040098f8d000a036c0068ec700063e4c0078fa50696040c7c88f9902ca58743708705029613fc98d8fa6801f00247d0800d1d8e17ac0a4400980263e34002800d094a3e941a580be8007084c00280cd2b4d00060098f8d000a036c0068ec700ba3e740e980011f32040c07f8fa51f2205940048f95067a1cb47d380031f2500260008f9900123e74005c00d1d8e4a8c7c9803b000a004c7c680ff1f2205940818fa503a6036c02e96011f2e0b44372897c800300240068ec7000209a413380831f26084c7ca4001800a036c0068ec700ba004c7c68f9d03a6000496587310e121bcc39186e10012002c7cf803d1f2a0cf48ab824f05ee021c06f85cf00e2003c10789831f4213fc9aa403d80120034763803d00763e4c1098005019a096201ec00900263e347ce81d3001a) (ReplayFast.packedGroup 6 0x426602b94fea12b1a7c8db508f8d963efa40ac38107062b72093c1271f1620548fa508189ae339283ac6970d32547c2f6507380b24e8a838c38107062b2a7dfc62305ba587a7c4c383248d049e0938fbf1f113046608838915bd415ea978fe18fae19927e7c55d09f901860308662916718c44594c7982f231e4124845321ed3eee2cc82130b8d22761c5889d28ea4ce20d0c8ed282e55da0ccce6f04ea3532050c1a10141065e0cb819d0332415a0cbc001032e3f820d0cfcf0342065c7dd506f8d320cd2153c74b054d1c3626b870c8a6b14d4ad5505f86ea064a828c54b2a41413689f90070332442a275c50b22ca1a64275504585de0bac555503b8aaa13f2815d20309f513aea8695c889d31a6c27584e9006940a66858dbf0716359a085c03f02150f2e1e594d89c631a547185001a382140485b4feb981e2e0c1758bc09fbf3f7caff945d0096084c03283172476031c90185e69fbf084ca7b4f4b8c623d2a7e2c6b524ee52449fb84db06be4e4c36f4fc383b216127dcc5430b1e434a7d8d3fb098655fa3e6c6bd0a8646da167c6252a9251ea13cc6a10f9908462a393b883a70ff476941d19aee2cb40f38dee839708441678278839307240e781cb03a6435a0e4cfb1039207448484fb1a10241d27d6c283266d26c64d88b3b0a92387a7b3c0971ecd11d606584d280c311d4236860e80bf017c03090ac9f4f371c2a58b26824b028c7dc410b8216067498941098212049495f4fa58206134a27fc4ff299e37c42888a629f470d74aed40e38aae12f433f849d01ea038a11ec64b0bfa08f4a2688a29f43447c2a493f084c30e1431b82e7045609820d3c387034d3e7ea678a811bb6146c72440e3893a038c24b46d98db232143168e848d17135c0bc868a9f3b18c43ff48eb8b1223aa7cdd5eb0d2a4fd27cccf8507ce18221a2c34507413e5e3ab962a9f2b079c7c9c1790eb53e460bc898a9f1f1a7c31784729f1b0e2c9c5962a9f0f262ca3b962a9f031a7c8ea4f7d83ba063a3adc38b0eb6262a7b6c69f1d253d561de840e9e9712c43354f27864200d42d189089e470064b104f19871607e2777ceef02d240aa787d01f02da17160b38ede847b08f42e24eed8d2e1a540a881209d8f34dc31a8d5a9d8318bc3188d349d77357c15a8d5a9d472c742a28da08a5b103c8b2423da7d608f42e6436f8a5a0dba74cc06b0892245274bc4db28493a5607981fe9d2715249854e9187164ac2718c1210dfd1cae350872a937735542a48b089363151c2a58b5a93330c3c15e498b87160dba4c1d05912fb057c84a497bab8e49b40c5497397b218bc5ee496b951e18a4549493d83d2078c57f492994d618bc53848f3ac1213ea3a6c74d1b4e2d640f18a9291d32a5452781e713ad221e73e89b116d920464e38b0b03d22c92400c6992d111ff6110962c8fdb583429e411d823a06423f4c4b1017d1f7e31994fc82ab04440aa47dd88b254da153c62d054d1f562a18fc28e8b535c3a247998d42593a3c9c2691ea91e2e0ec93908f13169ca71478782065a3a0edc13903b51e162ad954e872f06dc1cb4399835e0e623bfc63d26fd1dbe26d962e891b03dc246476d805a4eda23dc63908f51dae032937a8ed31af483742fb8c8e0bea14bc6bb052d1d9eaa594d4878f0ef41e384fa8ec7015494641b58aae16120aec1dd022606d40ae47618ec2108c20f841b1f011d863b08429084a3e1a3b0d1ef08563df23a8d0f923c11d3e97385b08e9b1d340f281e916311d3690a8a4c8e931a7c82047478d7e460a3a1c55b246d1d062f086b48e6f1a7ca0a47358c8e4e62399c38b0e1d1cc635583fd0b1209242ea472f8d3e1cb6177946a8e4f4b541b747258d522272244c4890d99131e32185fd098d1c8e20484428e33112c9aa84488e2f40649bb92f2849718c4125471584aa089216bc63105ad1c3e18a91b88e1b15140bc95088e171624a964709871218cc3f24705870e578a37ec3870fc91bee34f85890c6a491447546f789ba4e9c9af46f58be24132374d0451ed90aa61c480a30a961d2415446e78476566a372d4530cfd026e04d8fad1f611b8607f82068dbf142c08895848daf09240a183488d870a1c112456b8bf6190c2e3433f86be4e52009c01320ee30da009c1371ffe004c3128acb0d6a2dd419f856b18a915d62de86048ad727f40f182ef074e1f743bb433f86564a4409b89fd159604e409186430c8a18ec93b8c4f0ad63124af8833f261e507219fcc1502862dd46288249188e314c62580c508a63094a93846504be42a2009d427002503160bc838303c60e2c39293db06dd004e09b8acb189a152419f80c5189e048c0098ecd18961ad41b18c371ffe15d4a0991ac867f0cfc341c4ef0d990cfe5ba833f0d610f5e17791c4867f04dc47f80c5159604c409c88bd1176181437f869b07ae0c6418d832b2b3a309419f8ecd032243a478c826904ca442497290f0867f05d40bc8c4b0a9e14f422c93f8818b04c409c88bd11764fac2e583e309e24562009c6830dae30dc19f869f189e004c31e869d18ae22f445d86c3218e0314a029603010e315496683e3275e4fdc5ba8309189210441778ebb0a023a6236bc69d20ee315a361c69f189e08fc45e88bb046e480c34e8c5709f21704358433f8d3e313c009863d117a22ec310833f0d86031436ac4f30d99)))) (q (q (ReplayFast.packedGroup 6 0x123c4a582ef1e023d940b18eeb036e160476a8f690d9a4884021864b07ee3d8a415c0bf00ca16441838493002a06e4033882b091e252c17796271e4920ae24980bf01d200540dc806900ca21940f182c7065e215a2c8c307092602fc00a81b901a603242c882ef04ce252c879864710551646249816902de03a403388a7065e409a183c493017e06e406a80c900ce0194183958105ce589c2c888859e4a05a48464591910a02fc0dc80e92b020b9c06480d5060e034c032802503fe164419781b7114e3b3c145863d2acd229e24980bf02d2229603480672136222e13290a2910b02fc0dc958105ce032406a8307092600540338065002e0094120894104563cdc0b4909a8b23034c064859103fd19fe76781690135164633f855901aa566c2c8956710ea18f432f467f8ab217b42df86cc8bdb124c05f80e901aa032403480650cfe0c1c812832f2c7a17b406480d5017e19fc183888b002a06e417782e711763a64467467f8926035433f80bf01a61244442889111424164033806512f9228619780e8912301a403291211e62099489748858372124c0f4813d03c6221432395671d3244d233fc8850c8e124c05f8015037201a4032888b268619fc91689af03c6559c432488b892602fc0dc80d3019201a4032813d040e07a44d74885817e03a4034806501aa03241879025065e124c0dc888505de1ac44dc851720b625d2442c06501aa02fc064830f00d258f424985ed80ce01947b58161217d124e05f81b901aa03240348065002e00942f688431116124c4429025044e09043238641109e550442548859116189444285ed108620bc05f81b90c0217e4427884705de224440f889592b64062448c82f110a17e4463888b910a509c7584885a18603a22f6c0e9105e5294861440180d2019c200418b8d3213ea05fc0e9002a062c05f88a50bda430a440c517103517b62fc8890817f0054035806900ce019444285ed22ca02fc4408449105e145c49b4881817e01ac0338069110a22042f691650cb23f944ce801500ca12a44458895126e25c44b684470cc60f443ec87b511d9225603580650d46145c417884b1086500c223488b909e145c4ba40bf80d6019c03488850bda459432c86b1002a01944a7885312ee26d4223844907a212a4288813d0972258c2b180bf130d22160c588a49103062c00a88810caa1ac44a28847135a3a647f64881914a17dcad0418b914e22540c588ae90af019c032901f1df2058c771418bab423fe406980c90c02206c450858910ae22040c5922103fe21ec8584857915618bc06a80c9061e206c0dc806b00ce01941c289a320ce589c98e877309521ed422183d11f6d062ead0860101d2173c06a835f0cbe221406a80c9061e03a40dc80d30046005c32090b703fe215c05b8fad058a222c0c5832f07163f6285bc64127313fe644a8015114e22442ff88ae914f225435888ae912b0054448881b1ff241b435088ab0d5e1fe43bc87f10f96419c44a88810476192c15f827300fa229c1f48522912b225445050678372019c03282eb2c4e07b27fcc895002a3fe4448806b00ca111c2fe88a09ff32254ad083e911413a6603580652ae9225674c881b112a01ac03295a11156110c2618fed8a3a04f244ac58926721fc43da83d105ea56841f288949d33005444893390fe21ed42c48fb707a219842d386ad0b9e01ac0328603088d33ae3019024925b1af4675486f8a96150c437492b87a25072493d06f1de52496059864d0589248e3ba89218e7647e248bc06b00ce409c280906691c33a949a3488f8aca2382074c88f0d6a06e4035806501d2214c34e89170aaa416c41b86a3124240ec2218fb1283a12e4427883b10661abc31886bd0a861fcc37e88b7102d248635a80e910a6223c82d88370d460f441f483e5108620cc97188470cb24e144254917a0b6245a48ec37f1315245e35a80e910a604f42878836922b18d4a5848d98b12522a374c38b0dd103a606980c900ce0194074806700ca023a45bc1370a4e58ca447c06700ca223c047882e911f034c064806700ca20bc074c1ff026e03a2430c06b00d214048cc482baace07fa0dcc91510c2249448b892d0d4220ac46c86031256223c06a80c9061e06e403480651e7208ec45b863312370ba41ab491783721ad2430c86111b320ac0dc80d5019201a4032888f061e4632430c861105624ac0dc85f90be624b4491862f06b2236435292130b16196449348f980d2019479c4861905606e406a80c900d201941138921111d20ae4158655124920ae41588d903720d62415c653124e163c48a81b9019201a400b8025111e0224124952d0bfa03ac3368fed0f82248c2c68240837324540dc892b105649d4496482b905604f482d90c6905724540dc892b0caa249403284c31d3217f44918589216e24b4350806b08860f44a2382f5122d06e60dc888e8e9f189c33141b9905624540dc892d20b6246c35186af0fe2158c48e85550f6a1a741b28ff9062e23e43a781370d9a218431290d78a8a11ca3a7d03b12b20f44491862f0e9d20ae0dc905b027a431c49641b99d6206e42b2891a8373245494c892501aa1984064830f00d2019c032835f11b220ac0a182492146419419781b91df9431e287891aa18701a4033840106c942de48a84c300ca180474c4917841e245a857c55527f5) (q (ReplayFast.packedGroup 6 0xde40db44018d7a1aec6f181b70c3e4f4a121c2ed0ae21af435d8de30ca6379432c8de105c635b40db86850d1a123c1418c4b0fbe1f6c3db85d304860d5c34d850506b610021abc6bd06ae06da247c6bd0d76378c3298de50cb237841718d6d036e0dd41abc31f08010bb617694268337066c0f642ed8d7a0d5c1768de70d621af435d8de30c7a19643024401997a2f1c1acc6c10d1a0bbc7f0952c86af1af435d86531bc50bb635e86bb1bc60bb43298de485db1a1435e82e31ada1b041ab82ef178d0b8e00a81b70d761a1436086bd29ae0b8c2b185671bc60bb46f386530cb6379406c835703fa418a171c6bd05c60bb46f383079bba147452b42ed802a1d140db42e3802a06dc3a282ad8ad2087627f8f9e839f1aec6f686bb1bae144452f41cb8c7e49fa0dcc51d145506de35f86bd1a4a28ac0db8d270ad2144469141b78d7e1af42b18d2483371ddc36d87de827b56ec0e240c9870e1514a8440c387360e9c0f19425102101a635e921a80cb0f7c3ac405b802a04ccad140278222055a00ac05b002a0d8c35a80148047163c2e840178476192c4644015802e005445788810aca226200bc017002a3fb440d4017915e005600b91f100463fb400a80170802236c35280c900d201942aa86cd027a202480886410c9a009c06189410c16251c49993850b1600e411390251fe20ae40c5c46d08ee406a09ec625002a005c20088db0d4a560409e891b129504f600a86430c762504aa88946804720bc00bc017027a008c2878023002e04f42888852804744c4011905b106d05f60c58334829b04dc9f086992c65043609b93e10d3213da035c32f09f9009e01386410c9a118a011cfed002f008c00b80258c8e509a00bc5550046130c0358065004e005c01286cd283621d41208e990bee19e42d288f90886249c074c32b01ab13c434d402380b6008c1ae83590047008c41188f50a2e223a069c6bd2961019e7a0915f232209a47a8402380ce213c42985631076227c3f787530fee1efc3f887a10d4a159441b80230cb2212c31387d506ae20cc1748557246e207a011c565106e0ce4069806b00d2008c4238ffd2a5e54b442586910b120d24421863d0d9a08742ac8f7121ea205c0bc882680cf043406a80e901a6008c2aa86cd0b0a189425c8067284a40eca0e94910d3204dc4b3818d12ee21ac4a986bd0a860ddc35294b107062402033c4a900ce01941e8843907d205349fb832f112205c40b38f0c829b01a4032897712ea25b4352943f0f264bda086c0d500b60324035806503f616042bf844908860f442de905b12ee25b435286af2422053206ac6ab01d2016c06a80c90a2e26e42aa86cd0c4a043417083a906160abc2c286410c964f4c25489b5134a244434f858b0cd61f643da850911da05ee26a9030821b145c0a1806900ce04340bd832f055a22920bdc16f20ca099c48b410d80b61554366862500d2019c0328efd1d1e3c04124826305d226b477d88d31e1a17cc19782bb0c9a269481d940d23923b7c764896307a221bc0cd887c81d304340748565106e227c3f887b500d2019400b80250aaa05ec421817d1e72089c12091690d9a1904425417d909e18bc35280d50192019c170830b0d9a50fc320864d0572218442588331f6a11dc9c2417b80d601942aa83e90d9a509422386990b7e0cc2074c10d01aa0324035806900ca03a42aa86cd20b6227c3f887f70f6a1b6c0bd83e90c96111c18585bf1e7105ee4ba862500d601944b6814d07a2110c2548662829b23b409f89710c822302086c853226203a600b806700ca023c2aa86cd00d601a40128143214a3c0c2c0826504ce110c84e900107d20adc12040bf8d323bca046c54f2815016e24980bf01aa034c36a848f0922016c453826704d23cca02dc0d50daa02fc069848f092201a4033806500b63c0477e82631df5016e06a86d5017e034c24786e7092203240ff81b7035e06542c88493037201ac034806500b603a47a48f4f1e263b4479982ed05c602340e793350dd61bcc252858120f503a606a86d5017e034c24786e7092203240ff81b7035e0654035806501d2098c7b28f170a02043419e8f60821b04340e7806500d63d9405f8015029a05ec795870706ce3d04967871302fa14948ec91cd0c1a3b3c0e58f5681d3035436a80bf01a6123c373849101d203240ff81af0b220c1c2f681b900d6019479f8f371e22140417782ed05c60b9c04681cf021a22841b2833925ae12942c08f42914318042fc9567118e233a373c493017e0354069806700ca419445084910dce22ae1318ee4914305bc0b482652041123e36a849301d203540698067065e124424786e710af05bc0b490268dcf019c032907c891f124c01280e9017e17b4183832f20ca005c2c880d301921b540ff855903720bbc3738241091e215c4dc85f906be23c242bc0bf0926145c9fb90e68dcf02fc0dc82e705de17b42ff85fd0dce233a36ac49301d2019c03286d5065e3c3c42b46d58daa124c05f806900ce0194432c2c72c4e05c40b396251057098c77e46d58b220c1c857906c8b230c1c2f68493017e06e406a80d3019201ac0348065027a081c0f4885711420b1c836867926061b542214307a1a217b406a80d3060e4c0c2488cd2860f0c1c24980bf002a06e406980c900d6019c0328027002e164441581ff0ab2) (ReplayFast.packedGroup 6 0x2f143998b8886f306dc5158379173a078c3964f3795ee271c5598ae316420bbc1c5938b0e65205e6948b2714b6377c660868583c63e4a2c0c5810d0a1b063608e028d0b16040d78243043a136c795869f0c5e3ccc48c88170d0a34ba48cc5490a8a15a46ee48178c5e1a7c0db86fd0ef62014a5887b10ee61c7c3438fb707a213e4a0e8123018628ac52c891914ad030e28e881701853cce59789c70a3a2c92795cdf91c63498c6f446858d0a37c22c0c565135a158c0d7856512fe3cac2aa82431dbe1514317869f036e1dec3b985811e62298c7188c569e6318bc0db869f0ef61f64a5886a30fbe31222c0c69f246e1b342b186411dbe16046978ddb1b9a380448fc17909ae247a2c0c62f036e52c43518d231b8216046eb4dc38a8a152c6e14f2b8aca06bc793cb2f1e3f2c8428b89c69c63078c0f64dcb8a862c7a65ec60b228d24ce0f18e308d0b1a1482048f1964a271c7478b20908f2b8c2a48cbe905f2bdc2a48d268f132b8c2a28cbc86f32bdc2a28d2485730ae42a585491b890c460db877b0ee60e8491281d105de590a15ccb250a8e2c7a159c4fb02fa138426f8239046600d2121d4b3105e34320e2c243108e371a0d8d689058106be3c48dcb03620ec42ae81af038a54fc9c38585290212fc49941c58f12372c0d883b10aba1b3409b855d09fa07140298310836307eca9f41af8aba1b3491b81b111e254ac2ae81fb03ee07cc15981af12ce0de2159d3f70ae106c615c82b3076206c41bc44778aba503427b84e1027911c6b128f1e88df11c423b846f08da402223bd1db08ee402a788c65b0c9d11c680691e508e247726e5cdcb026e3c42789c56703253c46aae855d0d9a1374270813d092a3f3a09ec13d0385372e09b89af8aba503427b84fd09c2137c1fb8dcb00a604f24c0d1c92c66518c06680cb135d1e263c4953f130123c69fc90848f1326042ae88f10f1223ba787d39b01b207d4991883a91e3159c4c0855d128623bc78795610d320c9427a91fb07be23c2787c8c9107526962b289a49e0714746b748ef8aba04dc0868fcf1de601644774ee5826e56ba76fcde714ae145c6e74ed18aba0a8c9fb84db1d633d5436f4ea5989a30546248e8f13f926062ae81370d9a2604ada95909d3332e452981e90eb51c3e6938a59197e37441c5898b28ee1c3a67ecd291ae237a467e8cc11ba6296c747c38b03d238c67e0870e930304dc2ae8ef3021a3f3c26f805907ee12544c081c29b9742641fb4cfd9a520dfc6b84cd384ea5a2a4dcd5b12bf9123e2478d0d070a30924cec137133926d6191835a935f15749cd955d03ea14dc0df49ad9c0629844d2c5171bb1268e09b955d133b1a64aa349878aca25fe6e98a5b0a2e37e24bec56705fa576447a4977831a0ed413d940492eb0c649e98f71238e0634853837324ae00bc018869b014e17942d2497183fa1612193d0a7031a0c9ca5a483b8ab220ea05dc0f5017509862c480a304c125b6115901905ce4f5a00ac0152055259e00a8f6689d7005427544e9802a13a24b1c0151c61254e00a8f268ec700543b1423d802a08f2310c0150c41253e00a95da8dcb005437243b7802a0eda1a5c0150695094600a82508677005419d43c5802a0f1237fc0150dfd252e00a9554810f005404344ed802a13b23cbc0150f2d051e00a8146849b00541264931802a24c24a3c01529b5251600a94d2928300549f54937802a4682499c0152c1d245e00a948492230054b184901802a539247cc01519f923d600a93e291e30054a6848db802a56b2469c0151fd114e600a8538825f005409748cf802a5672464c0152abd231e00a95988643005419048c1802a25fa45dc0152aad22be00a93488e03005438048a3802a228a3b6c0150ed9229e00a93c683eb00540fa44c9802a1322452c01527790bf600a82fc914300549114899802a489a06cc01501b1224600a9208806b005401a488f802a480a3f0c7c12a591ebe3f087af0af52206ad79405056251ec1b2487d83ce07b2437c2ef1e9521ae18c916290c307842c2485385de213e1c381e3074d212e2d0950c908f18d43178dca90873ffc5858389186d20ee00a957a8f1348dc9c38788906f089ca9048338aa6506a417c37f07062c2a413c6372359208e31a86291b91207e2c486a7255d206e1cf87750eae0d7c52c870f197d205e1778bc89023191493f47278b121c9a3e1c5890d52243a3a2cdeb19863e545944727862a1aa49ab898a8e2718dc3148c52854f0a9c8b44707997a1bce1c58e928dd706dc5858ab30716578a27fc6a509fd1b9e0bc87268a530bbc29446d58c9a02cc16140a98db618bc05486648d832984348c51d1bdd1a161778bd08d03406411582e7054f0a9c3de45ed862a1a943e145d188a606822c8c0151f451606229854306fe25ba2bfc89f198113fe0db94b08357028c0d544a582f2050c83f4493870652c2247c38106fe30da200c6a129610d5e1bf9094848718c431a8df6836f090c0db940c839f0c3434d41b78486153c26e84f500ae06dc2b4856324fa073c1ab853d03120c34af64357802a153c26e84f524fa0efc22e94cd0d024fe2186c01526950bb626e869a85c712c406042438d7a1aec6f186531bca19646f0865b05da37741718d6d036e100412180cb03b20774247828306ae312c186956505d63a940f38b22891f))) (q (ReplayFast.packedGroup 6 0x271a035c06100d606943cf81af1bf235e46f883190d82136c34d8587296a15241c3869f0c8e3b349ba8de71b9a194c411881b1c011b066ed85111be106be0d2806b032a018440b81a51e0606940358061070e1b040d786eb0c8e18a431a93750ca6372240dc45322ba09cc1ba479f80d606943cf8df10a9235e46fc869f036e206c62b8637268a2f4240dc06b034a1e7c6f885491bf21a7c6978d79032a090c03081b71012153c2ad8de71b9a05e431a8fa10ffe048c96a898b1992194c18b8e01106e0cd23cfc06b032a0694030879f102f504c15c479f80d6065412181a500c21b043cf81af835e1bae34e81b70dd51e7e03088090ab61b0434e806b032a090c0d281b70ca6208c375c77b0fe24ce432a851d1bd51b0679581a580d601840d2854b102e01ac0d280610a96159410785171b8106964c385650aaa01ac0ca80611012210c0d2820f284e506c3608d792c22078c2b18e011b9a376c6f384d708a6542c3cf85308d8315942aa8809032a210c10788270dd506964c386c10ac601ac69781a50aca376c62b80611bce135c3c48e010e5a205e1078dcc8f13194c03046c18aca01ac0ca8843130e1b0437580608e5b25a44614693a2de1a4a375c69f036e1dec3f88517267219546ea46c1835e0182348c1f100c101ae03585d380c209fe79981f18aba04dc366953f0c8a26ba0e8c137133a3bca0d7c6530e2501ae2b2806b03a22cba035c061041e23ba030c06120ee01aa0d3c9430b223302035c1af00d6069c596854904fe37ba0d3c5d300d614fc0d381af0d9a07c415c863f1e6615242a28df11bda3774352938509ba0f4427a41f18ba607c4348856300d6151419c85652c2a14fc36681a71b8648dc31f8c4b1bc64dbc5e3469183e215940d78f1e8ba701ac03081af0b02174c2a48847127e16422e9c5810a8a174c2c885631275174e2b187888b03219c2c88ae284ff29844d28e0283e3254403085910c1607c40d78b2f1a5e06942b28ddb14c633240a1827e855f092487d93af215909fe2b385632b86063c84341f180c2254430585651bb6298c2c88cc9028606bc18c83770ac60abc5e890c912ee315c17480d701960c2c85f41a582f2158c6f3406b83e206940358e0283e306940f8406b929a01840db859100d652dc66341f1835e2cb45308e0300c20e241c18c551a5a0abc34841a5834a09fc03581b7034e1a7c3f587b903e2315c5e8822b203254846fe86591c0107c603581a70d3e06dc3ff806112a2164466487eb0db62f442948dfd0cba19643328e0105c254840f883b1044e09cc0ec88a7057914a63ce870a84ff018403581a7034a06dc34f87eb0f7252c434386a50b56089c8d79615142a159428e8cbe834b14a41c1838900c206bc2c08d2f12a2298c62b831927a616441578f71001e09fc140860b17a258046648df12192021444786eb03ca22d4802869b22c63f7445386ff1dba04c40d2963c8b0314a41c48061035e1604a6b831927a63dc42e9865d22c6429c1b980d90d36003c157859d128e25d22e9c06129ae16449e981a700d61b0435286af0fee1efc3758b7518a209242c485d28dd74f4c13f82830cbd0abe7b893d30aaa1b342b182af05620ec41cc94048d8309cc6618c1504f20a0c66245818a520e0c515857f0a3a349a2bfca2b0aca145c6914529835e2cbc4e38f330aca07420d3c1af164e069c2a485451bd207162b18dde834f37e46fb869d035e2c9c4a18061036e01ac0d387f10fe61f2c23987091a52313c18c93d3001e09cc14182811bea223c420869a834f250c2c8857e80d718949ba81c480c306bc03581a700c10b3e7f993fe80c30c440d7806b00c2069e358860506323dc485385d88187078c4f14061834e1b040d781a71e6601842a48545055a3772030c06b29ae0c640d781a71e5618bc79983870d3e06dc37e821d0fe61ec426d869b0b0e087426d862f036e1a7c3f586db0f8a3edc2d583d1044e1d649ff88d702720c344a580c31b9a018470040c38c5e06dc34f877b0ee64ce40618a5c834f15944d681af00d615542b286cd12fe14a42b181a70a8a159476f41a7870e1a7c31281b70fd61f140d394b71e6252c42c086410d0e1a8c1678dd6834f0e1c31281b70ef61dcc53181e303da315c7b8888102ea048c0d345819992285428b8cba8a53159479341d18a2e2c82035c1d1147e35dc6b8862f0d3e06bc5858243036e14a435a86b12522329c5d786050b02080c6b781e50a921fac94087b92a0635a42ad9237186e0c24174813f04560f44035911c8b031a7c68685650ac635ac6b684d70d56243c2c586591ae914a60e88311947e35e41888f0286f3136c4a543118aca145c6b541d186f216040d7824325220c4469681d11bde29845968cc71d1e1d6c6ec81790ad23792188c58125221cb435a8379035e090c37585290622152448c88471ba22f241c582ef10350c46317869f1f1e0c443b9838b142a214c5c4472d86f206bc1218cfd0ad2205a294c1b71a522e74693882f0d3e18bc29446eb84862bdc5938b2515c63cdc34f862f0dd615a42a08b2286f316040d7824306f11a1634c942486f3158c2b281af2522205c1bc8d2d14c22cb466386851bc90de634f862f1e6e0de439685450f12373c52b838b12651cb6317869f036e1bf47c787570ee61cb41778705109e0e2c50a472d93c6) (q (ReplayFast.packedGroup 6 0xaa21bec13100690c7e18f835b0ace56c40ab837d005e3d7223ec631125911e641d85671121115e18f83772b620d6a188c4e512950c1e447806485cb370c6e58b22857337242a58b2a84ff12c423e422187a23a5a0d3c3892291069625e81b482eb18a422b406b88e61fc2030c27506210046008907700d50096110828e802301ac9488061004a01ac0d385632a7e153c404884324fa137432b831900221bdc4d59413091e1a6c19a8377040602f446b87410572048caf8801302ea1bfc13f869f034a2ebc6b79583147e2c2c11581e5211106960db847905ca3e840d242e5836e2c949a289c684ff0ae46b88b271bd2371c0f7c1e701bf028c06f41af8d3e52320d3c02500d601840d381af24ee3b4418c886b12ee0dda0d7c02510d615fc2b841a7804a01ac03092770ca6069c35884db06321a6c934958503534e5c40341a7804a21ac03088090aaa15c20d2cdeb1792374465f8a590492050c172402580d64a440d2802500c206a426e856d0ad21bdc0ad86551322069c6b98baf194e560c61b82490456425a0d3c061035215a432a8025034a15fc2b686f703de1a7c0d7827f0c8a487c32981a70e2611e43488c4d1bd61a046f6427f80c215fc0d4856d0ca600940d285690dee153c26e81af04fe25ec9fc853c84ff209c0f7854f036e04dc0a694c707a205d438785d31d323a942a3822b248d07be0ad8d0d1a4e324c5ce8c251456348c11582e703d2050c84486e1213506a62bf81a5004a01840d785810352195434781ef034e35b413f8ca6835301ac03086b10352156c7e241ef835e160434f86550d1e069c0f786530e260c1c348d04105ce3a92183cdeb1bba0c1c65f41a980c206bc01281a50afe160494382b903511a3e2ae81372b2207742b845d39712278c7478bc48b031a7c0db8d0d1a4e324c5ce8c251a4a18dc11582e70a821b2439f91f90caa34aa2bfc06b00c214962aa890b0d9907be5598bc702f207ba27fd3d7203106960128061035e01ac6b88d29189e2f2c0d2929119810696173838b073e4b843ba82750eae37d4b1586511be50096030806b034a0f4c01244799792278c2888bc484ff05e423c830703dd069e58588f115c500960128735035e202429f855b034e4a440d4c69f035e06dc32a81a90ca6208c13f8d6d0e0e377213fc82308ca06a434f817908f209fc26d8991040613fc2928f87049235a46ba8d6f147e114c0f2912a8a4b06dc5d786f3179113fe411869f194e32fc65c8b89198a41040f3952108a6098c895427f82f21a7c0f7830704fd11e63a28d72860f05e434f8f870f86135c6b5427f836e1c3465d41ef8d3e06dc5d78b89178a2f3426b872683531a7c0db8b0b16522acc5718b1f2c5618d434741a78d3e34945ce8d210caa18d4695892d0b121ec43db85ab044e54b419f8c92834b1e246fa8d7100c21cd459381a51bd2079c3238d29282620247668dc71bbe11940bc845304063b8486e41a5804a0182035c1a900d6069c03081ef0ca649bc0d28c5728263734a9f8b2f014637c432a8dfd02964f4c53190c9199247f45e8860703ca092480284791fed06a60309413035106c626b890e835306940d88c57060e2cbc6e680a304fe37c42a48d2f070237e40308a6308f607946f3817903521c7432987c511863802183c27f0d2106c60d28d2f1bf21a7c4a8806b00c206dc1e9864706021cd46f39413165e373431a93dd0ca60ab46ed84ed09b6033407981b0855b0e0c386427f834a2544035897d00c1069613f806100d606940d381ef0caa123c18382ad1bc2312c5e3822b26b50c1e0358061034e06940f7953f1ee214944bb856f043909fe030806b034a069c71881efa826535c2aa8563283649bc2b382fd25be481c0c683b511e506e62298143049242a20d3c06103de01aa0d2c061034e0694a0986c0834b06940dc827f032a0184a09830708f713742a7940d27f207c609887ec837301ac03081b9029607be32b86550c8e3f8c9ee8607114a1b920dcc061037206940f881ef20e211ec0d285d30a8a13fa298c275220507be030865500c201ac3299381034a0874180864709da136c06696890582181c07b81ee84ff01840d2827e88f732fc28e8a14837306940dc8d26834b069c0d2857f00c201ac2aa8565041e506c23d85650ac63b7a23dc8090296585483885310b021a4c5908dc11bae05e42a288c30e5a114c26a847a8d270c5434e81b709ae1bac0bc879f0b1609d4349479f8a2e297a375c1b7163e2cac229858b04ea45fa2c0c581197632e466285ed82f2135c39645318d3a06dc5658c49188e314c60a817909ae482c2c585ed0f45071669185171455069603081a500d5069e0358f2b1a52069c18a80610aaa1594107941b1012374c6e38df5189e09d41c081a5164e3e9c0e2831188a6135c0bc91ed0a6106962aa8809041e158c0fd8137130206fc2708f1280d706940358a62834b0c440d2848f8c4a01849ba848f0d83194c411448f80c218949ba8dc70c56194c6fa41a58d8201ac24781a48487016444741a58d3a01840db89fd14b2090c0d2448f80c2191c76693750d3a01840d28a5714a60e1c49687f3091d1b06360806100d61554a0d8a5f0aca2954351880913fa4dbc4f146c180d6296a121d3cd0485123e99c865514b9090e32a87f1267229720d7c48f0e6a090a0d2c06103e2) (ReplayFast.packedGroup 6 0x128446d800a9ea3565c09b9073116d20062ad88088607191c066830310020afa7a1c6270df93ce63e183a69e6f12cc3a74f33a96e158448c4f318d361b7c202815d28be00d2793c83f080a233a20eca07220e28d2024c049083a3dda718d41d14352b7e1c3837f15bd30be35d8c3b161e363c71881a72b1a15146bd941f1b152cce6178b3296372c6c0f48b5a8b9b235c1e280770d2e003a1dbc9850c965714a2685cd07ea0eda6fecdfd24ca450c6d141298d3204a23b6c5930ed93a3e1bf8e8e9e3f0dfc7c3489d8d42227213cc62704f122be20188ae973b17f45ce4b1fa8fe2c7a4bdd47f12f53c0e317915a821b15740864881862e510a3c5c1010f15061601881848807165c44043fb8d3e100a1ddc6bf077502b635483fa801b02b40064ee18bde5942002c04d00093b46313918e9d4b035caf442f786fe0bda281c69f0a053a662a190d2890719042414e578c6a577a309c5430c2518869b38620869726141a543c5930a0f12480d4d71201008e353802291a7234c55f4e438daa55f4ac74dfd962a27440f48b549863477c8f1841923cd2b6656c838907022c12562c38315892b66618838315b11bae78486eb1bf938f61c2837f13f1385670a838706fe270a6fbcdf71c62145c71cc9c5071227ea25ac4b5162538c661d8389161d38ae648838315c138564e283831451384658983831a2937f67848d109bc3147c6f04df7870a0e1c4df8517159d343e6fb8d0f07062c326fcc51f0a2629f26fbc38706fe2be26faca6f0a9627523c2c69906561e12231c4630e0d37ce007930e9bd70fac1ed88d715c6231c27887009bd310246f3c4db2b09378e6b894249bc3144c521407180e222da6efc6ff0de53776a3f814d15c64f826ead4d7063256bc09883789ba715145014dd18d321e163c281289b9f1514a5b4dcba96e33c2094c31b06fa04a446740458a32147c0224577a40215dc0f64373a7a60dcc7b843278ac60c9c7b84dc98a9229a26e3d4b10d461a946e1d4bb0a3a286259cc3d107ca337452d93b30d4a4e144d7cb39135e152c70e4d7187d60f6c1be888f1de5337634e87e529621ec434386a30d4a16a466e4d69a83a14fc4aa8d2b89ea30b427e4d298812349626d8d238dbe4ffa690c55b07ca4a7403c95d1185b137c1be48a5914a2abc1c48b7095ab2b54580838918592b561c0838315a9338e6718b01070e345a56dcd21160e0e0456d4d2187060e246194cfd96aa0e1c6d14ce386fe0e0c58a4cdfaab2556a661ca8f0a9227420bfd4f702fd33060988cb989be2282055c55d026e0744086903b03f6472447886cd01564aaa649c54519d9313e0ac95f109c23bca625d41d283e25d41ed8462988f38f4a0f8e0a986f18949ba8f06839b08fc0e64943a14e1a6a48cc9430a9624625e8c1fd0cba036255ccbd115722ad2617c54116692ae62a18ab897a3152c2a28bd4979b337428b8a1e9797338c28b8a24978f159c32e8890978b27442a58a6a973b0fa4a794b8987d6015427e48bb8d4a1a8467d429d9c86050c54841dd819607cc0ee829c83ef13b406581f711752d2e1d783ad03b24c5a393c727070a0dfc6174b3ba0a63ef47e490ce93171a844c54b379146501a499ca090a3a31da3a2c74512662c5256bcb3715ae0e0c6174b3787120e0458148a7914e2ac41c28aaa96532ca456b8385162d2ca61c3838918812c9e64d8b238a1e325a58fc137116e2bde1998ae387d60f6c4674acb8812136c36f93f6907f1a6441f4abf86620cdc09988ce9517016c467833294b7296c2a4854b199d08461088bd70a922ad253dcd3d0a2e28ca52dcae50a8e2baa4d7cb3916b126b66c0854b162926ae0f392f2934b2afc2a58bda933b152c9ef498b8d461a9466f49878a86151c72b47a38f460afa4c0d641002125fe1fa83e3006925ee2ae81372b6e043427b84e1114125d6383940c92e325c4623862b18a525c631686391b9125a6538892d151525464a88b3b0a862d424a8c54b0a8a38524a6cd870a962c6a193c1dd064d251e1f1831b06f925162a585451999250e5a58543166d24ce1c48c3e92331514708490b8c9249fa482c4e7114123ce24d9074916b22d46ff862d18a923c6ab68f5f239122d6313863318a5229e1c4838716e5018618a8060914b0e0c1c08aaa81db56c4076835a91030f84ad44457a8f6519c22b4853877a521a423cab1173605e45da4841a8ba0d6a16fc65f05be0d6a41bce090a8e150c721902d1c7120be44784f4904f165c26f9260904718cc3188c5e82232a943168a0c80131a5c1aa811102ae035c004481b819a134240bd45b24f613421dbc37d076d00262cc825b0011201e06680b68f87581c0f181e715211e8e98682c08f3f46bc9df813111411e2645085970a711db62cb852c863f51ec2c1831e8e8b0e141c38ad48e5b274453580a3140d1c9e62083811a311c7628e850f14f51c4e31a86291c551c3e1ed812e8b0318d448244b7896e16041c1838918451c36019801f04811c1e26e854f03e11bce447869a837f07dc0df46eb870e2bea372c88f12891b061c3958c8d27264c2224691803e1db2347d5b11ee11a063e780108ba7144c28f89e686fb04e41be4581870e12da2bfd4a709ed15b6448897101b114f6996835289d7044c0c844e589ca391c28b8a9489cb14742878a7e891f054427542a98c72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5dc2a585451996507c66c4177870e2f3431488df0d761a7466e94b10ef6201495883d10d12262c3b9871f0f4e507481d83a70caa336409182cd179603242958455035a0a5c0bb93b483a332ac2b28cac82f733c466d8cbf0c522b2ca48956f19e504460bd86a50d761a740e881f90442107419386af0fe21fcc088808b0c5a52dc2b487448c5b18b431589fe82231a9435787f1064e1a740888fbd2b1a299408ac8711f3657ac1f78cc11fb5044635286af0fe21fcc19386bb0d3a0fa4a0e81110c5a52dc29f84f527fa045426f874510e212d64508f9a8223507435286af0fe20c9c35d869d137e2804501958d0a1e15144ff8a05296e083c3138110883b08840fc81d102f61a9435d89fb138a38e4316841d011619bc520441d9bc228fc1f4941d119a2912110c97b03f307440bd86a503f21abc3f887b50442136c943841d26da1d641e888ed24c61594547441d864e1a9435d8e250fce52da193c387070a26fa110c1d102f61a945428df7064e3ef411084b4864f05ec0e881f9150a37dc3528d210d5e1fc43ae87b50d761b0431694b70fce210c1139169064e1072421d29d0d321ab4ab447e78d5e1fcc3f8869d178a4e141e8941d0e8b1d14ac6854514cd1d164e6892d13911b0635286af0fe21aec34e89bf140e563431489ff296e507c6e944b5a4e629e20fcc1d102f627ec524955113c107460bd86a50d761ab428b851f0a3a1b0425a81f90e8a15543f3808b2a5225c40e888430ac20b94a5847e782f6145c28f851d0d8212d40fc87450d4a1abc3fc87790fe21ab434e87e718920e140e88b2103c656340f68dc1041e37623f3c17b0a2e147c28e86c1096a07e43a286a50d5e1fe43bc87f10fe61aec34e895907d25094a0e8695022a137ca0387e71bee290c31694b114ea078cac6854503da311a53ac86d167e22844968f9b1661290e35d8c67159e31b42a28f428fcf1ab40e847458d4a1abc3f886bb0d3a1d1404594e90fce31346938dc5070a54fcac68b248fcf0fa4a9482a30a7e52dc1c3838515a51d1635d8c69299e34f41c2862d07d254fca58941d0e132d042a28e36896b1b0428e851f0a2e05ec35286bb096a159435286ad0d3a30ec6b583e9284a507434a8d8b280e365435787f313462c3c2a28708896b1aec61e87e70c5a14fc2ae84b529611b063a285650e8a1ab44d186a50d821abc3fc87790fe2145c0bd8df714861a746358b4303c656340f68e07041e392a521c6ad0e8a1a9457d47458d5a268c35286c10d5e1fc428e851f0a2e05ec52180110d764db47128a750e8a4ecc6e54a758d4a1abc3f886bb270a0f44a48853f007a52dc1c38ad294871aec63494cf19be2d046fb862d007a151459c941d1c6d1b0628e851f0a2e05ec35286ad0d3a1abc3f886c1134615946178d6a8d8335bc6c6936d250e35fc25a958d162505ee35686c119fa05ea110c6bb0d5a18a49c294b107a21514a0e8edf0a2629d20bdc6a514861abc3f886c104421a7466183872b1a05ec9078a6a99871b041108a850d4a1ab457d89d094870884524817b8b1618a436086a50d5a05ea360c6ad0d8208ec4c285cd07c60fd446795688d83088454286a50d76290c69084db0d82368c1c38cc3296e18a4931896a998714fca088cc29b47273c28c89c68d831a9435787f10d761a749b68fb70d820e1ca58958d1b911b069b68fb709b61a9435d89cf103227444e485470b164e1490986c1296d348635d8cdf0c524e141e8941d1a220e1ca5885490a8a2a0a688c9cf0a1e272a521c9c5148e292428c850f0a9228fc52184db0b1618a441686a50d764e1490994b10d830f441138e1527fe524446b831902723cc2110c6c10d5a088467ec23b130a249c375c5cd128e55a2110c51f00221b042b286eb04421a9435787f1070e1a74ac686c10a2e33f49078e0699fb1b0435286ad15f718a42c5817b82f6484c1898cfc8dd71a9411086af0fe21ed40fc86c10a2e2a1435d86eb15f63a5c9b683d125da23b47994afb8d5a2d0c7da8afa99fb089cab446eb8d8215943638517150a1a945a1858b2426089c37542218d821554808851f00221a9454285170d82088435787f10f6a1a74688958d19fa3a5c9b683d111da360267ec6c10a2e1a946c7862902f60c5467e4d1184421b1c1c1856519fb1ab46888fad1b1d0886587822116291b0628e851f0a2e2a14352869d1b4607e435787f119fa08ec7cd8fc91b8a1b045924cfd80221a9435d8cfd1a424db497e94b70a7e4ecca0194909a431abc3f8869d1a7a2d04ac68e050c9a34847e0c28127a533f635686c7070e33f47d68afe9b47147428f8517150a1a946c68d6f1f923f046d14fc984760fa42e64fc1a6da4f046bf862b0d7652c470886ad1f592996532851314a53ef64e58513138d3ede314862b14d53ed63148fad8b16484c1139544950b1ab44d14347953a29ac23e8a8483f31a9435787ef0ea60dfc18a838b068e059c0fc47e79b1a54a46b7422184424e120bdc6af0fe21aec34e858b270a05ec3f34fa780aa1e527d1cdd106653e864698f5080e301c4acb4f9f83ca30f27c3c59312113dc60f18b1a9ed7251c1984f69952212c45364f6785ce31b27afc2e923893d7620595849eaf0ba461d48d3916e51fc1f188d28dd71ab41b2924b0a2e1baa4d6c3e3119d06ae3a28b15187e26b40d58d808017) (ReplayFast.packedGroup 6 0x35c1004b39881a1d822dec31706a5106610080d70615074602b8059066d05f683b8b110aaa10640be85bd284a137c0e88751881a06f60de8f7e83a3155427e832f0272509427084df0d2a50744b8817d0c12182c77081d128621d4420696172c2606345928b3516423b3a592c4290846453c134917c8ea315540be87510ec116f61ae855502fa16f4376848d164a1bb44b8961b204a580415e8003166b283c28a8c6e92e327d428a8bea8ddb1bb43e745bd8aaa10b62de860a88332c44587841912e210b4a1284df081a2cc60de8f76885b2c3c216911b1eed0bce1ae82f287fb27d45f58b9907fa050c8654b258aaa2c942e186cc964b016419785550d9a122c9ae8f23098d0ff65f583fd18112c8693786f89633028c7d94b158c9e515c24c417d91fe09dcae9817c8ea3155436685bf02fa0cac24045bd8b7a1b3220ccb0f08322b3c3768427a3ce3ddc21391de88332c442aa8b0f0d9a182430585bd0bbe1d4420c91011ee904461ef811096232c4428d850d15012c4654b85151c91231e1ae88c7280a027a587c8ff04ee0cda57dc8ff04ee2be6ae98adf866a1a6427c49b39f1e26ca567cf7723ce10848f143cf8d2e0f3a2cec6970b3a167c566c37d06652a960a18bea9513050c6804a8597be114c5fa4a75952e050c67c4a199f4a46fc1d94419a1de10647b748078b1e02b20bbc1771432201c2b28a67a0ee2dac403936d2bae299c1ae8aa71cf6079453a90c926da38cc2a5835d136e15a40aa94c528024ffc74283d115c60ddc19a8d65044e3e2253ace7b1d1a4db471984b116d6152caeb84db1a1230342b4850b1cd210242b78e8927a226442bd818f049235943d581791d3a11ca533d077136e1644403936d20ee26dc5a585550ede3a5ca1395291e4e35c432782330661201e83b8e5116d62a9c74689b70b2234240a18c0d0a2239ec2aa8c4f284e06b47198a651d1209244038fc912b2323409c82e9014602f47d790171f65201e301864f215a07e4a33825f1fa6405c09c8807057929965e385851f862f42521c2d90cbd28660bb9077154e380428a851b1ca2159473d49878b823daa4b8c5550d9a182c2df85bd0d0b1a1419848398c4a4dd463041779b7a05dc52688391b4e1d3410185111b264a446598dbb177a4db46c284b109b64a643588db50492264489684390866348a283c507049520e60bb8b19253236d49488cb30d5252942898daf1b261a7c2c485631b3e135c4878d1b1d4a197a0bbcd75149a145428d81771b25144e2aa86b109b64fdca48842f0dbd0056a068014897b25041908908846b56fc41c85131061005600a919a81ef261c70985411c3502d62a385430a962d2200ac87107de156c32495b7297e014400a8235016a03dc234877c834b155c0d284bd11be3f0c74a4955948a145c6c54945928a152c2a18ad0928b2b342a28c5891db23b42a5854315f923b6698854515f11b063608d7d0a8a2c3246fc4bd247d23365b081791cc122be58a81791b35210e2a2854316690c0e55d854517d902de18180b705f520364a28ae50a862ba2405d2a5016a12fc2c247e7a98251f23a2cadf1c5518ae314862b19a11c7e0f38f188da71afca58417f8be605fa360c54b0a862c422ebc38b2602175a344c9410d3519be2dd869a871f05e448e438d871e0e32316c38b0ee114ae11b823f098f223c27b447dab6e05f41fa88c688ab49f44aa438d871a202a1eec23b130a3f9c19883dd07da233a20ec233118d0fee35d858b0b52525c369434b8696261411d85cd281256dc1fa88ce859b092439542218806228445741f9a07635c4119892683a319248b0963482f7261411d808328121a5c18d88a300ed04460948332808b01140888a230a2e1474670856519e904460e8804502221ab44d18565149a27541c386a50d5e1fe43bc87f10f6a1fcc426869d0e9a2a4c1d3851905c2297c9b68a6f0ad205ec5448a9b08fa2a9426384ec83a31a940228111149a1abc3f887b50fe61a7453e8df90a1e297c5498a8513aa0e1c0d68a6f02f62a6c1f4941d284a2a2434a847d0f1a2a920bdca6f0c6a05ea0d6c55500f2507c94e83e50972137c7e18585101a11a424c417b94de37d449683fb12562a22088ca850222147428f804502f615945ac8ded070e4db470e85690a9653b4a5b94e90c6a3f24737417b808a05de2b28da68223147428b80450d5a364c722855513462d141c385630d9a38ec31286bd1b9d0116088817714261aec0bd81ad0116285c3158a8513820e1c2a594b10d4228842b28045142a0fa469441ad82f604440bb8a130d76286435185130a1e285450e83e9283a509450d86950f1a2f2c3138a8513820e1c466417b822205dc5098a1f035a2a144e0838702f61a845108565008a287450a85491a520f447c041ad822205dc50f8a1314321a8c54289c1070e05ee31486bb270a52c41e885451c6105de542851d0a3e145c088817702f606b42b2808b0d762bac65f8a5b199e0e1c1f4862b1a5252c43508cf2835b147428f85170d761a745738cbb19b6078c1c3895907d2048ca0e942519b21a542a2878d1796189ca5883bb1316325c3dd837282f732ac6538cad0aaa54a20bbca850a3a147c28b811103a205dc2b286bb19e22bac65f817b0c520e1c29f8f8129620f443508d2919e505de28e851f0a2e2b9c65d8cdb03c6)) (q (ReplayFast.packedGroup 6 0x235c04d800705e607141fa83e304ca00d2172c00705e6026c0be81c5838a00420bec25102f9071646b809b000e0bcc1b181c5043a249c09c832b09e208742aa88750e02181a132d413003a00cc9ae88c709e621d2109c9f5154a2e620e2c09b038a084c128c6430b32172a109c1c5003a026c0038033118e0c6c1b1821309de4d8c59c4213a8b2181a0e2c00706c60bcc04d817d0c0e1ae446b85bd09f105f632185cb0d2e165c342409b84ca05f42168251013605f4003835d04ca0c6c019801d06c6231c00884f3289a0fbc7c288b5042608742b182e51dbe0e641bb81c51a5e33245978ddb1b9a315c40a806087330e641da96130b09094604d8265063600cc00e800706c6182c304823709f6231a04dc17d04ca026c128842d846e0042128c007005e007417982510021026e0be800706ba09940178159063600741b1860b0c1208dc7708f9b0b32148ca1885cb116a1b2ca0e84f505ca10b4b099617240e12b410d837b038a33245318ddb18ae050c04d41c5836e58540e29071296110b60038363043a182c2cc82370b961b2c21644ad96420892216c31b06ba16147e181fd09820ae64b3822484270ae4595417d800e0994019836302fa08dc10c82130c1610b49ae94872af2178c3e7442d800e0d8c256817d800e09941b1817d085a16cc9ae85e38916483410e45b382fa001c1328033003a231c278831b295110b6132831b02fa001c019801d118e10b43e7957909f713c4a2c442d800e0994019801d118e05f42798363085905f613280330ea2099400e800706c6182c3048ee11f36148c05e817d09f6086c2f187612c2e174c592851f1d9e4a8227dc00706c6458436584f504ca00cc3058f9b0a4650743048ee10b660c6c112840d0ec2584c9038b2084cb001c17984fb04ca194402c888f065e209a3cfca6114a612c452c4651800e0bcc46b897f0021099600384fb05e60d8c1328059065e223c3cf4265800e13ec32882f311ae1ae446f95790f9e09941be80351de60fc42654265800e13ec32888df2af21f3c1ae825d06c60f7c26585552c36099246fc00709f619441ae88df003e04e419a840d20e9237e00382f30d72235c27d865106c60d7401a83bd20ea1f3c19a84f32c36179c132d0250ba5028605082651675209e1b1879f9de60872328c2f306c6182c1fa85c107c60df446341eb83d604e412844fb800e13ec17986510d731a6426f868586fa0cd2328c00706c6509410e45bd82720cac6ef44fb800e0d8c256c32f09fa0eae2aa821c838f08fc093c88f09f1001e587800681cb074404c83bf159900262568a95095e29a2003c00700120cdc072863b2836509c27990770a461944303894881cb00248d7800701ca40747c28011104e237a072c33720ee182c9b389870a4500260048653000d00260038009038e049c02c83ab12e2039435c954d27ca08721d5c1c70d720eac0034127838e0024003877f09f60eac386821d27ca2d0c2068011024e174cb0b918c89f71ae40e3c0070d6a182c31e81c68013001c9478009075613ec9b383e30f3d13eeafb85bc875719040e3d42704390026003928f0756052c18b81c7000e190411994270012166c86686910dc90eae18b860b0c121884a75400789f646bc19b800712e20cc4342894720ee00441d585550d9a04e418d8acd07be193c413866d11bf45e42e94685875613ec3424827ac8a0eb227dc007104e25c427d83ab11e6016407280590aaa55349d1880b11bd23ce1d58827168613ec2aa94250d2a137c35a942710ea19b4a4384110022049c2e9867b2319237e3228ecd11bd13ee00384fb00b2209c4b880e5000e13ec02c93a304820cb4278924089f70eac2aa800709f604c4a1284df029625c445088f292e3535c04e48f3a84a137c34a86b50aaa1b340a591851686521c2088b31002109e613a8278904f001c0a5449da5a24b721d5d07704390bfe93e94d710cd00265ac894902720cb411b8009104e0bfa004c00924c2223c1a980d128b90bfe79a8acc843b2c4410e40e5846e0f8c5664007893a46bc19880e50636001c12e82ff0aaa4044302901d22f225c217fd0770c12005c4a44007893a0cdc09c833101ca001c2aa920f20220bfa003c49d066e04e40728331000e1b2c325864d05ff1a648d7907709ea182c79188f2800f0cc418d86992496575400382bf2d1208041d54007866e04e417f8e59000e48da24ec49d284e0adc1d649718022174e2e98970893b039424e823b0c0a252680e8b110021127624e82330472026456683bf12912b364678acc929308cc11c8099111e13e411982390132214e098832d1bbd1e1e3058680895b12b42598a708a4f13cc1ef947306f9127624e83ac89f7149c27d449f8c16109c008449d846608ec18082b705f24b444a49427093e1e1c24e93bf0666096434b885320e9127615b8239047613cc24e83f7077a1a0224fd2d1093e2d2c5ac4b11a99e2c425a5c4cb00222d2c3e74b598a4e13e25a5c32d0901127e2ad849e92930c0411d86b50c1524ee49d8f530852468a49dc42b084a3d3249ad2e5076117be2068413077a17ba47ec58b0d151d8e02a92430d361d8c2cb824090cf252449a88fd117a219c0e0893a968b2d147a9841f1e9d2d16211842b23492cae0db8b2b1bae314c45a8cc51c020e2435594b096874a8c1d64201819a) (q (ReplayFast.packedGroup 6 0x3c9c005cafb0015026eae988ff15bd015e8e891ab04c64602005c00b022e015caf2400b822e026c944811700ae026c0fd81f3001608ec0418fe7130a2264b268abe83e73f8c0fb400b80ae1ad408b947f00ae045c0fd81f304ca002c16441f3957e08cc11c8a8a8017015c08b81f3002207ec0198031003e0bfc454891100150bfe30584cb0aba04dc1e38ace8593015c1d9426583f6045c02b9597056e4e62110ce7517f6092467a41fb83f6045c02b88d283f7045c02b8f50822f099402b86b5022d053e2288310822f053c3a18116829f052c0a741d1902a129c584414f822e015c04d855b26e6053c17f81d10c1250641bc8221066607ec8c3422181360744a0c855b26e604e40988221081e156c1ef870d06ba4eb405782c886f3156c17f833706623e6c09c81fb14320d7624b84990c9a18fc58a92dc83a3102c0e842ffa9ae0bfc04e41d18b3a04a4484414f822e015c0a78f3507323e8a0a7c55b26e6026c26d814f2486074430590750666242409c859d04820bfe326947283a344341968f86829f0cc47cd860b20e9045e02b86b50136045c0a78317272e136c2f2840e829f053c2658117235e026c0e893bf0c121f3c09880110f1208ec9b382fe83a3026c08b814f062e132c7c38786822f015c35a814f0996015c0e88609022e0cdcad78333048a0c74126801106ba07ec213435d80ae045cad781d1048a0cdc0a7860906660c74126835d0021045e0a781d10c12045c02b809b027204c41bc801728e225041d5832d128e07aa1d5c609002e51c427d833086f3053c0e8860900ae132c04d837906320c6c122801106fa08c41de842686f307442f5814f03a21824162c4cb0d01074602b8117029e0b1419b8333063a0de483a81d1069651c412641d18666132c008842703a23c8c24d43798c160d2c9be80ff075d0b1602b81170136053c265813902623754162832d06f23e1c791849e858b04e472c80572c8a132c04d833106360eac30582c522f20df41fb8897013211ba1d5c3310636026c1cc840b089e0df21ccc1311bce026a1aec4cb159d0b162059074849b2284ae286cb2b6d08c60988de6829f045c180814b029d07ee0e8849a829f045c182809b060225c4276411780ae0eb2088d6190b09015e04d92870462045c0a781fb0efa08c404d8057065e452a02bc231022e053c08882f30136015c04d914b046107ee243848480af0cac02b88d707be0de4162414f8916122208bc231022207ec179809b022e0884201890b0efe58d4ad492d10eda11a40a7824d0931045e088866f03f6026c08b867b0aca3e9208bc1fb02060bcc04d84ed022d08c6179809b07561094256842507560444179835d01360e642dc823106562422256c3290b7613ea1ccc5c722ce0e62212c11101360d741d584ad0b9253d41cc43ab822207ec04d83ab065e1944aa6805909b6203c18084cb084a00421d5c11103f60ea4179836306ba026c2f08335280a0c6c41f8011126a0eac24d880f281a014c08e817d014216ca1d5c0110b7a0eaa2f0c09b0ca213cc2f0465182221944337c3ab002119460fd809b0b7b040c2b284cc82230bcc04d8111065216f4328411183f60d7408883350ca20d8c04d883f0cde177c30440a181423b2a337c83f25d64e4c33741118ca20bcc1b1809b0656044233cca85181919be97586790732172a088cf87022119461b186070caa182a2d9c5b30a36147c5ae45db8bb61b7a2f1c13906f111f6809898283f707ec23e832f2296026a2dec5b709f71a6ca8689048623166c188447d8136136c0fd832908fa19bc27d45b39b46276227dc1fb013612b619793fe86234674188803488fb07ec04d8329065e11f46f993fe88fb55349ff442589f24c243e743ab875610a42128f8a87573e0c21591f283f707ec132c565013507ee0fd8f9b04c90e6634a86970b2e0cd4172c40f0dbd0996132833503f60bcc3c2426584ca015c1b1832b03f60bcc04d88d707be4dd4a0983790916182c162c40f0d0109960fd809b09b61d62118c08708f907ee1ae809b04620cd441f831b0d2e1a64a0282f306c6503427b84f924b21b2c043849b077a0e6402982c51f7e0a3c20786550c1640940fd42318762080419582f30136136c46b81390d1208c2121c4f50d96172a118c13911ae026c19582f306c60d741bc860704be40941b1801102fb05f44fa851913d507ee00189db170614745be417d8a3e146c5ff41118c12181c43a84f302f9026e83b809b000e08c40fd947f026e04420fdc2430462026c003832f043a07eca1788f08487043400342318136001c4bd81c78aba3c8c9ae8137021a090c27b404180820a9499a86f1046107167018dcd096237c204dc007116e001c04d832f1f9d026e0a6800795f6071c0e28059000e0cbc04d826509ee137ca09887507ed099600383630755071604d84ad0aaa071c0e282650dda0b92132c1c7095a249c2788007065604e404d855511ae0714179836306ba099443a961b0022174c812870104b912b6003836304390e6649a820104b1071e00381c7065e40ec1cc415f82be3c321ccc007038e0cbc0e2809b09f21a544628948838f071404d800705e60d8c0be821d284a137c3a88010838b001c17981c5065e071c1cc442da8260fda0e3c2370b82071a1ccc00706c6181c32a809a85cb21d400841c585ca) (ReplayFast.packedGroup 6 0x34047398e63190a028c2d94c298c46196ca27470788c6266c3834abf8406315a0f7c8df0b724f641018bc5024612dcb238899157e07ba4b2d67106a923564db887f122623544b281c113112afe46f88e1096e30a455f4c9388c2188a13fc2c9178e491c7148c851ce63a1c13f8b6292c3209440c8961105131b61018b63190a37f474382eb206931ae008840f0379319e273926c951717ac9588a8b2051318e7e3903f000131866528d01184233bc4618d08950329cc5518a81151a2a9c62cc4d71f71314e1018c45163a32dc6298d8898af07bc5284c539b2e23140518faa91c330844708c7c989b11449ec8203188e23cc06f4c49aa2e3882623caf3168e2c247478b5c985f388469c8cd71d1e383224dc49b188a2c7465b8d891b2e347c3608da100c236f25e8c1e317a107be9ec8a0f14e627640f78a96957f2afc5544a8584064f6424d8a8495132a247264c298d3e2a2c8a481e30eaa2f465798b470e662c225e6ce8d1c6a342c7298c8f16da254473580611acd2f2e6d98b319bfa2cc25e3c2030d3e37f475543a3930a25021cbc397074616125e2c6bf0d76359244ccdbf113236ca413c8f3104d2d66282938f063a49b25a8c69f25612d2e5b181e31663398c5b18d5d1f263402597ca9713b2286c7494b2b84ea0bda58aca3d1552283c5138a5110e62a9a46fc8df1b652afe55f8d66962335541c58cf895fb0e1c1bf8b088c37186c1124a85950a3112552caa5101f430440792b095f71d9c72e4ad194a2365c2888daa902b39cc7268511153d0516a4a881502892b3e6b38aa91b7e2afe6858e531d1e39f2552caa51515298e5b68d671552298c6df4aa591e6286a545c6c925621de40f68c3507163082542cb1d1b12231406f4a7d988a30d45078c2115ba031463948df91be39ca531cd0b018a39aa52cc3eb0119286e51e838b144d203e4078a0e8c7318e43198e3483670c64a0293f30366093a027c483009e093a0b5c62f296d05860b5904b1e4a0584846479f9ce218d470f400980121e7a50cc3e306f9281e3768908877f1a647df83bf0ac61182183c139060e0df233ec67d0ec122be0fb89fe8357345c45781aa931b1a7448195c126da0b2422a87e50f6216a4422851d13191bc60988139006a0f0437849ada81a0ece1d9837c930f1e743ff4983861a00d44cd86230513196c144426583d20992463d27d118d25fe4bf85451382145c573497f9436145c66c487d99262bc21b8c6bd0d7e0dc49428d4486e31afc35e835d1852344c57e887d1a810a56a1684b106e20a54a0a49719ce218cc63a451fa9621a8428f851925710a6e14d93c092ab1af435f8d3b0a1e35024a4c38b19e1251e67989358a3a2882494d4b1296e1a8464f41f189ba153c09b81f09223262c4858df7059252c414d86c092171af435f8a310a2e34ea0e7c4db065604c409c81ce920b014c337429b928a2544476829b101915de66f898b09ca12dc31786af0fe21fdc3f787f90db61d4c3bc85770f22255435e8dc68aef15dc6e386bd0d7e0d745188c292a7235022bbc69d29ba15dc2a490d70e122a0c3998ce68aef24142a08ad10aee2d42482c70915d61ccc4e7429b87160a6a132c1e315a507ce0f9826491e707a40f18b5c91c330d45078e8f18dd237e54f8d011aba3a3c7264497892e23140f48b5c8b734bec82444259e56147c21244c38986155438d449b893616e4622422386ea088c46948d98d3e497a469c377116e0ed2463c30d05d916e624d85b8918b294424b8b1c917f2dac2a58e32916f035c1458374916b078c0cd48999b7a0a5c62248759b5a346458b862f092520be9ad80f6904f07b417588e0902b0e14a47480f83c62b723c3c78702e2059c78247879e5205a4848477f8d9641bc27b4409881220fc3e8477d89ca4bdc66f476d9bee371a328c3db06f9133e245864e88df11bc554447d899e1c6a0fdc1fb191e18bc642415f88fa057c77a45eb8ca217aa2f0c7eb11b217823a8c6370c5e31ea39ec4c50b091c9e21c85848e373f0c0ff85848e0304e424346f1827220ba35cc6b923d2108c7bc41f383e618bc50346ed87ea26b235cc42908363dea342cd5d04ea3212337c66f027919ee8a38167218919be05c80cb032519461c083851a3d17ae61a837f188917863938f811d110f3e34c83ce8b7b12242ce8e8685a7168416982fe83770b0c0dd86cc8b730e1c56e45b382f21c6a2cec62f0c6a38d2256d449057d0e4e1c9873d117d0b46168938c894f423c3f641c5a3ee071224fc5230c7a236c7df40e586661a5c34c84f716b21b2c0728fbe841312e431f820889370e241c28b1c892f07940f18daa891318c43178e28890f223c6f144858b12109a237cd0b0286394a22fc9290c6218d454e445188a22cf222dc5491c1d114669c8cd71c2e03146c4444f8632233c1698398884f1a7c94a4327864e38e2212ca9f24c62a3a205d16928963a22201caa713b22a045468a3d153e29cc2f68a0e878f2a4c2878a7c877b39f4729851115510ece22f870687571af435f8d4a87331a5c17f88ce86f31af435f8d4286bb1af435f8d4886233a34a908e8685ff116c9c641659eee451c0b290c485930b2431986310c5e3172164c2c9190618e471342c98c6a18dc631426583e628320fdc6330c6e3a1a0fbc5170a3a38120f9c6330c6e2a7208bc331235e)))) (q (q (ReplayFast.packedGroup 6 0xbcc4be4a6796a6028c70b4a0f83a2246464b413f86ca002c664813e934b084c5c18bad04ea42d209fc24d04f20d94179832f2be2591c301800b027215543808563006613ac39e8907027e04944a88c21186a2b746378a0f18e6050c6494951934a2a7c4ec8a3d12a22a324d2c9a5045625564aa8b62934b42840b48f4492ab398c6ae8a89192504961098bdf17060494561413f87a20b2409f8ad5056a2b5a09fc98b07a20b2441c890b027d2546115817921d904fe35787f10f6a33744a2813f123120e616488388e7b496c39e923a90730f444858cdd128a2464a3489a484f3093419783650016255408a8b9d07d2148c41c827914ce2a8c3a7941d12374f640e88bcd1236163c4768c2118fa141c632491b83a232ea476c2e90cca1f643ed87cb0f6e10c4a978ca48e9f2ffc2888bea84f3262c13c8adb15ae2b6445286af0fee246c3df86db2a5e1d3c60b84b1183109e6a0e8d471b8e25444a288ed135e09e407b4955849a25541b2406183a201824aac00b05e60cbc46b8139284e1c044a0863d0df257bc112429b9316255414d4a8b9d6e2a2a411c8230c6618c460b8c27113a30e2030c06117052cde4a08b369a772c74669cadd05ce334a698ccf91cf23c7c6aa4d2f85ce5a2a694c6431d99348e1758b708e932ffc6018bc115862eb47f5874898470bbc1748c229623011465b8db92a5e36f2545c045178a322c545888703ce2c4438245b3896e194c0228d470db2126ca2a85b319561a7c2f6806105ce1b246698779135501865fa8ac30a8a0182669cb0915e6334c5b5406197ea30345618beb17322eb40308bde815b0e2c0564d1b9aca39a46898e88817735846528d4b1a72359412484530146464405d8ff49957346c5c14751875636846d98bc1188a32dc6dc8d971a3e36fc26b869f0ea1207e1d5881f1b662f046228b1d1b121a7c11582a905d236fa40fd45503f60eac25b85b30d3e1b2454586dd0eca079c6558ac3161258ac57947518456207a28cc5190ea10a6e25b82c9053652c268dcc21191230d456e8d1318e5330663d8cc129cd2d2e5a58d649a2705e478f41458c7205141258d8895532d4c5b587d5168d10eea2794510401093621d940d04992a8e5398aa913ea2a8c5138a9719c3163c283420184020ec221dc0950032024c06380cf293609140ff923b06ca40cc21d8818998b2fd46778e671a9631cc734824904ea462a661cd671cd62db42378c9382f2421a541c17920f118e631c8c650c62323a126c33306ca002c19a8fd3044e33146498ce12826093413d870d1c4a20bc0c884670e3a07442018c970bda1d9c2888beb1c9e33945a38d3f2ae60924534c17921ed17b62f68c7c8e3b389466f81f726b61c720fbccc322d21ecc3d481f71466281453488c3150507de0fb851718d234f44618e369987391428b8a928bfb1d4c2fe8cef1cce352c71f83150d521b5a2fec7a90bfa230ca8b45fd8a2234fa2f6ce491aaa397473d8b5d0bda3882126c237047e17f44478cc3049933861998365001601e4649833306ca20e40058cc5066a089c670882f1a4220bc6a3800b03a2299c64b858b084d3386199836500160cd411b823f07d2049a649c653066a0ccc1b2903d0016331467082271a2609ec38686031a361b2c649804b00b2241a649c30d1925348666f890b26b62b5c6e34d178756392472e84d71a2d346e164882f09fa0f4468d81d10756491c40a4d1b93161df2417d3d9105e4eca68bccf91cf2355473986a9062a21e2689c33306ca002c31083e909f133f635e86bf1745338616e944e998b1554a1389591992159c2b6897d1e212f2e75b880e81c70d94008860704ee10447bb80e32a9a4442528c453228917ae2f58010920b04f448295008bd717ac1d5945517961a7c5284c8591ae37a217bcb631d0e32143428e731b66357468081e705d60bda617ccc515b92d2e5ca8b6b071e39a2062cd65172a2a9c5b580c51cd12bf657e8b1d0706347a373cce30dcd11462288a7292e336246178a72917f1374a06927d28b20df2439cbc5162a17ac2de849b179a2d2c34f880f101a25144768873117d1d463a8897099b3079c583494992923532665c6bd0d7e28c253ac28306e926864d086292299191653a8e4888d31b74281440b961215146a5431188160c42071c64508d2038a64fcc9f1b652f461d587eb0d921ee43b28bd098632da47278e6711ce39e25e8c61d17a2558c6d9461d96da359c8148d0b0c3a39aa5e8ccab17a250b45b14bd1995650b46ae8d01071e398a1ddc5450775155ea9d87e48413082403c4049a3c6477c0248c308413155c1f281ad10160822470c8e11889286e32986f8901f12dc545880f0ffe286c3a98bd094a307ec5528a510a3636aa552c4b7165e2a2c5528f7099934f940d64899a7da2262662c54518e5330eae18f7d024133066a98da9071633da65fcb690a9638ba2f0c69f0bc12bde26d8af709f103969d080e4997735845b48e4f1cce34147178061191132ce68b8d4d03ce2c02655cd6116d2399c7c88d04903f0c5440f46e7875638a46d98d5d1d0e2d8c6808e63193e1b9c7ce4c9f9aba0e2c68047699c4a12dc7148e851aba2d8c731868502f2114c3b446858d0a3a1264bce291d0a35745b18d011cc632140308e4c98af1af435f8d12828b05143ef86bf186916ce7148d5d16c6) (q (ReplayFast.packedGroup 6 0x3e3c68881b18a2e2d02071cb491a82396c1c186bf22e503162c481b0817f012402b8641284e337a02bcfc90476001c1b280570661026604c8ce50d4e341204cc6a90d56393a046c0cb0ae10186195894e8093018404e894f00920184005809d15c61a6419584f880c3012434c899101c60184046809928260c6c1478699017e15443ee95cf025102fe02282f70d3e22643018bc50db212dca2a8cc519562f4468b880504561e9c5d68beb11ce2b0a04cc061041e01242b180e3011a01143a8860306120c6c147869913220d9405f8123065a4364af889a501890236030804906361a5c16982d1013204a2030c0e3009201840f98e25011a011418e86990a9e1fb4841832b03f90236046806101c616ca046c06103e601149ec8bc501c6389425b82f703d617841e881ef011907ce0248699063a1a5c0f984a701320c6c4d641f380c2194c07182c9096e0a6c9ec881f1a2d0186071856303e60114507849b00c232ac09282e704560a9c4be41f386ca038c02486530c060c2418d82890d32264477981f3065a591c09c801121b2000c441848683e70d9407180490ca6180c184869913223bcc19690d90ba5038e02480e3013a07cc194894e83e7012418e80e300160c6c04e88a30d2e1a64121413f8e9e27d2071c04901c604fc196823f002a4d9c227413f8c920c7418d86970d32171c2e583f307c20f9c46d88cf0c120254067875f278a15c2071c04901c604fc126804503e6190c18e86971d9a1e3446a846511421bb42f783ce849b012409f80e5865a0ca4072413f81c6012409f80450d2e07cc32185cb0dda49f446a41f38d3207ac2a795cf0dda023419581f283d7011403082fd024904fe18e831b0d2e1a643298f850a46127c1f6860881c7012418e856301c60cb409f804511aa22842aa95b681c701242b1869703d6011407188d50c861bb42e540e38092158c07141eb8d2e18f41df852281c70c7418d869900ae011446a8de30dda18240f54057a6ce1bb4291404985b2504c16c80e300ae0934198849d00aa02740058049026210ec13c870d0ca6118c233830b080620542f690390a22383469f8e5104ea17f21d6cc61282e4062185c05701c60cc4005809d049a015416c813104f21c34024865308c6089c38e42fd8c72246a16cc05701c60cc40058049049a0c2c16c811507ca1c3430182fd082a12ec22242d9849a015c071833106160124005881705b21c3430184150d250c2e92d93c285fb0eb420c83ae85b3038c02b8331049a04c402a809d046e2504379428d85ce410213cc237166d07ee4768dbc834718f412e84c11f75038e071804900ae09340d18d2903f6237c4708637282607f647082032be212dc091964712e22afc6298c4711e6028c7eb41fb849a015c02480e30346194c02241a3861207cc30181a303f62b3c4708f5f0e91068e184820303e212dc022845d2c8e0b240d193c11d8a1db20d1cec51b8e471480791471362068c82241f3861249f409881f3008a2f146458acf11c207f43ee84b483fb048cb238a8527b22a941758eb683e749f41d982371f0a148c1f48608824b01146848dbd1a362daa071c0e300920934a0984b70246591c3298045093629f4a4e8c4d157d038e0248057049a57c410180e30c062f1c33d8ccb03e615dc3a894551549038e12680e31f3621c411b830681c7093402b8049043a0fa409881232c8e09e42ca93670c7a148c614899b114101262b1805700920274071856705fa0eb2071c28d0c06093402b804906620154386849d1686002c2aa8cc92be21cf448381fd231a038c09241fd875e0b640fe830a81c7229441c40498ac60a3402b824d024622bc38694270092083c31d9647008a119c071845114fa126c03084c30ace42bc06282e7019a124430d4049849a22bc02b828d0aaa01547e995f10612180c0248cc90e7a591c8c689110249012614686030612093445780570e1a3f4c02a95f1002223fc208918d07fa01149f283f7009122be02b8330851b015c126828d0016027419882370e0113d66218c33190e58ac60f428d81ba015c12681232c8e04fc27a864327ce0114228849b00c229f423280c505ce186c80b828d0bfa09d405d8b088bfb3fec2fe91b48c37470c80185fd88a6299a27ad6470246158c13cc309008a2f14a4e84b708a2126c5e6806114fa0bbc8018eb714ce150c407413f8c7a509a02bc24d04f204fc1b2800b00ae13d440885fd283a0f6c23145fd8c763b3227ad41309ea194c2018a0f00c217b481c85111c9e394480c85fd0f6513d632982f30e3a13ae66f822b06f30de428e850f14010de6502851718d10bce179851d0a1e279a179cbe30a2e27aa02bc057049a04fc1b2820100160bcc197903d07ca156c18384f50df23dca02bc279049a04fc1b2832f04020bcc02b88d7027207c4766864f07660c3430d4201a02e080412f4057849a591c13c8603065e04fcaf884eb00ae0494661818b20720ba41158951270645d20c5c955153d015e126813904f20b24b238603065e04fc1b2800b13162a241bc84e512161abc3f887b5151a08ac4a28dc715ae3c0c1e88ad9270648ec06680fd04be110402b95f9031622ba56cc00b2a46111a546c2c9105e3482544c2c9114a242c6e383030a82552a1bcc2c915aa4ecc1bc8dc692fb35845848d3904c2347a09fc13f06ca) (ReplayFast.packedGroup 6 0x182c66191c5051e0ba461a428f9986471417782d2851304940dc86f90ac63df40d3830906ca570c1688b1505122bcc61088b5196d0a261688b1519162f14147828885a731146de82e912190a3e1478ea3185e0e2c3ef951d29cd0a3e0e8828f188a0bbc5e542d183a22f34531812300290a3e17486651d6e51ba144cd3f1ace347c20581431d36203a0d3c309170630345d68ac31fd62fd413a817921f904960248655009204940dc8045001602740e6828903e2337c6a3828f05a21abc3f88379036225fc0d342d18d46370a147cd4719be3204352837903620e24aa88b4f296107c6766940d03e2193c09c8459119e22fa144c049024a0bca094c7dd025222fa0e6c5f3039a0fa4aee94f50d9614ac11b885283731964024417597ee14744f6415b8a3a277a092c5550cb20114062c00b013a299204cc89f26c254ba02fcd39167a38bc6c48d131c2d015e17785328093015c024800700be056c40486472826509c2a78099060220542dc80c5024a05d46728d0515e6342466b8cef287a1a2a0bac12503720a2411481750f4a30c2144caa70a2239420dcce7b045239e2092cd61194a08a46b240c5851e2eb204cc04902b620242a7853f0c8e509ca09805f0132015c5e2800715fa09e40dc812525f6080434f80c50b160c4c168828919ca4b2467742d19ac2329469f8d4b09ae232a100c30b1ab906e65d6828f1805056e02b805f0092001c301815b03720e6c3a182012b8604fc12682d119ca33e42888a2685a305dc55182d11c9e144473c42d18b120924856864508de141cb05429d9ac235546b382af1a7109367428e871ce63a046808ce11c5106e600389a1013206e40eb824d194a33e45798d0b196e152414e424d83ae1a7c57e89a1178a093413e93d928aa49f43ee812905ed09f634f89a10ef61f943aa87730f821ec458885d7062109365e28d611aca26ec4c3952e83af075c6ae41b997fe2e645d68beb17823a3c4fa415b8092001c0ad82450499056e024920f000e180c02f805713422f140ad81b903ae1a7c13e8af31a16335c65b854b053b0bbc4d9427d86ca570c862846f0486467c1248cbf0459090e12e8fd32c7508b6124833d16d21c146dc41d79d0a3a046808c9f100d06e657e89a1178a35846528b091aca357469c952f0d3e152c4c3415b934230345d68beb1586300c6078bdf0b161a2c72b8bf51896004202fc049000e015c34e8045131609143a1824d0402017c404864707a60c0429f8d4708ca056c0dc82f319be08b40eb82430c5605d43f583830361090e28e8a2283af339c67a8cdb15d6075c667422d8d3a1abc3f887f70f7e05d4385871316ca435c73242298b1616343f041d7a5fa23f20dcc229164e07cc6a08d511466353c69e81b91a65056e0ad81d727b908a617e8ba480bf012402b8045000e091412682010e86002c20b898b0d3a3c1c30195c300be090c66f82f304fa296c4d7889f0b164e143f887f7242614241e887cb0f7e08b411483b9279254bc41b899d09b21b3a13ec98b0e863c1c12186bf092606c6688851d0361090e02295c3040207cc12182d1174909363a1800b284e155432381f9072e159c30181390e021cf4019831b04660ab412682bd04fa224438c424d85f20ea40fec8910b09001e4c2834b1f9208ec00386ea83d708ec7cc8522831708ec7c2860906ca0f7208ecd8917be2cf408cc38b0e09038e31a862f19a902fe31a862f03de361c44e8e2c80af0124320942700ae07ac34c8313063a264436687431d9a056429f811d0ca6180c05f83ab013216f40c583bd01920934169876719ca341457984d7070621e205fc1eb063a01240ac86991322015c3208ecd0ca6180c08e86cd0a7e1d0ca13869d131602fc07181f303fa1a7417986af0fe21fbc3a9811881c7262c179824301c60b4414e8179139e58141788b40853b43ec843824905390b466a78d3d146609241784289851e0264a2a828905a202640bc83af054e365a1d7c1790d3e135c487836f0b120e2c6dc428f81322e641478bf48617398c6018b631d0234046898db284f309e46aa42fd8a1e2e820f5c0490c823b340f542f786ca0ab6007833104662b320f5c04900ae1904a1381eb0756026440a869f018a194c3a182010c060ef42ce80c9049a1d9c1698ce5055a2bca169c767051e0b4c16ccb470a222762169c69f0ece51541c188050f4e239c6188e0d055f1624283424d9cba2ffc5ae8cf91cf219140bc82ae819334fc6aa85111479031634f83ab009209340628ce519de32dc57984d702f2032431a862f19ae200468540c584f22bf404c83ab062a0a2414780c505a32c745a38b6909ae11a4b1540c581322bf413c82890d3e05e41538db9018a365a153c1e70eb50a6e0f388c4851f1a7c6048beb018a2b0a144c3151cce2d4c6d08bf504920e2c0f3834484f336ac72e8bff16ba05e4698424d9ac22eb46528b091a3e355412481e706ca080c1988fd3224907ae02480570c82509c34e898b017e1b3432987430a7e07ac1218b2303fb552c12681fd27d109362878ae68487336c28b8a1c83d714fc3a1898b0d3a509c0f582f30d5e1fc43f7875303e6046608c81fd0a3a34420fec7a11f1e11cc47386351c15046618a8119139a2d3436b8b3e82333e3c08c847283e714742878a2e83df18d44b941eb8a7e139444f87f114f6))) (q (ReplayFast.packedGroup 6 0xa3635294b70d5e51d414642958ad20d72146cec72c5602fc73f4129813e481401b8bbf17562e5c56085650ad22ff47ca8bf2813f011403080370092027c094818b83d6180c32084db0ab64db41b28991161e51cc8c69179047208cc1558acd0732212a094c129013e01240228061006e05ac301828d2782011432084db0ad2264462b818b1a1e338c708874509621a94a1f887505c24d6c11387fb0f25062e146869d0fca1fcc44f9339196104a604f8049008a018401b812903d6180c0c584db26da0d941018991161e451c8bc8dfd0c221f0a0c5c2ef0d8e18bc45d86af0ff21de41cf83a7129232cc0f3838b15d905ae0c580608253027c1778049008a018401b84db0ad226440c581290c0605ac14a8745013a1afc7d4409d813a326214ac2ef0d3a1a9444f943f0fe60a3ca5b86fd1a1e0dfc2588afe851f1af435f8eb5049235120b5c6310c5e3b04711889d19a1027e024804500c2027c5c38bb717362ac42a486bf07060a3c5d881eb02d62ee2147c631296d027e024804500c2027c0f5860306ca080cb219146813f01241478631042207ec34e80370ad2027c35f94b70fca508c5c9428f83f62e7c5eb8ab50e3e2e2a146c6310c5e36020fdc37f070e2aba0e6c63112e5018601b80610aca01140e68c8f1a16359c6078dbf110e3a341738b2a839b00dc0308565008a322c09281cd1b7207ec62241cd806e01842b28045024a0c241778cd30ad20d94a2a8a8a80c3073401b856900c201249b680c90bd507360248061006e15a4064881f04f104961848b8317fe2e645d68ac31fd62f04319838b0a92079c75c874680c3012425b80370d3a0184092856906ba073414687e510fa1e4435286af0fde1fe43a9877909ea3304a7392f3071633620e6c037039a01249b680c90a3200420e6c04900c2049434e84b71362073414687750fca1afc6a98c331a3a26ac583428d8d3a1fcc3ab933909ea39dc6af8b67051a36da0e6c03701920b22092c4b7177e2eac5fe8b970e3e2b02030c0370ad201840248309096e00dc1b881cd051e04943c8936d01920d9430383d6851f073402480370c5e4db40648424839b01240308371096e00dc0948823024b0324092412981ee2034a6e889d0d81049634e87e50fe6227c072d4b10d0e1a8445d842704563072030c0370ad2012403080e50421018603080e5809200dc9b680c906ca080cb218607228d018625b804900c200dc064869d0c66027c35f86c90eca1f943d880e5170e2eec5db884717622ee418a829481cb1a74319877b0fb24804a5b8b8f09622e2a064c4db0b2a4d9c503869b01ca148a04fd4dd1746027635e892880c312dc5b98aab16de2dc438f8b7c8093159401bc0490caa032401b809d0092196404f806115f9027e04e80490cb203240308037013a001c024865913422f1404f81cd0d3e04945b68e7d1b7e40a47494125809200dc04f80c924fa049409493d8824b012404e8037013e032432c8007178a268408e81cd0d3e04944958f80839b001c46f411d975a2c246aa89bb1ace357468f81e70e5d032604f8037023a03241c182d282ef2e640f98ac2823b00dc024809d0cb2001c04f81cd102a04741cd874302ee0a3c6248a72851f2bec229828e85a70b645ae428fa8aa25ba08ec007102a1a7c4d083ab28aa1b243ff876524f218743a1811c824b07c46de411d8d3e515408e812528aa07c4554828f02f2482c48e9080851f2fd408c8cee83e32dac60681191a11073601b8049013a196400389a10756027ca2a8d651a9635740e687431a71027e01b80490aaa07c457e800b013e244c53241f18092027401b920f0cb2001c2aa856305a60b44aeb81f1013e0a3c7358d0b16da394c814817909ae0dba147c09d241e158c168828e813f01242b18f7d0aaa002c53295c312f223dc43f809f1312129442a411d85a2047465b42d385a23df42328e851aba2d8c7318e29134e05e42298ea1222a1b9c532860a85a30b445a9854316790b462a585451c2d047618a869f023a2c746cb8dbd1b421aac2c5817909ae49c2147c69f0092027432c920f051e33945ca8af319de247c66b428f809219645e2869f0fca1ec43ff8555062a0a3c0058a65136e25e435583fa851f0c5434f8bc5051e1aac5f58b470232365a147cbc50d3e1b243b287e50f621ffc2aa828f07f62d2a147c69f1b7a36842c5921909ae365a0f9cbc1071e2fd20f8cbc52bae35946a5840b1a720736229869f0ffe1ea4abb4037813a01240038659008a018401b41ada4fa5074328940c80c349f43a1940d00c21c1a01bc659186e1d0c01b869d035a14fc52d93b3169e5374352889f062a1fc43f787b507f506b60d681b1070606e60f98a7a835b351c6e340378aaa483ca138641008a002c6258d4714ca00dc0dc83831e3606b20dcc8190a2e21b20d6d4270c820114005855514ca1894907869d0ef61fc444f8b9511ca237442e891f11c5049608e8cd6818b323c6b38b6d1d1a36fc735827502f20b9c87e409d8092195409281b9178a07440248c8b018a06b41cd800b013a07340f8881528aa04fc81c81770b160a261158426835b03140dc812506120d941018acf11c22c540d682e9092e44da0d6cbff17322eb45f58e8f1781069e26581c51d7903160248555018a06e409282890df2158c7be81a706120d94ae18873035a) (q (ReplayFast.packedGroup 6 0x2f5c5f68bfb29462df204cc1790a61022627683051012022443b407780ee2c0c5808aaf160a2b1c350936e80ef119403b851d13f228d44ef8a112aa228e203bcd4f174a34cc6a08d4d193630ac6a880498146114c124822b1fea4ccc8af40178072504c01b856504060d9426d899100723df432980451a8e119457e82790092005c100869f0b7202643fe807716a62b0c5b48af3163a2cf4b1587571259026668f8d391612352c6b281e714a1005e00b8fe70b6a281a024c04504f22bf46a383651efa286ca4e804900ee34ec561407784060a6c86a91331d4e05e41b58e931b4101260228d1f186a2eb458482e7017500e6024803700724db40054039806e012401c800b00ee136c90b8409159637a4642856f29361b2c017827b2c5a23e416087a3011303cc1d84039807201dc301803709b615a44c88f7d01123a2c7358d0b1ace2db4a448c0e811300dc2b48f7d00720eac26d899100ee16f42b293d90c06022404c809d1a0a2bcc66b8d0119f233bc1c1817909621a7c2c4941521f6098c213409d8b7a4f6404e8e2f16d239e474084b107061a7ca4a409da7b2180c12490fb1d6602745ae8b63055e2cf204ec5bd070605e472e8e170962525204ccca5053a3572044cf7d175a2b0c5ef8bff17ea27d40f284b102f2438488b856f256900e601b804900ee180c01c406b9c5a18d473f40398d3a159426d8569011226c404e80390132340c6518af100d64ce204cc4651efa02644c8809f015239dc28e8aa08153264412490fb16b2233428583f90e55027e6b18d5f1a6e3524229834c807315942b4800b1efa022404e809909b62644122809f022e073c9ff83d115c60fac34d83350b0e0c34113812102763aec01c817f1a0500e635280a91c5a00e473f40a9862a092487d8349119a1d543da915a813b1e7c28e845e81332ff428e89f2811315a426d856501a602240548099128e296ca1e815b023a02741c18ae915de04a4572411d95d60e0c08e415b9942326464d8c950253114c2588ed08133351c7be86a5013203dca588129070605ac5ab412982b6353a04cc89f0fde1d4c3528991049202645ac89af0a1652c41fc81290e563562044c5650ad2034c12280a9013e022408b81cf27fe0f444a3817f8d3a4ce415a87f115da327486b8ce8813b1a7408e809d0d7e1dec3f893391269045e00584db15ee205c09c81310dbe13cc2258117080a1daa08ecce719e61af42004089848a027c29f85691efa136c4c8869d113e0a3c3f887ef0fe61d4c3f2811d011211cc094816b8a3a274a094c24902510226044815b8a3a28da044c249011243ec0e7851d20c2067c4e1411d8f6a136c4c885650d3a04742398b572c0a04a6392836921f504762b28d4d1a9e456c04483d1039e4ffa04fc6cd0c82027a069c6310c5e117c28e8e18815307340548b93170a2ab4350838301a502a60e686a501520474aca8383024b14744de411d95760e0c5d240a9842202a40ad80d384221b4a054c0d317d9027e00584db27ee52442bf8131039e2b8c3b1811680ef0124005803700ee05fc122805e80ef00ac02f406198220e04562405f8016136ca00813902623c9c344404980ee017c02480611b7d012603b920500be00dc32c80451a16359c5b680491cfa0a9c0bc85691cd501de01b809f00ee02a408e856526da0d9410188c519790476054809f00ee00dc02f865913422f140248afd26da0d94101860b1d86451c4798b2e815300dc02f80770cb2027c57e80a9163a36f46d98d890a963e04a9083d5044e32146bc40a9806e017c04f80770aca19642b48afd01521a7c59840a995fa2f14244811d01520bbc9ec877b0fca07c437387d90f62162c33585ab038a089c64240a989122e645618c0317fe0e2c7b6407780be00dc0928049013e01dc49780a900be164c01b8a0707862f0409482e9188901de02f803700ee04962c993f5221a0cb44844077824a027c054805f0b2600dc024816b047601dc4c28a0682d70bbc094c30927b2575c5e2859315fa242418d817f034d049604f88b100be164c01b8049024a08ec50380768153196402f409f80be018632c804480bf00dc04f8afd00be40a47458d0b1ace303c6df82490d520c542b288870689017e04f8afd00c200dc02f856501ea05dc0548db31a3e36e465b8bc10d7e1aa40c5827c815300dc04f806100be15940bb80f50c9a2bf40948bc5134204740b581d70d3e02a40f841778ad251520b5cac317fe303460185490d3e02a605487ea825300dc030805f0aca027c57e856903d651541d582010d3e18bc364811d0eca062c0bb405f80c203d404f805f1b1218c458e854b196e36e43548bc10492347c35f8afd006e36cc2c48f8f084e136c3e082270baa02fe46b83f92b09017e04f8061006e02fc02f80f584763f2430483b680bf0bbc57e848900be32945798cd71a021afc2a5869f282a12c42b28cf880bf0bbc2b2856927b2122457e82790756080402f84b10e6d02fe04f8afd00c200dc6048b99175a2f7c1c583150c6202fc325823b02d630342c7836d04e60b0c15f80f52b1102fe561854b175a1afc57e8c030d3e3e7496a856903e5027e0308037008a04a404f85650315027e094809f240a011401b816b051a36dc65a8d1d1b62253435086bf017e52c2146d2050aca26c414a828d1a06335467f86a11229) (ReplayFast.packedGroup 6 0x20c34a8005062e0bb4083808309c2137c0028317066a2284090c0cf0ae1041e0028083020e0c5c32b86950ace0c8c4208006820f041c00280830d2a159c19180770a6a0484092c64f284d048618b86230efe196c4204107810603f634a89590aaa182427e80fd0b86509a07ec77f0b8d020e9b280fd000a01dc0838083000d03c659c801081070c5ca199459277e13e427b805907ee1b2c12081210bb219742f2865501e2112404181030581041e002800724863bcc07e83170d3601dc9df84f909ee0f0402c83f70d96169412084150242194c30180f10892041c1604121a6764974160411d8ee6213a083c81b234d04162f3959e81fb001418b869b01c34efc07040f584ee034e91d80fd01a5038627c85bb2b35034ea918440809b013491e808080ef001403b8f470d1e429c18b835b0bce115a03bc005062e0cd410a962d00ee001418b83350472085404b888f000a0c5c30f869a80ef001418b807708ae3d1cad8835b0b0602262cd894280ef424c0028317213e1a54003944f01ae26d2003c005277e566a002c007000a01dc2b2953e80ef001c2b4800506320dd4002808900ee0014ad7831928120a0c003836500160ddc2b790c9031a481c90b8c6681571824635409da7e6319a003c00506320274a9295650ae2001418c8007013a55941ba800b29ae156496f82d50ad90276002800700ee027418c837505620aac05583b081730bcc09f40ab83b2509c7668570813b0014a028319000e0dd403b8281001606b4044c31906ee458c1da407786e60012039c57d1e9e098c7b2401793e612c44f24007800a001ca988016808b0e1c74940178112027400380050632535c00b80d3055a0f7ca0e40178112001c2a78809017202741198077008a01cc00280e12b5e02ac1018603228e125c00b40e1800e0274069c32f281902e62b18006814b0c2467540998ce2041447a407780e6001c002831901124fcc32081890396026411c80768133013ca024089800e01cc37b809c80ef001418c94d7239e0c3429d862280e7001418c94d7000e027419d823f06ee062434440079346001ca098072800f0014052807329ae001c7e08306800f001c002831906ea022403b82152a89022600283652881001e04c80070111026600280a500e603d418c83752a8a085481e88d280e700140398099014a3f04055c31929ae003c0988dde814b00141b295ae813301cc002831901320dd40448fa7013b55140024089800a0224aa2409980e60014a02800501124f4c10a865900ef0c6403b83768113001418c8593046e1a6c32c8377116e481a041c30f0f4501de45b897680e7001418c83652b5e01cc03b880902ba0dda03bc00506320d9492595af06ea085432988d280e700141b295af2be20c641ba8243249601cc11d82830556180c783804505a2531476191c5218a467c109846f045a52f2039c00506ca492c18c95af06ea085402a879511a61654310869a80bf490c9ce4039886a53ba00bcaa3154d001600b95e1002e00e40558017007202e40698083000a1cd408e4005802e00e404c80890172034c041824500be0a4c0058195026e15749fb93990e6a0acc540860307a22b8c1f583db00ee4f8420e824d044e3f4c15b82bb006a00142d8963d1dba041c3de803f0e7e04ac38186ef014a01cc07082708107002c3258985010608ec0bd87bb0139034e00b90b7017300e405c801681772eb45c18679181a09d48de40b9826e15744bd80bb027a02e40658193037d02e605c946301a5026600b8039013202aea10800a813302ac32a801700720264055811d801604dca3f855d2732196432782b31bd60fac1ed8233025d045e3cf86311c3102ae04480990072005c09b855d273202ac32381dd017604f40c980e5a9de5404069c051029902ee13d88d68157002c9cc86250aba04dc9fb898b048a02ac15983d115c64f84113877c8157262c35787f10fde1fcc3da875303720bcc1bc86bf13161a741c08dc701ee1f9c1249019062a0d241a394610286390204ec23d279e06ea04cc97b002d0226055801680ef303c5ef8bff17ea2fac3f48c0c80c30dfc3ad405fa5f64392024c1ef039a300201cc9a3002d00de0bc8612802f00e401b8565009215a400b40498032031ca4d86532702081491d804506ca24bc48988f70dd2215200bc0390caa00e401b8f7d09b615944c880170016017c9b6865308ca1ff4044811d07f201840bb81d1009201dc5618b6915e62dac56e8b630b1e027a03bc0770132341466b8d01075a308204cc0771c4a351c04c809d18ca323464480d318e50276115809d0b1609d404f8e2f1cce05e4a50409f8d5209243c19018813b121474440999c523a047318e850d0a0924229918880ef19e45fa8c0d01322e0a024cd391ac22eb46528b091a9635946ae80491869018671284651a8e159403b809d017604940728061013d039604f8ad5059a2b5a05dcabb15a602ec5aa409d8d3a38946a38f7d070602742a487ff0f52027c0ba851d0153276c4f889e5118627a204ec09d0152039408b411d907e319cac24117999e339c67a94a31831039605d8c7718b631e463840d38492114c53440bb845602ec13a91690f661ea41c840bb844239d43cc942b203102a670c8e5518ea39bc22981790332440a04fc09f14b6039204fc6a5296203dc1668918813b))))) (q (q (q (ReplayFast.packedGroup 6 0x212c0628603061204c409c8953012e024c06380032476020a062c0c9002902e605c8034811f14141ad404b802a001418b84db0096502419a808f27fe0f04329805e811f00140478014817305441ad408f862e0cd4007940909b615a448493bf27fe0f0402f8f7d1dda254c06380d1061e4502025c015000a0c5c48480070432012c120804d80b24ffa025c01509b6001418b80e1121100560028317002a012ca6b84571e8e1a44ad8835b04aa0df2025c015000a012c197831702622592025c04b2826012c32a8015000a0c5c02586530e0e195c047825b005600cc94d84ef09e2094402680b8813319cc04c40b9811a1054929926b0189013632b83170ace0134a9184c91f6203c2047c005062e005409880b880ef03d434d404da4b642bc47f404b80961d0c0028317002a01dc348804b009a04e409880d3044e0cbc1198353159a3f7c06380cf219a055c44081ff011e385441a8845109a414440c40d3800a46bc18b801500ee1a4409c8131009602ac37f86e504aa02e6b38835a8157025c04980c701a2266203bc04b0e860054002831700ee001418b801500960134055869b027204c407e8641061a025c2564077865e0d4c1aa945d01ae009a026c1390262001418b83a301aa0f12025c0150272001418b804b009a0cbc29e404d800a0c5c00a80770d22013405c88bf02121be402580d30d2a1c54090837c8213196403b40d3800a0c5c34d875928b24a742cd95d30a4e00443058481099e1f3a05cc005062e005403b8691009601340a580d30d2a137427886590df202e412a8715020f0cbc1a940b9896e0df46b480b881a701dc025804d000a052c25b8015027204c418b869b1296166c93e84550173235409f84eb017101de025800502960134184801502720c5c30180ab26be01dc94e821c8157180c09c8005062e137c27880d311fe02aa069c0d3120d01deb23909f025d012e002814b009a080c00a8131062e041c03b869129d61374278804b02120cbc4508353019e3f7c0ab808f106a20844268819107a07044144109802a04c40028317020e01dca7584f10b2601342e485f30439041eaf58f9b10e232e203bc015027204c4002831700ee231c3834077802a04c4002831700ee1a6c26f84f1009603f604080dd82ae0b7a03bc005009a005409c8131062e16544a09523018e235491d84d12b820fa4221404d800a005409c83170aaa037403b804d04121204008860b037a3b6c3e7404d809a01dc2aa86592ae101de0028317002a013434885550ac604e409894eb09e2012c03b880b0c9252fa03bc0150262001418b804d0d22158ca7584f10096135409c855501ba052c2b38157096e01dca7a832f1142031c46a81ff0d3a059441a884d243a20f203bc015000a04c418b804d0d22158ca7584f100961be42c985f300ee1c54083837c80ef16fca13404d802a04e42aa80dd000a0c5ca9180770c06013427884df018901363018005062e548ca129427009a4a74245868081bb1cf447f40c5888e31aa026c6030aaa001409c83170d3650941e083f7009a1c64a138617099d020e052898e80ef03740028567062e005409881570ac604e403b84f109be012c16f40778d3650942ca894107d2041a025d3671142148a01fc003204a263a016c02b005a169200ac00500ee51ec01f9413000a005401f864d241a0c5c19a82330472020c2ad807928e6223a00ac015007e083c025408181ae197a00ac015007e012e03c821c802b020c01f8005277e01dc34a804b0cb20054184831709be3f6c03c83f12ba6004430584810f9e521c246932d0251012e0028567007e0c5ca9180830d2a0c8c2b180771fb601e407e83f10c0e004404287cf24524e3416f403f8096195400293bf007e0c5c062940900ee020c02586591e0e0cd41198239044e13742708ddf1a8e024c06380d108aa0c3c43b84fd07a2020457e9247134d020666f84e50efa06e492486a31e1100fe0028317018a020c0258695277e0ce42b185671efa0c8c19a8233047250242708ddf0aaa509c04980c709fa0adc0ff871b010237cc21c815f007e214440e82ef105903160258655000a4efc18480770106012c32c81091c4a12dc26e84e1032204941018141044e4ccc05c812b02b64f6420180c515a2209c34f8c6c82b7337c09f81b10a9207da092c04b0cb2042409241298022182c00195871669042602586550106076c05e84dd09c2064426f8005277e04a4101804b0cb20c240a088a110d2235410e80b9025606c42f982e7209900fe8359007221642fc01f819d02c60422094c04b0caa020c00293bf09be13842aa895902522284063847c8253020c0ed895909c200142b1804b00ee196434a83170e2a377c083c23511a9012e0418005062e012c19a8107046608e426e8121111d041e025800501061a542b38323062e0cd4119823928120a4c9df83390aaa223ca1384fd10120aec06380d1056e013430181ff12be057c3fa881c809704a40838005277e12dc04184dd0096194c6a38e25000e089c41780b9025604fc20187690d3e17b428893451b2d04fe66f81f70a3a54841e340f5844a223a025c08309ba137c0948005277e041c18b8603000e089c10e804b07a204fa025c907009603d209fc2c9105e12dc09f83ab04fd04fe25b8cdf06e24924272412f800604ae1bc90388253) (ReplayFast.packedGroup 6 0xe6c3e1406592f623ba02dc6bf06ad009600c802480a32fe4603824b17b501363ec824a807b0bbc691403982a20d52016c57d00e63cfa00ac4db07c6572c1fa83e3097900362a39414800f18c43198c5a800b1ab4001c003005a54fc0168005000600e42af8007299248dc0a54007800600e49b88007000a0c5c2c88015001a04b4099894b007a04b418b823300b61e5c1e5958e807b249436a82d5234e13c4250400d8072000c00a80b30c9a00142c8855f005a566ca1781c30466075410380cd001a03fc08f88a9270e5a2200ac003026e013400a8005062e164400180390abe00b4acd87890ad204f4047805102a600f2026c00500060c5c0258003026e00142c880030072157c01683172b3626e4041827b027a014401ed32d06b500e6001947f007200f41198239000604dc026405f811a0c3c15f4039800a0c5c001803900974f844bd86f6802b00140a5800700060c5c00d812d09ce0054acd4039800a0c5c00181370aba4f844bd827b007100b6003800500060c5c2b3865d005a535c7a3867728f6159407681830cb2086c18f81491bbd00b62b1802d0006001c32e856728fe2302016c083000e001432e8567000600b401e827b0096158c0c9404b8ab210d4933824100560362016c04b0059001e0028003062e00f400394d71e8e51ec22b8183042a1e5c1514007800604dc00180650abe001c01e8005277e026402f8233016650bc0e181d5040e033407f82911151017e04c8005277e000c03293710112157c003803d062e1c3402f80810a6e531a04cc565007a00140448317000e0194907827b0006159c9b880dc81130194994800280cb000c09b8003007a019404180890e6a09ea044c0030aba020c001803d00ca202437b803880cb000c09b80650111023e0c994c68113000c2ae8083000e55c2041c97b0005001e0028317000e51ec22b828328ce023ca5a4007800604dc0019387000e019601e82330472000ca3f804d8aba131a003c003000a00f400386f7000a000c01e800704f6157401cc039027a01443374007862e541c11d82370b2a001cacf869b02360d6a025c27b0ab204dc37b813d1e26039201ec003000a00b618b93e0804b033c04b80c701a2257c91d803e804306f43388760802b53ac9af40078c7a4d9c4c1400380060014a6b8f47002a0c5c01081130bc651ec7a3831728ce001c1ad4021800a000ca6b80151e8e51ec18b9405042a00841ad946705b6413c044828b047224dcae6803480433d1c003c569238d000e00a8005005a008400386550005001e18b88810a0a179a001c021000a0c5c00a802d04aa000c0128239007a444c0038fdf0096095412b8317209e24242b2837d0bd2177406394830c9a13444c98445010500960018005002a00b4010800704aa0c5c82791af01560df2001c00502960c240109093000e00b412a8015062e413c484856506fa00942ee8203012a024c001898f1172216c46882ef2099012e18b8f86807b19040a74007800a4efc0168021002a0c5c48480070ade009411c929300960d444b18569031d008601686550042001418b8107000a005418b802d004200f411c8233209e4efc05c804b812e024c06380d1061e21dc9fb403d804200b400a8025800a0c5c7c384db26be04e40264021800a46bc0168015062e24243e8859f0042003c46b8ddf01260bec0554021800a46bc00a8565040600b418b89090b3e161c26d87d1007a413c012800702720df406385692b6648ec01f804b0bee0084008941311f612dc712851f11a9012e305936d009500fe049803e8097031c25b88d509a22634ae083d10e4500f600a8005062e3e1c016c02d002a001418b890909b6087c082402d800a0c5c0258107014a0194025801509b604e43fe802d0c8e1d0c256402d802a0014032856f0cae029418b8909015e00b406c8099020603ec2b2856906b600f492a87cf0892004204cc0a5000a005418b8909015e00b40028317002a15942b480650096029405794131c4a591c8d784b70406136c3fe8d4712120f34091803d01322afc24b80bb227e44bc13191208133000c4a280c8807b00140328015062e0d6c09d80a5015e504c712804b2c8e46bc25b8565040615a46a389090b0e15bc09180990cda01b4366853f007a2afc3b484970d3e05cc3bd8710807b389425b8d47007a032406280a90d3a1b24a5887790d423ce2062c2e701531a7471284b71a8e1b243f594b10e421ee435081ab021e36d201ece25096e351cb2181752b2a02a401e80c881532ec45de8bb5108e14ba01ec69d007a1fac38887c502e602a2057c005235e12dc00a8565040602942b48d47009604e40988317121201947cd8941173a0e4c01088d50a3e219a052c65300cb012c0028317020e0192041c8ff058901960528005010646bc0558015062e242426d87fd018a4db43268065267e0b0c29680af02a624c2062c04b002a136c05280830ffa290c15e8395019a197a052c005235e012c04180ab272a073c00a40838096001418b8107002a0314002814b0aca012c041936d11fe0044052817c8107012c002814b010600542b28569018a136c3fe8603178e32046a38309096e591c00189450ef61f640648c8f028a31f2064d4b10d4224ca062c083000a012c00a8317121204c409c85990b2e0d0401a4083800a052c0258015062e)) (q (ReplayFast.packedGroup 6 0x82c240803702662d14029805f010e00fc046841f0a023c2a046ced91e3a3bc414c810a810f3d84b118eeb1e2e3d9476a850106d650da02fc42b0846099c8e5405380a63d648bd8eff1e2a3d6c280899e80a710ac13391b0806f145401b8125007e2de45d982eb17d100fe0948f571b2900de0b7842b02d240ba012c00b06ca1ac40098af9001600dc012831d02b20c6c34c83650002004c01f877f26ea17c456f881324ee132ca06800b06120044a02865d04b2587c32c85df025500fea029277001650343bf865d0cb258b402f40378026249a012c335002704dc47f95f1065e000400583650026031c06794d703fe00ac0688259018e024c04b927701560c3c01f85f1004a052c4128829103a211479d8820804b024c4498831024222f2009c00b06ca1ac4005836500020cbc19585f10022004c93b88d702721bfc176808d11ae04e437f88ff0d3613c4010c5df0ec1004e005836500020cac19795f10be2235c09c86ff0d3630b4008868309de13c493b88ff003200841ba8fc1050a0a1c327801310d62322010c8d702721bfc34d84df09de13c461688ff001600942c28021097e159c46482530571008634d84df081a0bb4278813911fe002c32c86b9098201dc1398021006e014c4ef838b13b9014e163839d00a500de4e28a29149a290401b8a4480a72c94020841b1ec50086074851500422ecc1c58ba0804b10343c587608033002c4cb8018804303a428a8b8c8033044423f923080271d84009934d09310006000947f0002033ca6b800b0052056400c8085005609740638093012a07fc01089610f0e407c765885d10be0e2c4314021865e000400580d1018e008418780250c0a4d9c32f402180160d942929499000200640429413018e133404388311272144449f400180a60ca409780012826026c029832f025e09dc0008e9f08220084008409bac124d743cb4053821a026c029800b06ca04bc33886b080a703fc0a0812f0002021ca028adf2af21f3c029855b07e248dc9b2888f0982286c7b9405395be55e4a069405001658249ae819104ba2b7c1018b450142046c4098adf00a6501419a8653016d0286b02851b0141021e1958139010e504c98740ff81fe249a0a5c0e9029d03fe09780ff00020504209814b02a1053e28a814e82a315549b181bc81ff002c09785551012313c209814100021d8438d8585019a03cc07f825f02965014a06877f1436194c0d2812b8ec23a0c5a2812b02a2276c4ef89dd13ca27a485989f082a33d040a88ecf084615f20a8ca0313fe114c505412b8a2a04ac0a7c67f16f1052e19581390782083c1fb41499dde05bc0b18f04824304841634145a442071a08ac6e101ae04520a0c001002104fe4cd8460826b2e3c0a18be2825f0004302800b0d620d9208ac0ff061d021e1a7876080274a940da96468003021c09b8001010e0cbc00583650d6217ecae1812f0026132c23a86490d9a15442b8401391fe1ac42fd95ef08261d8400582030a4602cc08a941d0612591c009412f8002021c197832b0a46159c2b183b52bde155405986f11642532a074c2c700ea059cb12882b2c4d004e47f801301d2048416380bc824305c40b396252c4e0a9476440e994be297452a8a5718b2294a043c00100160d943588087047e08dc2db83290de5023604684d2810f021c27e400180160d9435885b501d2002c1b295c306960002020c07322e1000600586b10b8250142fd857500820004ab384b70ac63df4ae995ef082615541f7858503c204840998135025e28fa09acb45026a04fc5098249149504fe177819b05ae27fa09aca2504922a82099c9db13c2066c4f941218016501425b8309024204ac0978ca71a1a35b4ac18b0b1ae60924541412f825a26a40cd8775184a31447cb8c14825b2cb46fd8cc71a5a344c6f2412b80ea2d14455812482530bbc7b341259dd6058cb114121801602f428a8bb316f2066c5f440bd979e2ebc0cd8b7480030d2c35885c1021a1ac42fd85c10b6a002c1018309280a574c2d386ed07ea0fbc176869b017a223c7be820b0002002408389cf138e028628689ca80831ac42fd85752bde0484ab3848d0b8250142b18f7d0b6a574c20985a700161bb41fa834b1de601dc447830904e61e2c1058001008202844e089c5137e34bc4e1404193c6279c4f781d3137900060b0901f1d9611c4020800102c63b22090c6b10b8217ec7cd84ca823f27744f089df137a0a9c4f5411b9d96041c2108ed280ab13c42214039a526015411b80390a71044e08982e72515044e5bf82eb180104264f989db05d62782013c3172526009c11b9394820f065c86f81971f9a410a082cc6308363b4a01cc597064200e401a41038aaa07f207ec63328de543a073c69f0b01009e1aa835301ce009a07dc13514b103d635f86bb147103c69b283f709f102e61ea8f8080473cdc3eb8022816b02d405c40c5937a15144f440b9818a02e422d40ed8e1e245a072c5a70b5a16c42c4862f00d502c631b8288814b0a0c12780b1014a2402070c3030a921f4a064c325019103763bc81ec8147028c44440d589624c72069c62f0f3d027e2c4809e8193168c36140c5816a2cca00ec01d083902ee18b883e8173150442140b384761732057c23b076d02a69488002814b168417f40998ab23c3a047c6310c29022634f87cc8107) (q (ReplayFast.packedGroup 6 0x529434f8c00803302a42b280a7003222b40a78565014e1ad494c887b0972159c0ff80f90f0a0f94029402b8ac62fcc45680a9172e15945f484d70d56029c5608bdd00524a64a528c07180216242aa8567121e2eac18c952703fa224406c80f900a60f446b882f5005e1ecc0c6927906f61f541438c0a805302a42b280a70033006435a401b803600a200ec02b003900561f4801482331afc08c41878c625442061c383054d029e07f814f115a029c5cb856317e61af4001856517d2135c0618001030e4a6435885ff0dba1e2c6038c010a0620ec18a95271755030e0c487a1115a15945f4856317e6030c43d847917ba1f5432d8c0a8317159400041898eaa061e456814f014e15945f48b970ab22efc00089f30e66159c5d583192ac207d40fe40a786be000a022d275067201142898bfc808b49d42b48bf30d7a5294600929900921a7c94384db158201141c58bab2a4e0c64a5a80a70cbd05fe0bf801083074a1c39a80011f4105fe4bd80bd80162acc08b8baf040604cc0bf8011017a3e6a0bfc0e91792079c1c38549036e2f0c26584b10c623aa4022877b027905f63bd92b1027b1f6409e41178006042635a80c38aca042c00140bd80162acc008823b026602f400580c3175d0036258800c81a71b6c45940bf81a6045a057c05f021100e6a6b9609028d001e001800720ee3452003c39b015200140038d54804f0c5c1af802700720cc2003c0bf000e2e9483b80ae800f353ca4c8d4d0d6205f46998c9b0c022e9469388eb0f66002c3ce8731000e34f20bec0051aaa05f493a8d2682fb2e940028d550e8630ac115927702f902fe00186b5000e4a6400040af9466001c6a98d1505de326c69e81431a9e0924af795c321460454009908b0ae2578449e40079466345464d8ba509b64a1c57f893d070e001c6a786a9049202bc6a6818324ea349c0bf817d0f82089c05f964e815f529404594991a4e34cc6a982ef05ad001e68a928715fe0e1c5d292771aa60bbc4d487770db6060c6a685f11d7e52940578d33000e58fc69341839a2a4a1c57f83871aa62e944d487770db60bbc317866482ff3534693817d045630ac6a787b511d61d0c699417d9936353c0be87b5232e23aca098d3282fb092439c826d00ea28ca0bdc58904921754280834282ef1b24a0a8779095221841d341758e1650ac8ad4173a932000a013c35f0d6e009a0b5d5d304ee148a0b2c6b1000505861af91c482bf4f5ca25415da4ea002a0adc2ef20ad02960b48f20809f501405281b3009d00a6014802f091d05664ed89e1218227ca039d1d7260a01ca048c091094611b49174157800a2a5a0a9c00513e905469bb9018829f41dc001414b85d208ac27f414585424062067c0cf11d105062ae8137056504f6940839d0ccd04ce0018087810e1ac2097ca1d142e12c4512412d89ae3a62095c12b0846107c797412ba2a610ac79641298c66543a074c0e900050496943915500023b92090c55d0e81047e26d82a32aba0f8c172411382d205c41a19283074903a600880e91a5a0c6408986b70b260d7c48480008227044c35a411b863225ec48484db0ad216542da822309f1044e5e78dfb06be331c1248a612bde00040058d7701d234b400881b70aca15a46f78de503d215040898c5506120b9c7579123268a080c31293988227549c078865e81d30d9c0058bcf1aee046c5969291198e0e2c0748def14c2078c0898c5505ce0e943b987750eba1d5c883962b1bfe19646fd4113801635dc5e7801104764044325854d2c0604b2074c00b1aee046c9488cc707162f3c596837f0022079c07483a118aa1dd411d864b0eae580c08940e9801635dc5e782e706fe3e340748dfa823725ec0084113ac5637ea088c0ff02170d7c00040ff8d6a000a078c187014d03a6a89801081af044c6d88bb905d230fa068cbb903d22fda041d607010607946d240cf963607947b88da88157000c3588003066e0cd405585f900021b4405d40b79c2a27a44ef811f02f226f2055c31d0d32000c0558f5d000102ae2fc840720e902862ae940d2aba3f3c2708904813718bc2ab40978c521a7c7c095210fd60f4411387c51c850256791960926ba051a043c5fb002101ce251846d1005017e02f808713f501060208095012e098c03985011df9025e79f85011df502562be826904ce43aa049c1692045004e06b8012811b407c046816302da3be2046d01f0b8a3b8a043c2ef05ce2832018c031217642f47d98043217100c60b3803080bf0ba41738a4e80830104280909b11163c02029d523088500de2888be8806344f47ea9139008644ea012d5f314ed004e065830e8003002c1b280012a26004c00c855d0d9a0434aae94e12bc2137c2708059028a0fdc3ca849527a604f2010c2b70611006600583650d620094194822700160d940009277002617c400c8203281a0044010803702b2546400d803101e10086a06800b040617c413b9277004201641e083f701e21d0c9ba903d09c21e5424a848b27a606442ef811b13a227144eb89d5137a55ac4df4021a4ee3f6c2658020806f407c28a851b1b1a39043848e371c8e2d045f182ef0d3e1af4317953d0df900660058365000217c4012832904ee49dc00985cf1de640ec62784df0aaa0164366801907ee12542458743036a1c6c99682410f2a429c00881e101b6) (ReplayFast.packedGroup 6 0x135c7dc807c8097008c51885410006012c04394991475021e00180231462150402594a5003a163c2598ed108a601f69948a2c809728d40398a2d08a60a8c1e881a08047008c2b48a2e8047012c011803310521434076801c80e748844fc829726e228ea025c50d01f60072011c0730096166400184dd294a490c00e856b004628ea025c553146a012c4fc9221101228b451d84b1014d012e1498829119e012a039c5cf0c1a20a401a81852652169418e84e880e315546b88d2a80d3043c00240658a8e15244e440458c4e056a01cca47143a09245498a8f12d600dc502803902b62a5201cc2490b9e57bc2c7864702ea54b411487c10f8e0b8433986750f961cfc13791ab00e6183a01bc2e704560512017c15129cd00a60ab8a1d20ee291c0138029005e0e1c94389ce805f0bbc7c68771000e1dd439d87b723f254bc113804f152500a683b8a4705de19841248a0506120e1431991951f1a256c003901902362a3a013ca4705de198412485cf0716001c18c956127a60d6432f861905061b3450283090a7e0e14013401d8006007404380e8803b000c005802f13fa007450a80290021007600e8a5f006e28ac0788010806f28fc00282ef003a297c1bf8f8d0cb22972017c02f01522852017c66105260c2451f8339070a0014177801d14be06dc00895130c7a29740d186cd049214fc013ceaf01f900760178a15000a04cc074802713fa000c09487db0f6e54bc00e8010805f001409980e9004e27f41748003002200bc52e85f10dea0c240b0402f804e27f4002813301d204a43ec87cb086201f4aa18a2a804f002c0088027026603a40028a3f05de189c00185f114ba19943ed87b72a5e2854014c23b067d009e09980e9000a28fc17786270006260452e86b30cca1f6c3db952f06be285200ed51314b9006e26d8110802b001400a854b003605fc0328ab90ac2145455b401b802e158c55c4017a94a1554086947f026e2c7caf08329171207e4a7780a10f2a09ec0c0905e802b00543628555112e2f6c00b94a517b216242b18ab9021a04dca70822703f21ac447883d10b5e2ddc300872717621ef400c81e101b9005e002817f00ca2ae42b0851517a5005694c86b500ca042c2b08ab8800b00144fa9077004e00144fa8037067e277401780290032006c00b801513da18bc00e869f13c200e44f886bb0b16025c36489db2a7e1d9488389de8073009c9c38016806f00bc00b801513da009c00e82272a424e22017c01b13d6009c2a080388037009c00b8029003200544f6881d026e4a2403c8dd1066a279c1998227021627d435192f707a2538200bc0290032009c00a89ed13ca000c00b89eb00361ac403285f913dd005e4f2814f005e27c435d80290006009c00b804500d201c401b810a80e34a1c0134045803a00544f68029003218bc34f89e5029e00bc4f886bb0a8e1f943d88071004d00be4f2801513da00a400c862f004e007434f89e1008a02bc05b8559005e158c4f486bd02ed02de0148045015e2794001801913c200544f6862f004e1a7c4f58547002e03fc1af89dd09c6277c18c80690d7a54944f440698a8e00644f0801513da18bc00e869f01ce04f40ac4045a16e009a017c045004d00a60018027005200bc4f280458a8600e6af089e8805f4dc40134029804e00a42ac9275002a27b4a0d89f10b1618a4017803926e6279201cc17f003a00544f683d5035d00a64f5802f004e4dc44f28547005219544f7402f804e1af435d89e9106627c2014c01513da279400e86fb24ea05fa013c00513ea1ad4013800b02fe007400a89ed02160d7c01c802f24ee1ac44f889ef0d7615942b480b700523f1437d855b13c900e6013810b09b60d7c00580150d6215943028569016e0c642ed945922964ffc01c9404804f00544f68027000a27d493a8019253227bc00d89e50ab64a7403c92370d06276c31f829713e1009e4de854b018a507c4f2401d8006011440e8027137a15746ee8b1f29c204dc5c4836307b603b44f0801d070a276a022c00b13c20e1c1bf89bd13be04940014037802a27b439a9299008a27ba00ac153002a529408840158aca0052013c38720ee278200ac153294a05fc4f5881d0a1a279c26d86b10ad217c400a802720ee02dc08d94ab069628640594015a94a0a8c00a811e805f00bc81e89e4805f52644f6869f24ee27bc93a817f0d6a11ac31a88eb0e821ec42a7803701b1006e23585a7103a1984017804513ce27c403489eb0aaa1ac474b876f0e8210bc1ed85130036254a034c66108d6005c03480c081b324b44f440698cc200bc4f3804513e220741e893ff039e1ad2022c02f13ce0064235858900d227ac00b80c11da20f44229804480d33a5c1e885610ba227a2017c0d913e201a401789ea80d30064235801700d10366017846b003218d434f89eb0a8e005c05389e90d7a1ad401b9494814f50741e880c080d31624060812d07a20116a0e89e8806f0d8c4f08387070a26f485b89da805f00642b185550d6a27a426b8fb913e200bca4989db070a0d8c4f0402f8ac627a426b802b8a861af431a869f11b21fac03486db2b2500a6a9f82111022038200cc01917fa00a4074851b13e500a60178005181e00a45cb802b177e4db4022402f80322ff401b89f28057001483b8c0e805300149488c0e8033000c00c80290056)))) (q (q (ReplayFast.packedGroup 6 0x39c46d888cd0185012e005869f01ca1ecc3d8879d2a5a335467680e31259011e73f806b248d00a605a8029008e015c072804b0f6a1f640284057957a2e445dc8bf717de05e4061404b81ca016c3da8bb1009a2eda023c007174e2ea41718b9e805302d401480071d82011c02581751dae0bbc648404b993a141c69a40479a8a355c5818d190d7a0e1c9244029816a00a40418047009603945af8dad1cbe05e4030404b8f7a1ed43bc87d90096360c1258da480970dfc4d44047996233ec1778ed680531afc0148745249237f46578cf119a20bbc31880d480530c5412486a907b20d2200fc0b5044e00140048e15199600a400f92491532287c2838a6a8053289452780ad1541007600186b50ad202ec948886b29ae00749e5818d042e051a00ed38f2192027413d401b85de3e32008c00325221ad4000928700061ad41b182030022006c00e800b00061ac430292912bde1ad400083630096136c01484f901660cbc0aa830910c9007600d801d0016000c358860525221ad4000804b09b6022c265802927fe1d8419581a88053002c00186b10c0a4a4435a80011eaa16d405d8908803f00a495c401b80061ad494880010d6217c400d8001065e452c04a93fe8023000c35a836304064a4400086b1000a004400f801b81560cac00d85da803f000c35885f125221ad4000832f04ee0234167938e8023000c35a83630406002c00c80052c8602f400886b10c0a4a44000808b0a362f5a008c00325221ad400086b1001611ac25784cb009604ac7978f5508524542005c00301fe0d7c0b981650c0217d400080110aca002c00286530a363f1402b8bd717ee2fec36583d51d9a17445f6400b82ca19cc00180ff06be05942fa95ef00e60574047820300ea007c30081730022002c9c98069081e0cac74f400b86be000405d802d0836108c19a800b1ec63d341318f3c803f000c07f835f02ca18040008173002217d40478073008e23fc04295d3280a007c2b48f7d081e041203ac00301fe0574047820306be059430080010bea57bc03980750142012c16340a18ce6059203ac00301fe0d7c0b285f502e6023c0ae8dfd2c0e01d44e089c5049200dc04b86470ca61d34339822880eb05b400180ff02ba023c101835f02ca17d4af781730c020044000807301420b8403a815511fe219203ac0750a36012cb028ee68143000c07f835f02ca17d4af781730c02004404780a10ce6417428d9604814305cc00181650c02004407f835f00020cac0aa88ff001601a433e9626812f025c4df89fb03ce281204bc2651f3e2b22047c0030d62000c07f835f0c02060a01cc039152101ce07f800300e60ca41e0927500b25264216407d83c607946bf4073800649d407f832f00060d7c9ff800080d3000c9cb9277081d015e2ad914b09b63ac4a48404b887a23fc9ff402ba8fe0502011c16f02e205a4834913d256e42f2005c32b07820d7c9f794130036176c30240098016002400380030aca1ad408583631c2a332400b400b8012001c001800b0a4a28ea005c00b0012045c003400b8012001c2b18a310006529494c8a35146e002c51784d7199200ac516400b8012159400340098006008c4e18549009628ec03e80f51472189c04b80090ffe1e74005801d2532529451b8a35000a026ca978227067e2842005c07d01ea012c51d8a390c4e008c4e18549012e00243f586db1e6d00260348a2f012e012c51d807d1472189c01189c30ae6000c34f8a35294a022c0058009000a015c5144069812e012c51d807d1472189c01189c3000601a434f8a35294a002c00e8005145212cc02b4069812e012c51d807d1472189c07a80231386152400187e50f62143400e94a5146a01a44fc807d01ea012c51d8a390c4e008c4e18549012e1fac36d87ff0f523e043a18a2d011e01cc51b40978046025c001407d8046000c03e8097a0ee385203ec0030d62000c35a8097145a01f451a85ff0116042a04bc00300fa28d42ff816b0ae6012c001807d146a17fc23584cb147618c400e84b3000a17c451b802313861ad402b8a2906c22844260824912763d545a2407d809628ec001869f0c5e01f42fc8a37000a021c04b8ccb001a0bbc05340978b12012c51d862f004625d4a0e844d07a21f243c785a8810f40f4516407d800620a400e807d145a143435a8a2f039e452a03ec01d009628ec317869f0b4e008c4e1854908d6034c3f5847b1995012e011800300fa194c025407d82ba3852025ca39009628b401189c30a92000c0b285fb0c0228d405c801c8097008c4e1804b1c2a000c32a8a37207a28e42c780f50a920014a4c8a35016220044fc404b82ba000a011c02314724e1c001804b0d6217ec93a801d0a1a0484517404b810e000c51d804b00fa27e404b8a2d0142029e83b8a28814318cc71e82eb001a15a4665409780464e1c51c407d804642dc51c404b945e012c51d8023147201f49c38a2c80fb01f451b80231472000c2ae94a5146a0014a4989f92032091c0c3407d8046196451c402380fa008c51b40878d3e25ec51a407d80064a6400e8087146a18a404b922113f201a43da87d900fa195451d4097810e000c0398a2f25320482043d513000501f6259866b05d20012039c0032532012e286801c8047008c5188541009628bc26b807d146a01cc7dc8a2c80fb008c518804b145e) (q (ReplayFast.packedGroup 6 0x1f643ed873b04e2008c54c8a4b070a341a011c06d005e008a028c00b00061ac494886b506c60044a5285f9002600e400f8227065e009c0148037059200140288bbb17b60bac1c281e901a90146002800b00061ac494886b506c60044a5285f9002600e400f8227065e009c01480370592014402f944b17722f64068838501a9017e3de87b50ef21f64a788f4b176101460138029003e089c01c80030022529435a83630016035c030804da8961ed40264037806e001428893ff16f100de164803718ba035c63f8c1b008f47e47a5873f0fc500de01b8c5f1412310425882ef03d24c74a708b28806f512c3de87b50e7e1f64023824904d600dc0574047982e21bc609403784d60bbc28893ff187500a6013800325221ad400894a5003e09ec9c7832f044e00e400582c900261ac42fc8363003200a46438c1f190650b429487b2805300a46d88cb51b6e293c124809f202a0fe40368443005f5454046402985ce00a454e8e7f19fe248ca784029870a0b9c0148e2d1542151ca788d070ee500a601b8717049207a45124027803e089c01c80030022529400582c90d6217e435a83632522009c0148e7118f639dc67b896d1b5100a600186b10d6a0d8c00894a50bf200e400582c9003e089c013802905d20142014c0030d621ad41b18011294a17e401c800b0592007c1138027252209ec9c7832f0612004caf7802f005231dc0af8c188053256c014402f99e22a3c736824920ba058c85140298d3e512c2d58e1b0d1a0aa4a708b56804f002c00c802917ee0a7c5fc401f80061ad41b1800b0612004c94886b1002217e4af78047029a2b7c101801f02aa017c0348027000a00a4b218884804f017c034800325221ad40098adf02aa002c1b186b1002217e4af78309008e053400f8203294a219454792b9143a291c013802f1409017e00192910d6a004c56f815500160d8c35880110bf257bc1848047029a007c1018039294a0b24039886500be29b44ff889514d501ce10180052c86018444240698016000c35a836325221ac400885f92bde0c240238013029a007c56f8155024600e4a0e80b52c8e080ca5282c9096201a40029643114e221406b869f00e62dcc5bd86bd02f901ce17580df156101a61018865058e017c1938dfd012e1a7c1158ead001901865bb82eb1761011e023925300fe031c066804a80a30bbc61e404b80061ad400986b1002217e4a0e800b0cbe073c2b8404780262b7a01dc1d92bf500e600180130d6200442fc800b283a4db481e80810ae100a6a7c8b7c804b0294845401d8d7a4d1a009c01107ca000c94886b500260554195832f00221ac421c842f087a0f442fc95ef294a105c1b1800b026e13c427982030dbe1a6c36685870052009401c801d05c203bc16380471df2422c844803b00f6083437187290c2e08bc149864e808f04d40b485111e5e12c45e9401d910a000c35a83630016007201cc6250406590c6fe88650b520b844ad40258052000c35a80130022529419584f30d9a1894278869b0b0e1ac421792910dbe04dc0aa832f087a0f442fc95ef06c6002c00280471bfa009434f85a900821ed43d882e106121f6432080390e9a3d2c03286bb14821bf44e44047800a00a400186b500260044a52832b09e61b3431284f10d36161c358842f25221b7c1b18137040605541978439087a0f442fc95ef0016014416385a905c20c243d987b50c821e743ec803900963d2c0978f692a5e29ba014c0030d6a004c00884f30d9a1ac49488363026e0cbc21e85f92bde002c00f801d86121904521401380064a4435a83630d620074009843d2b8600a404681d9040e03cc23b800325221ac400e8013087a570c014808d03b20c64a9285708053004c0019291003a570c00886b1087210bc2fc95ef294a1ad41b180050052011c5478a9914f2287c5248249008a2a6c9c38a6b096242ac28091a4808f00a41e880470c5e1a7c00280030d6200442fc86b506c64a445488a2114960bbc0308f6914da54cc2a3822709c65014004406180f20042023c0290c5e00141e880030d6a0d8c9488f03008e284c177895a808f00a41e8862f02ea0012014c0050026000c35883d1252200442fc94a50d6a0d8c0058a25149e2a745508249006e2834910845f02e9004e0019291003a570c3588011085e10f42fc95ef294a1ad41b1800b04060234002802900a2004c53f8a25008e2a82028ca9914f2287c023c2492116140489440138052004c11380030d6210f4948801d2b861ad41b18203011a0014008843907a217e4af7800b0c5e16c43da87d9009601e4023404ba25a3cbc13386688053000c35a8013044e1ac421e9291003a570c1b18203011a00441e894a50016033c6fe80250c5e16c43d987b50ea61e743ec8028808f18bc7b48175025d00a631780290af2198a014c00500064a4435880110bf257bc35a83632572287401386a902f5004e00186b1087a4a4400e95c30d6a0d8c101808d000a004421785f92bde004c16380410049004e001801d0d6a0d8c0058013281a15c200ec01100061ac421780bb003a0cd200fc2030032033c163401d80060044a5286b1085e02ec2b4928725220f442fc95ef0d6a0d8c0058227003a136c03c89090a1602d42c3813b003e00a400c835d240a011c0258d371946356c31a81748097002c0258b6119fe) (ReplayFast.packedGroup 6 0x48c4019841508c2004c00c801b004a00744538ab900921a7c00f817712b60ffa00fc01f15610076453804900320c6c06b801d00462ac2012c0070aca000c07f86b1021617e406380710066105406580cd020603e4079800b246213142aa81f929260af47e080550ff9008e18d801f070e007200fc69f17762ed45d88b870d4e162426b890f1f722e6c0648bbc803b2ae42aa82eb1f02007c46c801d0d7a2f5200fcb812926301200ec05b01122dec5d18a7517e1006e5d98bd317c22f9c5f28ab7070e0222009c02d008214843cd878112ae019a008c00301fe1ac41b180ea801f27144e089d70036274a006c00301fe0d7c26040078016000c35886b506c60044a5285f9002600e400f800d017e0074015941d001e02d400386bf00460dfc1c58027004a2fdcb218b50804f2a44736808316a100961c5837f1e3e1c943ab87750c5a2d6c0bc8e5a8047003400780070006004ca0e801f00563df435a83630406007494886b1002217e4af78a47176e36945898d99049205e4867816d02ce40dc0aa9078803b000c948800b001a33dc35a8363195a2e3c1778011294a33c434f8a1d007202fc00f80130056003c52d8aeb000e11cc08e400d803e00e4009800325221ac400885f92bde529435a83630016003400c801d19fe32d45128cd51a061a7c071858903d2151c015941d001e080c9028af11efa0d746768ca3084e41040bc8263219d0076006801f0072004c0018011294a1ad41b1800b003a117c5388a4f153a151c015800f0d3e033c0148008803b003400f80390026000c35880110bf2529435a83630016009400e8e7f1c5a01ac6db869f0a8e003c0148d5e803b002c00680190492000c35a83630026007c01280230039009601580ce8047007c009800325221ac400885f92bde1ad41b1802b0406009421f933b086e44b47e8804322510076005800d003e004c00192910d6200442fc95ef0d6a0d8c0158203019e449a006c00d003e004c00186b506c600740159642803b0034017869f002600e400f801d0016000c00894a500921ac42fc86b506c6008c5dd802b283a003c5588bb517360eec1c18123004e2b7a017c01f0026000c00894a50d6a0d8c948802b283a003c02b8ba680471a7c01140298d7e0dfc7484023804612c40098039003e003400e800b00060044a5280490056507400781fb19fa4a02013d41d0d3e089c19782390466026c4818126801f007c00980030d6a0c64a6b800f004e0cbc1198126804f535ca93886b0026012c56f4023802600e400f800d003a002c0018011294a012400286b10bf21ad41b1929117b22ec45c58bdb0d3e07a4015941d156a2f541c386bd01364ac4113838b15be2e7c195837505ba29d432f401d80560842006c01f0072004c0068023003a07a40f3802b13910076011800d003e00e4009800325221ac400885f9294a002c00e845f14da285c53580450d3e00ac53789c900ca04649ea8086803b008c177800d003e00e4009800300225294948802719a21a7c317802b283a296c5728ccd070e00744274027801a007c01c801300061ac400885f925221ad4288802704922574704802b29224ffc11884050d960cbc0988139006a265425640278026000c94886b1002217e4af786b506c6009c21f933b086e00ec8968fd12252010c893402780460bbc006801f052600e400192910d6200442fc95ef0d6a0d8c005802503b2045410395151e92036c079919300ba044c0378fef09560e32012c0251e4205540b790468047003401c801300064a4435880110bf257bc35a83631b0632a45208249004614446bd928727fe08c41018155086e0092011c0030d6a0d8c00680391482007c009807d00562c32006c00d00061ac401180270962007c0099291002217e4af794a50d6a0d8c0158203005232bc6fe8249225a14442198d251b1d00a600186b506c6004c00f802b040600343588023004e4a4400885f92bde162401481e50a0e2b82014c6b10962151c2bd84b10f561eb43da86db28963d2c113826305c20b1c21f912c804f18c400f80390026000c35880110bf2529435a8363252236b434f802b283a020c58b8d9d004e1eac86b8d190a220c646c88909001e136c9ff832f09061b7c7e083c90b49009e25885470af5008e258854710de07a43d7400d8a8e18c400f801300061ac400885f9294a1ad41b192910016008c113800d1532292c510869f05de138c0138008801b000c35a83632522092c3ed8757001a287c52480452c562a6c0278008801b000c94886b506c6092c3ed87b70c621a7c2c4802905de00bc00486bf06fe0032017c00b004f549c027865e8047000c35885f9294a1ad41b18023004d00a6a968a12804f151c3188a99149621bc3ec8d07070e00ac4e940238006529435a83632522013450f8a4905de011a00fc0390026000c94886b1002217e4a5286b506c6002c184801f044e0cbc13d938f004e00a401b805105d200bc02f84b1030e1f643ed87b50e76512c13582710492008c50f405f80be290450b896d14d5017e174805f1b02052c654405f83d253c438b877512423342017c0290016000c35892910d6a0d8c00894a50bf2004c01c801f044e0cbc13d938f004e00dc02882e906520b24184802f14da360c711838529e2256c3b985ab1a0e161c17680f6805f0ba42a384b1030e))) (q (ReplayFast.packedGroup 5 0x1ec434f838705de25a200aca4905de2a72006c00b001e0004003800301fe1ac400994a508be00240028011065e089c006836306be158c00a8019003650b442281f8803700140088227000603fc1af800b0f7a1cfc135824912b6289200cc84903f1005622f822706124ccc00a8a99150e29b4504869f0d7a0aa200ac015049209ac7f7873928521cb200aca17143e284c13089f68027000c0848006801f03fc001800706be4a640c540018006001c07f80110036031c00086b1065e002c302800f0196031c77980712756085a007c00b0006001c07f86b10036031c00086050ac60044194813f065e006400f80db019a002400683630ae63df432f85652a46004c00781f90611004e20b844326764cac00a81c90039003e003801b000603fc1b18565018e0004002801900220cbc11386b1001a002c1e8843d0292003ca1381f9007e035c3128619004a16c43de874b184630cc68e80a31a6d0026002801901fe0044194832f0006001c358800d06c60d7c0058023087a170402c83c107ee15542fc842f08721594a138ef300263f0c01084e12756031c3cb81f9042a085c25b80090292003c01f8025160e00f457a4025801e0094133816f01250096774836b1e3a140477b400f90ae41f2004c00f0011008e07f8011065e40ec003401f83be04040464015a656497413b84370061000607f80110652000c358835f294a16dc27d8000800b006407f8011065e000c00386b1000a0054046843d207500767698b3b18c6041c03180430596024482a8fca803303fc001800706be1594ae14015800e159400380050036040400880ff2656078406680030d620cbc0658099018e002c00c8329044e0d8c1af810b294a17e4a91844307a23bcc03881f919924eac4538015042e052400e8b9b03362dc200ec6bf003a2e441c58bb8803b492400c401b800e1554009c0ff00220cbc00180070d620d8c2b2903b02160f9421c80170e350046001800701fe1ac4006836306be158c2b986ad0aaa15940868c4f0216105c664801b0e36077c21c843300225094ad58013003a535c4c7885911362234a5c8896803b03fc00180070aca042c3588363021a155400d871b0872509434a8adf02720cac00680770ace259a00dc003000e159407f86b1021617e466494a5082e0d7c627810d001a0d8c2b1857300161ab406380cd01961314038810300660c6c91880f301f21054230805307a2004c00c80050036009400e801f17222dfc55e8bd902862c6200fc0030016001c2b180ff06be0d8c358800d021a159408594a50bf2332406380710aaa131406580cd020603e418d805307a21ab42b98c4f082e) (q (ReplayFast.packedGroup 1 0xcbc00980790006001c0098017000603fc0038013294a003c0028011065e089c1b1856300160024000845f001a02bc00c8015003620b40fc401ba85a) (ReplayFast.packedGroup 0 0xff0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38474 : (runProg 6 (evenMask 217) (s38474,get4 s38474 0) p38474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h44 h52 h64 h76 h84 h90 h94 h95 h106 h108 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u47 := (R u111 Z2401 111)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s38474 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R Z6980 u52 52),(R u1 Z4 1)⟩,⟨(R Z806 u76 76),(R Z4775 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1788,(R Z5180 u84 84),Z1788,Z1788⟩,⟨Z2709,Z5703,Z2709,Z2709⟩⟩,⟨⟨(R Z189 u76 76),(R Z4122 u84 84),(R Z7179 u95 95),(R Z189 u76 76)⟩,⟨Z1054,(R Z4874 u76 76),Z1054,Z1054⟩,⟨Z1952,Z5299,Z1952,Z1952⟩,⟨(R u57 Z2935 57),Z5855,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4386,(R Z7334 u95 95),(R u71 Z369 71)⟩,⟨Z1223,Z4973,Z1223,Z1223⟩,⟨(R u44 Z2198 44),Z5497,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3413,Z6753,Z3413,Z3413⟩⟩,⟨⟨Z628,Z4632,(R Z7559 u52 52),Z628⟩,⟨(R u62 Z1509 62),(R Z5068 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u111 Z2489 111),Z5602,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3642,Z6858,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3984 u76 76),Z7039,(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R Z4808 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,Z5220,Z1825,Z1825⟩,⟨(R u119 Z2761 119),Z5736,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨Z266,(R Z4166 u84 84),(R Z7213 u52 52),Z266⟩,⟨Z1086,(R Z4895 u76 76),Z1086,Z1086⟩,⟨Z1976,Z5427,Z1976,Z1976⟩,⟨(R u57 Z3020 57),Z6269,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z436,Z4442,(R Z7409 u52 52),Z436⟩,⟨(R u121 Z1276 121),Z4993,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 (R Z2263 u42 42) 44),Z5521,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3458,Z6780,Z3458,Z3458⟩⟩,⟨⟨Z663,Z4682,Z7605,Z663⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5106 u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u121 Z2550 121),Z5630,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3735,Z6894,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4024 u76 76),Z7061,(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R Z4827 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1865 u108 108),Z5242,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u126 Z2807 126),Z5796,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4218,(R (R Z7248 u28 28) u95 95),(R u7 Z315 7)⟩,⟨(R Z1126 u94 94),(R Z4918 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2072,Z5448,Z2072,Z2072⟩,⟨(R u62 Z3181 62),(R Z6549 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z500,Z4490,(R (R Z7444 u28 28) u95 95),Z500⟩,⟨Z1361,Z5022,Z1361,Z1361⟩,⟨(R u62 Z2351 62),Z5559,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3517,Z6800,Z3517,Z3517⟩⟩,⟨⟨(R Z702 u94 94),(R Z4736 u76 76),(R Z7690 u28 28),(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),(R Z5125 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,Z5654,Z2602,Z2602⟩,⟨Z3786,Z6921,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4070,(R Z7105 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R Z4846 u76 76),Z969,Z969⟩,⟨(R Z1919 u103 103),Z5264,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2878,Z5825,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z337 7),Z4334,(R Z7305 u52 52),(R u7 Z337 7)⟩,⟨Z1182,Z4953,Z1182,Z1182⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5477,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3351,Z6732,Z3351,Z3351⟩⟩,⟨⟨Z548,Z4544,Z7496,Z548⟩,⟨Z1427,Z5044,Z1427,Z1427⟩,⟨(R u111 Z2428 111),Z5579,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3594,(R Z6830 u95 95),Z3594,Z3594⟩⟩,⟨⟨Z758,(R (R Z4755 u76 76) u84 84),(R Z7749 u28 28),Z758⟩,⟨Z1744,(R Z5157 u84 84),Z1744,Z1744⟩,⟨(R u119 Z2646 119),Z5682,(R u119 Z2646 119),(R u119 Z2646 119)⟩,⟨Z3831,Z6941,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R Z6993 u28 28),(R u1 Z12 1)⟩,⟨(R Z810 u76 76),(R Z4779 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1799,(R Z5185 u84 84),Z1799,Z1799⟩,⟨(R Z2717 u84 84),Z5720,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨Z194,(R Z4132 u84 84),Z7188,Z194⟩,⟨Z1070,(R Z4879 u76 76),Z1070,Z1070⟩,⟨Z1961,Z5305,Z1961,Z1961⟩,⟨(R u57 Z2940 57),Z5864,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4400,(R Z7343 u28 28),(R u1 Z389 1)⟩,⟨(R Z1230 u84 84),Z4977,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u111 Z2233 111),Z5504,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3425,Z6757,Z3425,Z3425⟩⟩,⟨⟨Z644,Z4644,Z7572,Z644⟩,⟨(R u62 Z1520 62),(R Z5090 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2509 57),Z5606,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,(R Z6867 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3996 u76 76),(R Z7043 u28 28),(R u65 Z28 65)⟩,⟨Z868,(R Z4813 u76 76),Z868,Z868⟩,⟨(R u44 Z1833 44),Z5227,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u62 Z2777 62),Z5741,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z270,(R Z4176 u84 84),Z7221,Z270⟩,⟨Z1102,(R Z4901 u76 76),Z1102,Z1102⟩,⟨Z2030,Z5432,Z2030,Z2030⟩,⟨(R u57 Z3033 57),Z6329,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4456,Z7416,(R (R Z464 u26 26) u42 42)⟩,⟨(R u90 Z1316 90),Z4997,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2313,Z5526,Z2313,Z2313⟩,⟨Z3489,(R Z6784 u95 95),Z3489,Z3489⟩⟩,⟨⟨Z676,Z4698,(R Z7621 u52 52),Z676⟩,⟨Z1649,(R Z5110 u84 84),Z1649,Z1649⟩,⟨(R Z2581 u52 52),Z5635,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3756,Z6901,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4032 u76 76),Z7070,(R u65 Z63 65)⟩,⟨Z926,(R Z4832 u76 76),Z926,Z926⟩,⟨(R Z1869 u108 108),Z5249,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 Z2815 126),Z5800,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4228,Z7273,(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),Z4924,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2076,Z5452,Z2076,Z2076⟩,⟨(R (R u62 Z3194 62) u64 64),Z6714,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z517,Z4500,(R Z7454 u95 95),Z517⟩,⟨(R Z1365 u28 28),Z5029,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2364 62),Z5563,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3531,Z6807,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z707 7),(R Z4740 u76 76),Z7705,(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R Z5131 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u122 122),Z5659,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3801,Z6925,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4080,Z7123,(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R Z4852 u76 76),Z982,Z982⟩,⟨(R Z1923 u103 103),Z5278,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R (R Z2903 u52 52) u55 55) u64 64),Z5833,(R (R (R Z2903 u52 52) u55 55) u64 64),(R (R (R Z2903 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4344,(R Z7310 u28 28),(R u7 Z341 7)⟩,⟨Z1195,Z4958,Z1195,Z1195⟩,⟨(R u121 Z2126 121),Z5482,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,Z6736,Z3357,Z3357⟩⟩,⟨⟨(R u44 Z555 44),Z4592,Z7506,(R u44 Z555 44)⟩,⟨Z1450,Z5049,Z1450,Z1450⟩,⟨(R u127 (R u111 Z2439 111) 127),Z5587,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3609,Z6834,Z3609,Z3609⟩⟩,⟨⟨Z777,(R (R Z4760 u76 76) u84 84),(R Z7769 u95 95),Z777⟩,⟨(R u106 Z1752 106),(R Z5162 u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2655,Z5687,Z2655,Z2655⟩,⟨Z3837,(R Z6950 u95 95),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3903 u84 84),(R Z7003 u95 95),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z4799 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1815,Z5208,Z1815,Z1815⟩,⟨(R Z2741 u55 55),Z5726,(R Z2741 u55 55),(R Z2741 u55 55)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4142 u84 84),(R Z7193 u95 95),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1075,(R Z4884 u76 76),Z1075,Z1075⟩,⟨Z1966,Z5418,Z1966,Z1966⟩,⟨(R u57 Z2946 57),Z6029,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4414,(R Z7365 u95 95),(R u65 Z415 65)⟩,⟨(R Z1234 u84 84),Z4983,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u44 Z2249 44),Z5512,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3433,Z6765,Z3433,Z3433⟩⟩,⟨⟨Z650,Z4658,Z7582,Z650⟩,⟨Z1564,(R Z5096 u84 84),Z1564,Z1564⟩,⟨(R u57 Z2521 57),Z5620,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3677,Z6886,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4004 u76 76),(R Z7051 u52 52),(R u65 Z32 65)⟩,⟨(R Z889 u26 26),(R Z4818 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1848,Z5231,Z1848,Z1848⟩,⟨(R u62 Z2786 62),Z5747,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z292,(R Z4184 u84 84),(R Z7228 u28 28),Z292⟩,⟨Z1109,(R Z4908 u84 84),Z1109,Z1109⟩,⟨Z2044,Z5438,Z2044,Z2044⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z6407,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z4469,Z7423,(R u106 (R u90 Z476 90) 106)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5003,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2320,Z5534,Z2320,Z2320⟩,⟨Z3501,(R Z6791 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z680,Z4710,Z7638,Z680⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5116 u84 84),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R Z2586 u52 52),Z5640,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3763,Z6905,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4040 u76 76),Z7074,(R u65 Z67 65)⟩,⟨Z943,(R Z4836 u76 76),Z943,Z943⟩,⟨Z1877,Z5253,Z1877,Z1877⟩,⟨(R u119 Z2852 119),Z5812,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u71 Z325 71),Z4244,Z7295,(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z4929,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u103 103),Z5458,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z3319,Z6718,Z3319,Z3319⟩⟩,⟨⟨Z535,Z4508,Z7463,Z535⟩,⟨Z1375,Z5033,Z1375,Z1375⟩,⟨(R u126 Z2382 126),Z5568,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3550,Z6812,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z719 7),(R Z4745 u76 76),(R Z7725 u52 52),(R u7 Z719 7)⟩,⟨Z1712,(R Z5136 u84 84),Z1712,Z1712⟩,⟨(R (R Z2634 u52 52) u55 55),Z5673,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3808,Z6933,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z156,Z4092,(R Z7156 u52 52),Z156⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4856 u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1931,Z5285,Z1931,Z1931⟩,⟨(R u119 Z2910 119),Z5840,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨(R u71 Z361 71),Z4358,(R Z7322 u28 28),(R u71 Z361 71)⟩,⟨Z1201,Z4963,Z1201,Z1201⟩,⟨(R u106 Z2171 106),Z5488,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3378,Z6741,Z3378,Z3378⟩⟩,⟨⟨(R u44 Z564 44),Z4606,Z7515,(R u44 Z564 44)⟩,⟨Z1472,(R Z5059 u84 84),Z1472,Z1472⟩,⟨(R u111 (R Z2449 u103 103) 111),Z5592,(R u111 (R Z2449 u103 103) 111),(R u111 (R Z2449 u103 103) 111)⟩,⟨Z3614,(R Z6841 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z783,(R (R Z4764 u76 76) u84 84),(R Z7801 u52 52),Z783⟩,⟨(R u106 Z1756 106),(R Z5168 u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2694,Z5691,Z2694,Z2694⟩,⟨Z3859,(R Z6961 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3976 u76 76),(R Z7020 u52 52),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R Z4804 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,Z5215,Z1819,Z1819⟩,⟨(R u119 Z2749 119),Z5732,(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4154 u84 84),Z7203,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z4889 u76 76),Z1079,Z1079⟩,⟨Z1972,Z5423,Z1972,Z1972⟩,⟨(R u121 Z2963 121),Z6189,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4428,Z7398,(R u65 Z427 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4987,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u44 Z2259 44),Z5516,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3447,(R Z6769 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z654,Z4668,(R Z7590 u28 28),Z654⟩,⟨(R Z1579 u63 63),(R Z5100 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2542 121),Z5625,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3696,Z6890,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4016 u76 76),Z7056,(R u1 Z37 1)⟩,⟨(R u90 Z907 90),(R Z4822 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1856,Z5236,Z1856,Z1856⟩,⟨(R u62 Z2792 62),Z5791,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z296,Z4204,Z7240,Z296⟩,⟨Z1118,(R Z4913 u84 84),Z1118,Z1118⟩,⟨Z2067,Z5443,Z2067,Z2067⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z6497 u95 95),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),Z4480,Z7436,(R u106 (R u90 Z486 90) 106)⟩,⟨Z1341,Z5008,Z1341,Z1341⟩,⟨(R u111 Z2336 111),Z5540,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3509,(R Z6796 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z693,Z4722,(R Z7654 u95 95),Z693⟩,⟨(R u1 Z1668 1),(R Z5121 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2592,Z5645,Z2592,Z2592⟩,⟨Z3780,(R Z6915 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4052 u84 84),(R Z7080 u52 52),(R u65 Z71 65)⟩,⟨(R Z964 u84 84),(R Z4842 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1902,Z5260,Z1902,Z1902⟩,⟨(R u127 (R u119 Z2862 119) 127),Z5819,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4318,Z7299,(R (R u71 Z333 71) u103 103)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z4933,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u57 Z2099 57),Z5473,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3333,Z6724,Z3333,Z3333⟩⟩,⟨⟨(R Z543 u76 76),Z4528,(R Z7491 u28 28),(R Z543 u76 76)⟩,⟨(R (R Z1392 u95 95) u123 123),Z5038,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u126 Z2390 126),Z5573,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3579,(R Z6820 u95 95),Z3579,Z3579⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4749 u76 76),(R Z7741 u28 28),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1735,(R Z5142 u84 84),Z1735,Z1735⟩,⟨(R u119 Z2640 119),Z5677,(R u119 Z2640 119),(R u119 Z2640 119)⟩,⟨Z3827,(R Z6937 u95 95),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z163,Z4108,Z7175,Z163⟩,⟨Z1046,(R Z4870 u76 76),Z1046,Z1046⟩,⟨Z1945,Z5294,Z1945,Z1945⟩,⟨Z2917,Z5845,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z365 71),Z4370,Z7327,(R u71 Z365 71)⟩,⟨Z1210,Z4968,Z1210,Z1210⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z5492,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3386,Z6749,Z3386,Z3386⟩⟩,⟨⟨Z609,Z4616,(R (R Z7529 u28 28) u52 52),Z609⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5064 u84 84),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u44 Z2472 44),Z5596,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3619,(R Z6848 u95 95),Z3619,Z3619⟩⟩,⟨⟨Z799,(R Z4770 u76 76),Z799,Z799⟩,⟨Z1765,(R Z5173 u84 84),Z1765,Z1765⟩,⟨Z2700,Z5696,Z2700,Z2700⟩,⟨Z3864,Z6971,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R Z6982 u28 28),(R u1 Z5 1)⟩,⟨(R Z807 u76 76),(R Z4776 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1789,(R Z5181 u84 84),Z1789,Z1789⟩,⟨(R Z2714 u84 84),Z5705,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4124 u84 84),Z7181,(R Z190 u84 84)⟩,⟨Z1058,(R Z4876 u76 76),Z1058,Z1058⟩,⟨Z1953,Z5300,Z1953,Z1953⟩,⟨(R u57 Z2936 57),Z5857,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4392,Z7337,(R u71 Z370 71)⟩,⟨Z1224,Z4974,Z1224,Z1224⟩,⟨(R u111 Z2226 111),Z5500,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3415,(R Z6754 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z631,Z4636,Z7567,Z631⟩,⟨(R u62 Z1510 62),(R Z5071 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2495,Z5603,Z2495,Z2495⟩,⟨Z3644,(R Z6861 u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3990 u76 76),Z7040,(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z4809 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u44 Z1827 44),Z5222,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2770 u125 125),Z5738,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z267,(R Z4168 u84 84),Z7216,Z267⟩,⟨Z1087,(R Z4896 u76 76),Z1087,Z1087⟩,⟨(R u7 Z1981 7),Z5428,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),Z6273,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z440,Z4446,Z7412,Z440⟩,⟨(R u121 Z1277 121),Z4994,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 (R Z2264 u42 42) 44),Z5523,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨Z3469,Z6781,Z3469,Z3469⟩⟩,⟨⟨Z667,Z4684,Z7607,Z667⟩,⟨(R Z1630 u64 64),(R Z5107 u84 84),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u121 Z2551 121),Z5632,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3737,Z6895,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4026 u76 76),Z7063,(R u1 Z42 1)⟩,⟨Z917,(R Z4829 u76 76),Z917,Z917⟩,⟨(R Z1866 u108 108),Z5244,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z2809 126),Z5797,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4220,(R Z7251 u28 28),(R u7 Z316 7)⟩,⟨(R Z1127 u94 94),(R Z4919 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2073,Z5449,Z2073,Z2073⟩,⟨(R u62 Z3188 62),(R (R Z6561 u28 28) u52 52),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z503,Z4492,(R Z7446 u28 28),Z503⟩,⟨(R Z1362 u28 28),Z5023,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 Z2356 62),Z5560,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3519,Z6801,Z3519,Z3519⟩⟩,⟨⟨(R Z703 u94 94),(R Z4737 u76 76),(R Z7691 u28 28),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5127 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,Z5655,Z2605,Z2605⟩,⟨Z3787,(R Z6922 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4072,Z7107,(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R Z4847 u76 76),Z971,Z971⟩,⟨(R Z1920 u103 103),Z5265,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2899 u52 52) u55 55) u64 64),Z5826,(R (R (R Z2899 u52 52) u55 55) u64 64),(R (R (R Z2899 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4336,Z7307,(R u7 Z338 7)⟩,⟨Z1187,Z4954,Z1187,Z1187⟩,⟨(R u121 Z2121 121),Z5478,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3352,Z6733,Z3352,Z3352⟩⟩,⟨⟨(R u44 Z550 44),Z4546,(R Z7499 u52 52),(R u44 Z550 44)⟩,⟨(R u90 Z1433 90),Z5045,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z5581,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3595,Z6831,Z3595,Z3595⟩⟩,⟨⟨Z770,(R (R Z4756 u76 76) u84 84),(R (R Z7752 u28 28) u52 52),Z770⟩,⟨(R u106 Z1746 106),(R Z5158 u84 84),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2649,Z5683,Z2649,Z2649⟩,⟨Z3832,Z6947,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R Z6995 u28 28),(R u1 Z13 1)⟩,⟨Z811,(R Z4780 u76 76),Z811,Z811⟩,⟨Z1805,(R Z5187 u84 84),Z1805,Z1805⟩,⟨(R Z2718 u84 84),Z5722,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4134 u84 84),Z7189,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1072,(R Z4880 u76 76),Z1072,Z1072⟩,⟨Z1962,Z5307,Z1962,Z1962⟩,⟨(R u57 Z2941 57),Z5866,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4404,(R Z7351 u52 52),(R u1 Z392 1)⟩,⟨(R Z1231 u84 84),Z4979,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2239 u108 108) u123 123),Z5506,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3427,Z6759,Z3427,Z3427⟩⟩,⟨⟨Z646,Z4650,(R Z7576 u52 52),Z646⟩,⟨Z1554,(R Z5091 u84 84),Z1554,Z1554⟩,⟨(R u57 Z2512 57),Z5617,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,(R Z6876 u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3998 u76 76),(R Z7044 u95 95),(R u65 Z29 65)⟩,⟨Z877,(R Z4814 u76 76),Z877,Z877⟩,⟨(R u44 Z1836 44),Z5228,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u62 Z2780 62),Z5743,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z287,(R Z4178 u84 84),Z7222,Z287⟩,⟨Z1103,(R Z4904 u84 84),Z1103,Z1103⟩,⟨Z2038,Z5434,Z2038,Z2038⟩,⟨(R u57 Z3034 57),(R Z6341 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z465 u26 26) u42 42),Z4458,Z7417,(R (R Z465 u26 26) u42 42)⟩,⟨(R u90 Z1317 90),Z4998,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2316 u47 47),Z5527,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3495,Z6785,Z3495,Z3495⟩⟩,⟨⟨Z677,Z4700,(R Z7625 u52 52),Z677⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5112 u84 84),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R Z2582 u52 52),Z5636,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3759,Z6902,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4034 u76 76),Z7071,(R u65 Z64 65)⟩,⟨Z938,(R Z4833 u76 76),Z938,Z938⟩,⟨(R Z1870 u108 108),Z5250,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 Z2816 126),Z5804,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4232,(R Z7276 u52 52),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),Z4925,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u103 103),Z5455,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u126 Z3207 126),Z6715,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z518,Z4502,(R (R Z7459 u52 52) u95 95),Z518⟩,⟨(R Z1366 u28 28),Z5030,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2368 62),Z5564,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3534,(R Z6808 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z710 7),(R Z4742 u76 76),Z7713,(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z5132 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2611 u122 122),Z5660,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3803,Z6926,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4086,(R Z7126 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4853 u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1924,Z5279,Z1924,Z1924⟩,⟨(R (R Z2904 u52 52) u64 64),Z5835,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4348,(R Z7311 u95 95),(R u7 Z342 7)⟩,⟨Z1197,Z4959,Z1197,Z1197⟩,⟨(R u121 Z2128 121),Z5484,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,Z6737,Z3372,Z3372⟩⟩,⟨⟨Z557,Z4594,(R Z7510 u52 52),Z557⟩,⟨Z1461,Z5052,Z1461,Z1461⟩,⟨(R u111 Z2440 111),Z5589,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3610,(R Z6837 u52 52),Z3610,Z3610⟩⟩,⟨⟨Z779,(R (R Z4761 u76 76) u84 84),(R Z7777 u95 95),Z779⟩,⟨(R u106 Z1753 106),(R Z5163 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u119 Z2658 119),Z5688,(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z3841,(R Z6957 u52 52),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3918,(R (R Z7007 u52 52) u95 95),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z4800 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u103 103),Z5209,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2743 u55 55),Z5727,(R Z2743 u55 55),(R Z2743 u55 55)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4144 u84 84),Z7195,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R Z4885 u76 76),Z1076,Z1076⟩,⟨Z1968,Z5419,Z1968,Z1968⟩,⟨(R u57 Z2948 57),Z6031,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4416,Z7378,(R u65 Z418 65)⟩,⟨Z1235,Z4984,Z1235,Z1235⟩,⟨(R u44 Z2250 44),Z5513,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3443,Z6766,Z3443,Z3443⟩⟩,⟨⟨Z651,Z4660,Z7583,Z651⟩,⟨Z1565,(R Z5097 u84 84),Z1565,Z1565⟩,⟨(R u121 Z2535 121),Z5621,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3689,Z6887,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4006 u76 76),Z7053,(R u65 Z33 65)⟩,⟨(R u90 Z895 90),(R Z4819 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1850,Z5232,Z1850,Z1850⟩,⟨(R u62 Z2787 62),Z5748,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z293,Z4196,Z7232,Z293⟩,⟨Z1112,(R Z4909 u84 84),Z1112,Z1112⟩,⟨Z2047,Z5439,Z2047,Z2047⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),(R Z6441 u52 52),(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u90 Z483 90),Z4470,(R Z7424 u28 28),(R u90 Z483 90)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5004,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u111 Z2325 111),Z5535,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3503,Z6793,Z3503,Z3503⟩⟩,⟨⟨Z683,Z4712,(R Z7641 u52 52),Z683⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5118 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2587,Z5641,Z2587,Z2587⟩,⟨Z3775,Z6906,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4042 u76 76),Z7075,(R u65 Z68 65)⟩,⟨Z956,(R Z4838 u76 76),Z956,Z956⟩,⟨Z1879,Z5254,Z1879,Z1879⟩,⟨(R u127 (R u119 Z2853 119) 127),Z5814,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4246,Z7296,(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),Z4930,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u103 103),Z5460,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z3321,Z6719,Z3321,Z3321⟩⟩,⟨⟨Z538,Z4518,Z7469,Z538⟩,⟨(R (R Z1389 u95 95) u123 123),Z5034,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u126 Z2384 126),Z5569,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3572,Z6813,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z722 7),(R Z4746 u76 76),(R (R Z7734 u28 28) u95 95),(R u7 Z722 7)⟩,⟨Z1713,(R Z5139 u84 84),Z1713,Z1713⟩,⟨(R (R Z2635 u52 52) u55 55),Z5674,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3809,Z6934,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z158,Z4096,Z7158,Z158⟩,⟨Z1023,(R Z4857 u76 76),Z1023,Z1023⟩,⟨Z1935,Z5290,Z1935,Z1935⟩,⟨(R u119 Z2911 119),Z5841,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨(R u71 Z362 71),Z4360,Z7324,(R u71 Z362 71)⟩,⟨Z1203,Z4964,Z1203,Z1203⟩,⟨(R u106 Z2180 106),Z5489,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3382,Z6743,Z3382,Z3382⟩⟩,⟨⟨(R Z567 u28 28),Z4608,Z7516,(R Z567 u28 28)⟩,⟨Z1490,(R Z5060 u84 84),Z1490,Z1490⟩,⟨Z2454,Z5593,Z2454,Z2454⟩,⟨Z3615,(R Z6842 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z787,(R (R Z4765 u76 76) u84 84),(R Z7810 u52 52),Z787⟩,⟨Z1757,(R Z5169 u84 84),Z1757,Z1757⟩,⟨Z2695,Z5693,Z2695,Z2695⟩,⟨Z3860,Z6964,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3978 u76 76) u84 84),(R Z7025 u52 52),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z4805 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z1820 44),Z5216,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2755,Z5733,Z2755,Z2755⟩⟩,⟨⟨Z247,(R Z4160 u84 84),Z7204,Z247⟩,⟨Z1081,(R Z4890 u76 76),Z1081,Z1081⟩,⟨Z1973,Z5424,Z1973,Z1973⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z6193 u28 28),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4434,Z7399,(R u65 Z428 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4988,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u44 Z2260 44),Z5517,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3451,(R Z6770 u95 95),Z3451,Z3451⟩⟩,⟨⟨Z655,Z4676,(R Z7591 u28 28),Z655⟩,⟨Z1606,(R Z5102 u84 84),Z1606,Z1606⟩,⟨(R u121 Z2544 121),Z5626,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3725,(R Z6891 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4018 u76 76),(R Z7058 u28 28),(R u1 Z38 1)⟩,⟨(R u90 Z908 90),(R Z4823 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1857,Z5238,Z1857,Z1857⟩,⟨(R u126 Z2800 126),Z5792,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z297,Z4206,Z7241,Z297⟩,⟨Z1121,(R Z4914 u84 84),Z1121,Z1121⟩,⟨Z2069,Z5445,Z2069,Z2069⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6505,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z493,Z4484,Z7437,Z493⟩,⟨Z1352,Z5009,Z1352,Z1352⟩,⟨Z2339,Z5551,Z2339,Z2339⟩,⟨Z3510,(R Z6797 u95 95),Z3510,Z3510⟩⟩,⟨⟨Z696,Z4724,Z7668,Z696⟩,⟨(R u1 Z1672 1),(R Z5122 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z5647,Z2596,Z2596⟩,⟨Z3782,Z6918,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z88,Z4056,Z7095,Z88⟩,⟨(R Z966 u84 84),(R Z4843 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1903,Z5261,Z1903,Z1903⟩,⟨(R u127 (R u119 Z2866 119) 127),Z5820,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨Z334,Z4322,Z7300,Z334⟩,⟨(R u71 Z1167 71),Z4934,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5474,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3335,Z6726,Z3335,Z3335⟩⟩,⟨⟨(R Z544 u76 76),Z4532,(R Z7492 u95 95),(R Z544 u76 76)⟩,⟨(R (R Z1393 u95 95) u123 123),Z5039,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u126 (R u106 Z2391 106) 126),Z5574,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3589,Z6822,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4751 u76 76) u84 84),(R Z7742 u28 28),(R u71 Z742 71)⟩,⟨(R u106 Z1740 106),(R Z5143 u84 84),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2642,Z5678,Z2642,Z2642⟩,⟨Z3828,Z6938,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z164,Z4112,Z7176,Z164⟩,⟨Z1049,(R Z4871 u76 76),Z1049,Z1049⟩,⟨Z1949,Z5295,Z1949,Z1949⟩,⟨Z2920,Z5848,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z366 71),Z4372,(R Z7330 u52 52),(R u71 Z366 71)⟩,⟨Z1212,Z4970,Z1212,Z1212⟩,⟨(R (R u106 Z2187 106) u122 122),Z5494,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3388,Z6750,Z3388,Z3388⟩⟩,⟨⟨Z620,Z4622,(R (R Z7537 u52 52) u95 95),Z620⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5065 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2478 u47 47) u64 64),Z5599,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3620,(R Z6849 u95 95),Z3620,Z3620⟩⟩,⟨⟨Z800,(R Z4771 u76 76),Z800,Z800⟩,⟨Z1771,(R Z5174 u84 84),Z1771,Z1771⟩,⟨Z2703,Z5699,Z2703,Z2703⟩,⟨Z3866,(R Z6972 u28 28),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R Z6983 u95 95),(R u1 Z6 1)⟩,⟨Z808,(R Z4777 u76 76),Z808,Z808⟩,⟨Z1793,(R Z5183 u84 84),Z1793,Z1793⟩,⟨(R Z2715 u84 84),Z5718,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4130 u84 84),Z7183,(R (R Z191 u76 76) u84 84)⟩,⟨Z1060,(R Z4877 u76 76),Z1060,Z1060⟩,⟨Z1955,Z5301,Z1955,Z1955⟩,⟨(R u57 Z2938 57),Z5858,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z386,Z4394,Z7338,Z386⟩,⟨Z1228,Z4975,Z1228,Z1228⟩,⟨(R u111 Z2228 111),Z5501,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3422,(R Z6755 u95 95),Z3422,Z3422⟩⟩,⟨⟨Z632,Z4640,(R Z7568 u28 28),Z632⟩,⟨(R u62 Z1515 62),(R Z5088 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2506 u108 108) u128 128),Z5604,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3645,Z6863,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3992 u76 76),Z7041,(R u65 Z26 65)⟩,⟨Z859,(R Z4810 u76 76),Z859,Z859⟩,⟨(R u44 Z1829 44),Z5223,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2772,Z5739,Z2772,Z2772⟩⟩,⟨⟨Z268,(R Z4170 u84 84),(R Z7217 u28 28),Z268⟩,⟨Z1088,(R Z4898 u76 76),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z5429,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),Z6307,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4450,(R Z7413 u28 28),(R Z461 u26 26)⟩,⟨(R u121 Z1279 121),Z4995,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z5524,Z2295,Z2295⟩,⟨Z3471,Z6782,Z3471,Z3471⟩⟩,⟨⟨Z669,Z4686,Z7613,Z669⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5108 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2556,Z5633,Z2556,Z2556⟩,⟨Z3738,Z6896,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4028 u76 76),Z7068,(R u1 Z45 1)⟩,⟨Z919,(R Z4830 u76 76),Z919,Z919⟩,⟨Z1867,Z5245,Z1867,Z1867⟩,⟨(R u126 Z2812 126),Z5798,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4224,(R (R Z7255 u28 28) u52 52),(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),Z4922,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2074,Z5450,Z2074,Z2074⟩,⟨(R u62 Z3191 62),(R (R Z6563 u28 28) u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z514,Z4494,(R Z7447 u28 28),Z514⟩,⟨(R Z1363 u28 28),Z5025,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2358 62),Z5561,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3521,(R Z6804 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R Z704 u94 94),(R Z4738 u76 76),(R (R Z7695 u28 28) u52 52),(R Z704 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5129 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u122 122),Z5656,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3789,(R Z6923 u95 95),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4074,(R Z7109 u95 95),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,(R Z4850 u76 76),Z973,Z973⟩,⟨(R Z1921 u103 103),Z5266,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R (R (R Z2900 u52 52) u55 55) u64 64),Z5828,(R (R (R Z2900 u52 52) u55 55) u64 64),(R (R (R Z2900 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4340,Z7308,(R u7 Z339 7)⟩,⟨Z1189,Z4955,Z1189,Z1189⟩,⟨(R u121 Z2123 121),Z5479,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3353,Z6734,Z3353,Z3353⟩⟩,⟨⟨Z551,Z4548,Z7501,Z551⟩,⟨(R (R Z1445 u76 76) u84 84),Z5047,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z5582,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3596,Z6832,Z3596,Z3596⟩⟩,⟨⟨Z771,(R (R Z4757 u76 76) u84 84),(R Z7754 u28 28),Z771⟩,⟨(R u106 Z1749 106),(R Z5159 u84 84),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u119 Z2651 119),Z5684,(R u119 Z2651 119),(R u119 Z2651 119)⟩,⟨Z3833,Z6948,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R Z6996 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z4781 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u103 103),(R Z5188 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2719,Z5723,Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4136 u84 84),Z7191,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1073,(R Z4881 u76 76),Z1073,Z1073⟩,⟨Z1963,Z5308,Z1963,Z1963⟩,⟨(R u57 Z2942 57),Z5869,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4408,(R Z7356 u28 28),(R u1 Z398 1)⟩,⟨Z1232,Z4980,Z1232,Z1232⟩,⟨(R u44 Z2247 44),Z5509,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3428,(R Z6762 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z647,Z4652,(R Z7578 u28 28),Z647⟩,⟨Z1558,(R Z5093 u84 84),Z1558,Z1558⟩,⟨(R u57 Z2515 57),Z5618,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3663,Z6884,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4000 u76 76),Z7046,(R u65 Z30 65)⟩,⟨Z880,(R Z4815 u76 76),Z880,Z880⟩,⟨Z1845,Z5229,Z1845,Z1845⟩,⟨(R u62 Z2781 62),Z5744,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z288,(R Z4180 u84 84),(R Z7225 u52 52),Z288⟩,⟨Z1105,(R Z4906 u84 84),Z1105,Z1105⟩,⟨Z2041,Z5436,Z2041,Z2041⟩,⟨Z3071,Z6359,Z3071,Z3071⟩⟩,⟨⟨(R u90 Z472 90),Z4462,Z7418,(R u90 Z472 90)⟩,⟨(R u90 Z1322 90),Z4999,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2318 u47 47),Z5529,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3498,Z6786,Z3498,Z3498⟩⟩,⟨⟨Z678,Z4702,(R Z7633 u28 28),Z678⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5113 u84 84),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R Z2584 u52 52),Z5638,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3761,Z6903,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4036 u76 76),(R Z7072 u28 28),(R u65 Z65 65)⟩,⟨Z940,(R Z4834 u76 76),Z940,Z940⟩,⟨Z1871,Z5251,Z1871,Z1871⟩,⟨(R u126 Z2818 126),Z5805,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4240,Z7293,(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),Z4926,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u103 103),Z5456,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6716,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z519,Z4504,Z7461,Z519⟩,⟨Z1369,Z5031,Z1369,Z1369⟩,⟨(R u126 Z2377 126),Z5566,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3547,Z6810,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z713 7),(R Z4743 u76 76),(R Z7716 u52 52),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R Z5133 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u122 122),Z5661,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3805,Z6927,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z141,Z4088,Z7145,Z141⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4854 u76 76),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1925,Z5282,Z1925,Z1925⟩,⟨(R u119 Z2905 119),Z5838,(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨(R u7 Z343 7),Z4352,(R Z7318 u52 52),(R u7 Z343 7)⟩,⟨Z1199,Z4960,Z1199,Z1199⟩,⟨(R u106 Z2167 106),Z5485,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3373,(R Z6738 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u44 Z559 44),Z4598,(R Z7512 u28 28),(R u44 Z559 44)⟩,⟨Z1469,Z5054,Z1469,Z1469⟩,⟨(R u127 (R u111 Z2443 111) 127),Z5590,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3611,(R (R Z6839 u28 28) u95 95),Z3611,Z3611⟩⟩,⟨⟨Z780,(R (R Z4762 u76 76) u84 84),(R (R Z7780 u52 52) u95 95),Z780⟩,⟨Z1754,(R Z5165 u84 84),Z1754,Z1754⟩,⟨(R Z2663 u123 123),Z5689,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3854,Z6959,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3947,Z7009,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z4801 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u103 103),Z5210,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2744,Z5729,Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4146 u84 84),(R Z7200 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R Z4886 u76 76),Z1077,Z1077⟩,⟨Z1969,Z5420,Z1969,Z1969⟩,⟨(R u121 Z2961 121),Z6041,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4422,(R Z7386 u52 52),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z4985,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2251 44),Z5514,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3445,Z6767,Z3445,Z3445⟩⟩,⟨⟨Z652,Z4662,(R Z7586 u52 52),Z652⟩,⟨Z1574,(R Z5098 u84 84),Z1574,Z1574⟩,⟨(R u121 Z2538 121),Z5622,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3690,Z6888,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4008 u76 76),Z7054,(R u65 Z34 65)⟩,⟨Z897,(R Z4820 u76 76),Z897,Z897⟩,⟨Z1851,Z5233,Z1851,Z1851⟩,⟨(R u62 Z2789 62),Z5750,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z294,Z4200,(R Z7236 u52 52),Z294⟩,⟨Z1114,(R Z4910 u84 84),Z1114,Z1114⟩,⟨Z2052,Z5440,Z2052,Z2052⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R Z6443 u52 52),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u106 Z484 106),Z4472,Z7427,(R u106 Z484 106)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5005,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u111 Z2332 111),Z5536,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3505,Z6794,Z3505,Z3505⟩⟩,⟨⟨Z685,Z4714,(R Z7646 u28 28),Z685⟩,⟨(R u1 Z1663 1),(R Z5119 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2589,Z5643,Z2589,Z2589⟩,⟨Z3776,(R Z6907 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4044 u76 76),Z7076,(R u65 Z69 65)⟩,⟨Z958,(R Z4840 u76 76),Z958,Z958⟩,⟨Z1885,Z5255,Z1885,Z1885⟩,⟨(R u127 (R u119 Z2856 119) 127),Z5817,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4248,(R Z7297 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z4931,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z5461,Z2083,Z2083⟩,⟨Z3326,Z6720,Z3326,Z3326⟩⟩,⟨⟨(R Z540 u76 76),Z4524,(R Z7472 u52 52),(R Z540 u76 76)⟩,⟨(R (R Z1390 u95 95) u123 123),Z5036,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u126 (R u106 Z2386 106) 126),Z5570,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3574,(R Z6816 u52 52),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z733 71),(R Z4747 u76 76),(R (R Z7735 u28 28) u95 95),(R u71 Z733 71)⟩,⟨Z1724,(R Z5140 u84 84),Z1724,Z1724⟩,⟨(R Z2637 u52 52),Z5675,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3823,Z6935,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z161,Z4100,Z7173,Z161⟩,⟨Z1032,(R Z4868 u76 76),Z1032,Z1032⟩,⟨Z1936,Z5292,Z1936,Z1936⟩,⟨(R u119 Z2914 119),Z5843,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u71 Z363 71),Z4362,Z7325,(R u71 Z363 71)⟩,⟨Z1205,Z4966,Z1205,Z1205⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z5490,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨Z3384,(R Z6746 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z599,Z4610,(R Z7520 u52 52),Z599⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5061 u84 84),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u44 Z2467 44),Z5594,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3616,(R Z6843 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z788,(R (R Z4766 u76 76) u84 84),(R Z7825 u52 52),Z788⟩,⟨(R u106 Z1758 106),(R Z5170 u84 84),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2697,Z5694,Z2697,Z2697⟩,⟨Z3861,Z6965,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3980 u76 76) u84 84),Z7037,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z4806 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,Z5217,Z1822,Z1822⟩,⟨(R u119 Z2757 119),Z5734,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨Z261,(R Z4162 u84 84),(R Z7205 u28 28),Z261⟩,⟨Z1082,(R Z4891 u76 76),Z1082,Z1082⟩,⟨Z1974,Z5425,Z1974,Z1974⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6241,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4438,Z7400,(R u65 Z430 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4989,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u44 Z2261 44),Z5518,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3455,Z6772,Z3455,Z3455⟩⟩,⟨⟨Z657,Z4678,(R Z7592 u28 28),Z657⟩,⟨Z1614,(R Z5103 u84 84),Z1614,Z1614⟩,⟨(R u121 Z2547 121),Z5627,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3732,(R Z6892 u95 95),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4020 u76 76),(R Z7059 u95 95),(R u1 Z39 1)⟩,⟨Z909,(R Z4824 u76 76),Z909,Z909⟩,⟨Z1860,Z5240,Z1860,Z1860⟩,⟨(R u126 Z2803 126),Z5793,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z298,Z4208,Z7243,Z298⟩,⟨(R Z1123 u94 94),(R Z4915 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2070,Z5446,Z2070,Z2070⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6513,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z496,Z4486,Z7439,Z496⟩,⟨Z1358,Z5010,Z1358,Z1358⟩,⟨(R Z2346 u125 125),Z5552,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3512,Z6798,Z3512,Z3512⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4733 u76 76) u84 84),(R Z7676 u52 52),(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),(R Z5123 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,Z5648,Z2598,Z2598⟩,⟨Z3783,Z6919,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4064,Z7096,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),(R Z4844 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1905,Z5262,Z1905,Z1905⟩,⟨(R u127 (R u119 Z2869 119) 127),Z5821,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4328,Z7301,(R u7 Z335 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z4935,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5475,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3339,(R Z6729 u52 52),Z3339,Z3339⟩⟩,⟨⟨Z545,Z4536,Z7494,Z545⟩,⟨(R u90 Z1421 90),Z5040,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 (R u106 Z2393 106) 126),Z5575,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3591,Z6824,Z3591,Z3591⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4753 u76 76) u84 84),(R Z7743 u28 28),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1741,(R Z5145 u84 84),Z1741,Z1741⟩,⟨Z2643,Z5680,Z2643,Z2643⟩,⟨Z3829,Z6939,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z166,Z4114,Z7177,Z166⟩,⟨Z1050,(R Z4872 u76 76),Z1050,Z1050⟩,⟨Z1950,Z5296,Z1950,Z1950⟩,⟨Z2923,Z5850,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z367 71),Z4376,Z7332,(R u71 Z367 71)⟩,⟨Z1217,Z4971,Z1217,Z1217⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z5495,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨Z3390,Z6751,Z3390,Z3390⟩⟩,⟨⟨Z621,Z4624,Z7539,Z621⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5066 u84 84),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u111 Z2482 111),Z5600,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3632,Z6856,Z3632,Z3632⟩⟩,⟨⟨Z804,(R Z4772 u76 76),Z804,Z804⟩,⟨Z1773,(R Z5175 u84 84),Z1773,Z1773⟩,⟨Z2704,Z5700,Z2704,Z2704⟩,⟨Z3868,(R Z6973 u95 95),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R Z6990 u52 52),(R u1 Z7 1)⟩,⟨(R Z809 u76 76),(R Z4778 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1794,(R Z5184 u84 84),Z1794,Z1794⟩,⟨(R Z2716 u84 84),Z5719,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4131 u84 84),(R Z7186 u52 52),(R (R Z192 u76 76) u84 84)⟩,⟨Z1067,(R Z4878 u76 76),Z1067,Z1067⟩,⟨Z1956,Z5304,Z1956,Z1956⟩,⟨(R u57 Z2939 57),Z5860,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,Z4396,(R Z7341 u52 52),Z387⟩,⟨(R Z1229 u84 84),Z4976,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2230,Z5503,Z2230,Z2230⟩,⟨Z3424,Z6756,Z3424,Z3424⟩⟩,⟨⟨Z635,Z4642,(R Z7569 u95 95),Z635⟩,⟨(R u62 Z1516 62),(R Z5089 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2507,Z5605,Z2507,Z2507⟩,⟨Z3647,Z6864,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3994 u76 76),Z7042,(R u65 Z27 65)⟩,⟨Z864,(R Z4811 u76 76),Z864,Z864⟩,⟨Z1831,Z5224,Z1831,Z1831⟩,⟨(R u62 Z2774 62),Z5740,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z269,(R Z4174 u84 84),Z7220,Z269⟩,⟨Z1098,(R Z4899 u76 76),Z1098,Z1098⟩,⟨(R u7 Z1990 7),Z5431,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z6309 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4454,Z7415,(R Z462 u42 42)⟩,⟨(R u121 Z1280 121),Z4996,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2304,Z5525,Z2304,Z2304⟩,⟨Z3472,(R Z6783 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z675,Z4688,(R Z7616 u52 52),Z675⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5109 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2560,Z5634,Z2560,Z2560⟩,⟨Z3739,(R Z6899 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4030 u76 76),Z7069,(R u65 Z62 65)⟩,⟨Z922,(R Z4831 u76 76),Z922,Z922⟩,⟨(R Z1868 u108 108),Z5247,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 Z2813 126),Z5799,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4226,Z7265,(R u71 Z318 71)⟩,⟨Z1129,Z4923,Z1129,Z1129⟩,⟨Z2075,Z5451,Z2075,Z2075⟩,⟨(R u62 Z3192 62),Z6713,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z515,Z4498,(R (R Z7451 u28 28) u52 52),Z515⟩,⟨(R Z1364 u28 28),Z5027,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2362 62),Z5562,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3524,Z6806,Z3524,Z3524⟩⟩,⟨⟨Z705,(R Z4739 u76 76),(R Z7698 u95 95),Z705⟩,⟨(R u65 Z1700 65),(R Z5130 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u122 122),Z5657,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3792,Z6924,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4076,Z7121,(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R Z4851 u76 76),Z976,Z976⟩,⟨Z1922,Z5277,Z1922,Z1922⟩,⟨(R (R Z2902 u55 55) u64 64),Z5830,(R (R Z2902 u55 55) u64 64),(R (R Z2902 u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4342,Z7309,(R u7 Z340 7)⟩,⟨Z1193,Z4957,Z1193,Z1193⟩,⟨(R u121 Z2125 121),Z5481,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3355,Z6735,Z3355,Z3355⟩⟩,⟨⟨(R u44 Z553 44),Z4590,(R Z7503 u95 95),(R u44 Z553 44)⟩,⟨Z1447,Z5048,Z1447,Z1447⟩,⟨(R u127 (R u111 Z2437 111) 127),Z5584,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,⟨Z3606,Z6833,Z3606,Z3606⟩⟩,⟨⟨Z774,(R (R Z4759 u76 76) u84 84),(R (R Z7761 u28 28) u52 52),Z774⟩,⟨Z1750,(R Z5160 u84 84),Z1750,Z1750⟩,⟨(R u119 Z2652 119),Z5685,(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨Z3835,(R Z6949 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3898,(R (R Z6999 u28 28) u52 52),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R Z4782 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1814 u103 103),(R Z5190 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2740 u55 55),Z5725,(R Z2740 u55 55),(R Z2740 u55 55)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4138 u84 84),(R Z7192 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1074,(R Z4883 u76 76),Z1074,Z1074⟩,⟨Z1965,Z5310,Z1965,Z1965⟩,⟨(R u57 Z2945 57),Z5963,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4412,(R Z7357 u28 28),(R u1 Z405 1)⟩,⟨(R Z1233 u84 84),Z4982,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u44 Z2248 44),Z5510,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3430,Z6764,Z3430,Z3430⟩⟩,⟨⟨Z649,Z4654,Z7581,Z649⟩,⟨Z1559,(R Z5095 u84 84),Z1559,Z1559⟩,⟨(R u57 Z2518 57),Z5619,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3675,Z6885,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4002 u76 76),Z7048,(R u65 Z31 65)⟩,⟨(R Z885 u26 26),(R Z4817 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1847,Z5230,Z1847,Z1847⟩,⟨(R u62 Z2783 62),Z5745,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z289,(R Z4182 u84 84),Z7227,Z289⟩,⟨Z1106,(R Z4907 u84 84),Z1106,Z1106⟩,⟨Z2042,Z5437,Z2042,Z2042⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6405,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u106 Z473 106),Z4464,(R Z7421 u52 52),(R u106 Z473 106)⟩,⟨(R u90 Z1328 90),Z5000,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2319 u47 47),Z5530,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3500,Z6788,Z3500,Z3500⟩⟩,⟨⟨Z679,Z4704,(R Z7634 u95 95),Z679⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z5115 u84 84),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨Z2585,Z5639,Z2585,Z2585⟩,⟨Z3762,Z6904,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4038 u76 76),(R Z7073 u95 95),(R u65 Z66 65)⟩,⟨Z942,(R Z4835 u76 76),Z942,Z942⟩,⟨Z1874,Z5252,Z1874,Z1874⟩,⟨Z2821,Z5809,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z324 71),Z4242,Z7294,(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),Z4928,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u103 103),Z5457,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z3317,Z6717,Z3317,Z3317⟩⟩,⟨⟨Z532,Z4506,Z7462,Z532⟩,⟨Z1370,Z5032,Z1370,Z1370⟩,⟨(R u126 (R u106 Z2380 106) 126),Z5567,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3548,Z6811,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z716 7),(R Z4744 u76 76),(R Z7721 u52 52),(R u7 Z716 7)⟩,⟨Z1706,(R Z5135 u84 84),Z1706,Z1706⟩,⟨Z2613,Z5672,Z2613,Z2613⟩,⟨Z3806,Z6932,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z155,Z4090,Z7153,Z155⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4855 u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1928,Z5283,Z1928,Z1928⟩,⟨(R u119 Z2908 119),Z5839,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨(R u7 Z344 7),Z4356,Z7320,(R u7 Z344 7)⟩,⟨Z1200,Z4962,Z1200,Z1200⟩,⟨(R u106 Z2169 106),Z5486,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3375,(R Z6739 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R u44 Z561 44),Z4600,(R Z7513 u95 95),(R u44 Z561 44)⟩,⟨Z1470,(R Z5058 u84 84),Z1470,Z1470⟩,⟨(R u127 (R u111 Z2446 111) 127),Z5591,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,⟨Z3613,(R Z6840 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z782,(R (R Z4763 u76 76) u84 84),Z7798,Z782⟩,⟨(R u106 Z1755 106),(R Z5166 u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2693,Z5690,Z2693,Z2693⟩,⟨Z3858,Z6960,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3974 u76 76),Z7017,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z4802 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z5211,Z1818,Z1818⟩,⟨(R u119 Z2746 119),Z5730,(R u119 Z2746 119),(R u119 Z2746 119)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4148 u84 84),Z7202,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1078,(R Z4887 u76 76),Z1078,Z1078⟩,⟨Z1971,Z5422,Z1971,Z1971⟩,⟨(R u121 Z2962 121),Z6043,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4426,(R Z7390 u52 52),(R u65 Z424 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4986,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u44 Z2252 44),Z5515,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3446,Z6768,Z3446,Z3446⟩⟩,⟨⟨Z653,Z4666,(R Z7589 u28 28),Z653⟩,⟨(R Z1578 u63 63),(R Z5099 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2541 121),Z5623,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3691,Z6889,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4014 u76 76),Z7055,(R u1 Z36 1)⟩,⟨(R u90 Z899 90),(R Z4821 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1854,Z5235,Z1854,Z1854⟩,⟨(R u62 Z2790 62),Z5789,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z295,Z4202,(R Z7238 u28 28),Z295⟩,⟨Z1115,(R Z4912 u84 84),Z1115,Z1115⟩,⟨Z2056,Z5441,Z2056,Z2056⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),(R Z6493 u28 28),(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u106 (R u90 Z485 90) 106),Z4478,(R Z7434 u28 28),(R u106 (R u90 Z485 90) 106)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5006,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u111 Z2334 111),Z5539,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3506,Z6795,Z3506,Z3506⟩⟩,⟨⟨Z689,Z4716,(R (R Z7650 u28 28) u52 52),Z689⟩,⟨(R u1 Z1666 1),(R Z5120 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2590,Z5644,Z2590,Z2590⟩,⟨Z3778,Z6910,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4050 u84 84),Z7077,(R u65 Z70 65)⟩,⟨Z961,(R Z4841 u76 76),Z961,Z961⟩,⟨Z1894,Z5256,Z1894,Z1894⟩,⟨(R u127 (R u119 Z2860 119) 127),Z5818,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4316,(R Z7298 u95 95),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z4932,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z5462,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3328,Z6723,Z3328,Z3328⟩⟩,⟨⟨(R Z541 u76 76),Z4526,Z7489,(R Z541 u76 76)⟩,⟨(R Z1391 u123 123),Z5037,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 Z2388 126),Z5572,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3575,Z6818,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z736 71),(R Z4748 u76 76),(R (R (R Z7739 u28 28) u52 52) u95 95),(R u71 Z736 71)⟩,⟨(R Z1734 u42 42),(R Z5141 u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2638 u52 52) u55 55),Z5676,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,⟨Z3826,(R Z6936 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z162,Z4104,Z7174,Z162⟩,⟨Z1044,(R Z4869 u76 76),Z1044,Z1044⟩,⟨Z1937,Z5293,Z1937,Z1937⟩,⟨Z2916,Z5844,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z364 71),Z4364,Z7326,(R u71 Z364 71)⟩,⟨Z1207,Z4967,Z1207,Z1207⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z5491,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨Z3385,Z6748,Z3385,Z3385⟩⟩,⟨⟨Z603,Z4614,(R Z7525 u28 28),Z603⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5062 u84 84),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2469,Z5595,Z2469,Z2469⟩,⟨Z3617,(R (R Z6846 u28 28) u52 52),Z3617,Z3617⟩⟩,⟨⟨Z798,(R Z4769 u76 76),Z798,Z798⟩,⟨Z1761,(R Z5172 u84 84),Z1761,Z1761⟩,⟨Z2698,Z5695,Z2698,Z2698⟩,⟨Z3862,(R Z6969 u52 52),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3982 u76 76),Z7038,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z4807 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u44 Z1823 44),Z5219,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u119 Z2758 119),Z5735,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨Z263,(R Z4164 u84 84),Z7208,Z263⟩,⟨Z1084,(R Z4892 u76 76),Z1084,Z1084⟩,⟨Z1975,Z5426,Z1975,Z1975⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6245,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4440,Z7404,(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),Z4991,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2262 44),Z5519,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3456,Z6779,Z3456,Z3456⟩⟩,⟨⟨Z658,Z4680,(R (R Z7595 u28 28) u52 52),Z658⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5104 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u121 Z2548 121),Z5628,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3733,Z6893,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4022 u76 76),Z7060,(R u1 Z40 1)⟩,⟨(R u90 Z910 90),(R Z4826 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1863,Z5241,Z1863,Z1863⟩,⟨(R u126 Z2806 126),Z5794,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4212,(R Z7246 u52 52),(R u7 Z306 7)⟩,⟨(R Z1124 u94 94),(R Z4916 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2071,Z5447,Z2071,Z2071⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6527 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z499,Z4488,(R Z7442 u52 52),Z499⟩,⟨Z1359,Z5021,Z1359,Z1359⟩,⟨Z2348,Z5557,Z2348,Z2348⟩,⟨Z3515,Z6799,Z3515,Z3515⟩⟩,⟨⟨(R Z701 u94 94),(R Z4734 u76 76),(R (R Z7688 u28 28) u95 95),(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5124 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2599,Z5650,Z2599,Z2599⟩,⟨Z3784,Z6920,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4068,Z7100,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),(R Z4845 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1914,Z5263,Z1914,Z1914⟩,⟨(R u119 (R Z2874 u103 103) 119),Z5823,(R u119 (R Z2874 u103 103) 119),(R u119 (R Z2874 u103 103) 119)⟩⟩,⟨⟨(R u7 Z336 7),Z4333,Z7302,(R u7 Z336 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z4952,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5476,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3341,Z6731,Z3341,Z3341⟩⟩,⟨⟨Z547,Z4540,Z7495,Z547⟩,⟨(R u90 Z1424 90),Z5042,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2394 126),Z5578,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3593,(R Z6829 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z4754 u76 76) u84 84),(R (R Z7746 u28 28) u52 52),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u106 Z1743 106),(R Z5146 u84 84),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u119 Z2645 119),Z5681,(R u119 Z2645 119),(R u119 Z2645 119)⟩,⟨Z3830,Z6940,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4116,(R Z7178 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1051,(R Z4873 u76 76),Z1051,Z1051⟩,⟨Z1951,Z5298,Z1951,Z1951⟩,⟨(R Z2930 u128 128),Z5854,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4380,(R Z7333 u28 28),(R u71 Z368 71)⟩,⟨Z1222,Z4972,Z1222,Z1222⟩,⟨Z2189,Z5496,Z2189,Z2189⟩,⟨Z3412,Z6752,Z3412,Z3412⟩⟩,⟨⟨Z625,Z4628,Z7547,Z625⟩,⟨(R u62 Z1504 62),(R Z5067 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u111 Z2484 111),Z5601,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3633,Z6857,Z3633,Z3633⟩⟩,⟨⟨(R Z805 u76 76),(R Z4773 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1787,(R Z5176 u84 84),Z1787,Z1787⟩,⟨Z2706,Z5702,Z2706,Z2706⟩,⟨Z3873,Z6976,Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38474 ok38474)
