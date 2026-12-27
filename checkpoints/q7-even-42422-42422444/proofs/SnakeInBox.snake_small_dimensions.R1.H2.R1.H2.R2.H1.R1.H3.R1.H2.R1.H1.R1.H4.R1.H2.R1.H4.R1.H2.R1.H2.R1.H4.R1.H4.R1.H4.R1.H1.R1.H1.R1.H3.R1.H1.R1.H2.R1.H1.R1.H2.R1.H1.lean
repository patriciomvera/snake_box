import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s39774 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 130855843250256) (lf 90117)) (node (lf 253975) (lf 9371954879332323426328) (lf 253975) (lf 253975)) (node (lf 9371806279240076607646) (lf 1144050657679884352) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 141302345375905) (lf 7231979435594699227144) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13490069641) (lf 123154362793995) (lf 13490069641) (lf 13490069641)) (node (lf 125906229436579) (lf 9371765739143089799212) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 1080983771564343386) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 129207851638955) (lf 7231979437793722482700) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879456905) (lf 1144019867797536832) (lf 11879456905) (lf 11879456905)) (node (lf 1351104630041640972) (lf 119858847760470) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724082829) (lf 1144046262049292400) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445818464107209818288) (lf 7453367393773962166294) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 48929945346057) (lf 1008905282778824728) (lf 48929945346057) (lf 48929945346057)) (node (lf 6863008549520194945170) (lf 1035953270835429430) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569923) (lf 5682263782215928414216) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 7969930278730879074340) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335431) (lf 3178833) (lf 7969930296323065118788) (lf 1335431)) (node (lf 87046200935750735069642768) (lf 6863008536317934354460) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1597507) (lf 1035937872303800392) (lf 1597507) (lf 1597507)) (node (lf 15906676963) (lf 7969930263337716285448) (lf 15906676963) (lf 15906676963))) (node (node (lf 80999653353768227677749252) (lf 981870490002604060) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10847144907794593103878) (lf 116559775973420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101460473106039095304) (lf 136355549708400) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 8855504637150434525356) (lf 7010483405318030360596) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161207443) (lf 128657088667754) (lf 14161207443) (lf 14161207443)) (node (lf 3288719403) (lf 128658162745450) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 96766418878476) (lf 5436465223) (lf 5436465223)) (node (lf 141303956299993) (lf 108861986488346) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 7969714099905612644488) (lf 8855274908481676066840) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 855784546461073558) (lf 1116998273186922554) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1540279456911376406) (lf 7674521149379438624776) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3326235) (lf 7305703380186586021930) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 123705863905425) (lf 1117002669220233244) (lf 123705863905425) (lf 123705863905425)) (node (lf 112713432342723) (lf 8855473093253559795784) (lf 112713432342723) (lf 112713432342723)) (node (lf 15503777959) (lf 84671790792716) (lf 15503777959) (lf 15503777959))) (node (node (lf 81605370723245044590002182) (lf 112162266251275) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1368201) (lf 8855473077860397006892) (lf 1368201) (lf 1368201)) (node (lf 7969930299079227113608) (lf 1080992560946430038) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203907735727) (lf 6272586621870053474326) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108525703317) (lf 126459138850827) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 8264979114614571089974) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 118757993938976) (lf 1712209) (lf 1712209)) (node (lf 140204243271870) (lf 108862389141536) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 120409073901723) (lf 1117002668951797784) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466155454618) (lf 1144039662160953402) (lf 104466155454618) (lf 104466155454618)) (node (lf 136903761928345) (lf 7231862342004387381256) (lf 136903761928345) (lf 136903761928345)) (node (lf 3195179) (lf 104465416306736) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 15235063971) (lf 1117024659453116444) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 1117015866581188684) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2040009) (lf 7305676342096147333132) (lf 2040009) (lf 2040009))) (node (node (lf 1187857) (lf 1008906381418037302) (lf 1187857) (lf 1187857)) (node (lf 129204227498147) (lf 1144019870549000256) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314768067) (lf 1053967672163516512) (lf 129207314768067) (lf 129207314768067)) (node (lf 202317723713616) (lf 6494019608349008805910) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 84023517438318590189256710) (lf 8855139800492854706200) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16174686381) (lf 1117004869988352054) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556937) (lf 108864805060676) (lf 123709085556937) (lf 123709085556937)) (node (lf 3350935) (lf 7969759141945038684196) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 125354526818328) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372703) (lf 1144019866924793920) (lf 106115691372703) (lf 106115691372703)) (node (lf 8523620443) (lf 7969759126551875895304) (lf 8523620443) (lf 8523620443)) (node (lf 3440955) (lf 111063425695806) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 7969876249829001691198) (lf 155659)) (node (lf 12819112095) (lf 136354743910424) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028256) (lf 1117004871196311624) (lf 175926223028256) (lf 175926223028256)) (node (lf 140752589553824) (lf 7969849198544423469064) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 106507) (lf 116558434197528) (lf 106507) (lf 106507)) (node (lf 12148056197) (lf 9371783753541599313964) (lf 12148056197) (lf 12148056197)) (node (lf 1646665) (lf 126459139752038) (lf 1646665) (lf 1646665)) (node (lf 1062978719843958954) (lf 7674737324360576057356) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14027202705) (lf 136352864723016) (lf 14027202705) (lf 14027202705)) (node (lf 95119232770189) (lf 128654940913750) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 9372026979807314968678) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859795) (lf 7674737329858134196246) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233353) (lf 1144013271600185368) (lf 48930482233353) (lf 48930482233353)) (node (lf 99517749035156) (lf 9371981917422762115126) (lf 99517749035156) (lf 99517749035156)) (node (lf 119311307530389) (lf 7305577260705321746440) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293455) (lf 108862791794726) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597579) (lf 3473751) (lf 8781587036667273412678) (lf 1597579)) (node (lf 106113677910173) (lf 7084387479601361141788) (lf 106113677910173) (lf 106113677910173)) (node (lf 13356277955) (lf 1144024264971305032) (lf 13356277955) (lf 13356277955)) (node (lf 15906676901) (lf 7010429357724455305228) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293082253) (lf 136349911965724) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745419427) (lf 1008900880974135340) (lf 11745419427) (lf 11745419427)) (node (lf 119311039013063) (lf 1035947767908483158) (lf 119311039013063) (lf 119311039013063)) (node (lf 69826572574823) (lf 90169885884436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1220629) (lf 15301959766) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 1053968768722354278) (lf 3154468903) (lf 3154468903)) (node (lf 647243) (lf 1212436) (lf 647243) (lf 647243)) (node (lf 2105581) (lf 7231979445490303877146) (lf 2105581) (lf 2105581))) (node (node (lf 972865490711117960) (lf 1026926278357811224) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1107989974220062870) (lf 1117004870256787514) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48934106505241) (lf 7231817306008113594376) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211553) (lf 108863060230186) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9463472261) (lf 3424615) (lf 9463472261) (lf 9463472261)) (node (lf 8264866511433774596240) (lf 1080980469271363612) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125907840311491) (lf 1117021363870974024) (lf 125907840311491) (lf 125907840311491)) (node (lf 16712081639) (lf 87970325725196) (lf 16712081639) (lf 16712081639))) (node (node (lf 1433745) (lf 15302295563) (lf 1433745) (lf 1433745)) (node (lf 1450121) (lf 864791196093382710) (lf 1450121) (lf 1450121)) (node (lf 99740291179273090748661770) (lf 1144046255204073558) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485263) (lf 7674539171474529533974) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 99516339626117) (lf 139653278687358) (lf 99516339626117) (lf 99516339626117)) (node (lf 1450033) (lf 1116994974383554614) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 111062083518506) (lf 62128917192781) (lf 62128917192781)) (node (lf 17249067201) (lf 130852622024736) (lf 17249067201) (lf 17249067201))) (node (node (lf 8043618172539944263818) (lf 8855355973274968883224) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 1144050657277231162) (lf 1564735) (lf 1564735)) (node (lf 1117012018828214424) (lf 7231871349203642138632) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3522861) (lf 114361021104176) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 12013887651) (lf 98967589929004) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167501956) (lf 1117024662674341964) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 199018987479114) (lf 96766418878476) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 5435957261) (lf 1144014370239397942) (lf 5435957261) (lf 5435957261)) (node (lf 129205167055019) (lf 1035937877538422856) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058123378647646346) (lf 1117021365481586784) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194349) (lf 104463671476246) (lf 16175194349) (lf 16175194349))) (node (node (lf 100615985504407) (lf 7527046284777389129752) (lf 100615985504407) (lf 100615985504407)) (node (lf 16174817457) (lf 1035944474742407222) (lf 16174817457) (lf 16174817457)) (node (lf 132506252353737) (lf 5534653800828964536328) (lf 132506252353737) (lf 132506252353737)) (node (lf 3178761) (lf 7969786163542802956324) (lf 3178761) (lf 3178761))) (node (node (lf 87971467575436) (lf 1143997876692238360) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911309487) (lf 1026943873228472384) (lf 105015911309487) (lf 105015911309487)) (node (lf 8523571287) (lf 7305703361494888349704) (lf 8523571287) (lf 8523571287)) (node (lf 3277119) (lf 108864805060676) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 7969885257028256448574) (lf 77978150488493595035746308)) (node (lf 855771900802187414) (lf 1117021360649748504) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 141300197744817) (lf 125358554284104) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789635) (lf 7674728314962298044424) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155211) (lf 1008889888743620632) (lf 1155211) (lf 1155211)) (node (lf 125906229502117) (lf 954873083708637228) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852103) (lf 139653279285374) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726093) (lf 6051207677487115059220) (lf 15906726093) (lf 15906726093))) (node (node (lf 1812111379) (lf 981896878281670732) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577741) (lf 1008926175378800730) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027697860) (lf 1144050660901109872) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114800375) (lf 87971265249306) (lf 17114800375) (lf 17114800375))) (node (node (lf 88520954929289) (lf 8264961083723387158552) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638307581975) (lf 1117024661197946934) (lf 34638307581975) (lf 34638307581975)) (node (lf 118761551708308) (lf 5682272789415183171592) (lf 118761551708308) (lf 118761551708308)) (node (lf 3162391) (lf 130853024677926) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3162463) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454623) (lf 1026926278626246684) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624729795) (lf 9371927884122838220872) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 6272568601973985820684) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479093893) (lf 116559776407596) (lf 112710479093893) (lf 112710479093893)) (node (lf 15503581351) (lf 1026940573351362604) (lf 15503581351) (lf 15503581351)) (node (lf 114912455598217) (lf 1035951066443415638) (lf 114912455598217) (lf 114912455598217)) (node (lf 110621361578709332567638062) (lf 104463537258516) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 86321931657363) (lf 16644104278) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 1080992565509881962) (lf 7449468967) (lf 7449468967)) (node (lf 909391) (lf 114359276273686) (lf 909391) (lf 909391)) (node (lf 210015244632126) (lf 90170691190816) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 85232590831888008332066826) (lf 9371810764144247308312) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 172627486793770) (lf 136353670447162) (lf 172627486793770) (lf 172627486793770)) (node (lf 136904298930389) (lf 7231844327605877866504) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309861) (lf 130853293113386) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3539307) (lf 10000375941) (lf 10000375941)) (node (lf 8265006124671490523280) (lf 1026943870812553244) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 125908377215173) (lf 1144050658216755272) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892553) (lf 7969714092754625363980) (lf 1892553) (lf 1892553))) (node (node (lf 1695883) (lf 16644472971) (lf 1695883) (lf 1695883)) (node (lf 32438613270563) (lf 116560716267578) (lf 32438613270563) (lf 32438613270563)) (node (lf 120410416455883) (lf 1117015867520712794) (lf 120410416455883) (lf 120410416455883)) (node (lf 9372026984762366017742) (lf 7305631311597431685142) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6641530511650192507012) (lf 136355549110384) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11216124826914795126800) (lf 8265006136212335362102) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553310987325458780586000) (lf 114361021104176) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248952545) (lf 7305793446681575456800) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143888236565) (lf 125358553890840) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705591) (lf 1117004870659440704) (lf 69823216705591) (lf 69823216705591)) (node (lf 6107521051) (lf 7969741112153366380552) (lf 6107521051) (lf 6107521051)) (node (lf 3260721) (lf 7674701315354766327856) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 1315075282931302404) (lf 136351522848812) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 56630687899719) (lf 15302557782) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407546245323) (lf 7969786150348663422988) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288604689) (lf 981886982677020730) (lf 3288604689) (lf 3288604689)) (node (lf 8633913991695816810634) (lf 1144024268595511368) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388921869) (lf 1053968771943579750) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507191877809) (lf 114359276273686) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 819742003801809030) (lf 8486276976612030644248) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12550840499) (lf 1008906378532274230) (lf 12550840499) (lf 12550840499)) (node (lf 8265082710607389065360) (lf 76974940848136) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293449) (lf 114360215797796) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 8855419023669752184856) (lf 2214846491) (lf 2214846491)) (node (lf 140200551866527) (lf 9371954901322555981888) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 8781442887394336833544) (lf 1843297) (lf 1843297)) (node (lf 3473729) (lf 130855037943876) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 8781587032269226901566) (lf 1335429)) (node (lf 53330676293661) (lf 1144050654995529752) (lf 53330676293661) (lf 53330676293661)) (node (lf 140750441922736) (lf 1144030867007455304) (lf 140750441922736) (lf 140750441922736)) (node (lf 15504007331) (lf 7969885227341442498568) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155085) (lf 98966516621340) (lf 1155085) (lf 1155085)) (node (lf 1368103) (lf 8265060173910305767468) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1144040763417411686) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177901) (lf 84672327663636) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013707411) (lf 136353133191244) (lf 12013707411) (lf 12013707411)) (node (lf 1062946280693907596) (lf 125359359426656) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1062962225558880396) (lf 114358336749576) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114783927) (lf 93468823470106) (lf 17114783927) (lf 17114783927))) (node (node (lf 119307817394325) (lf 7084387477402337886232) (lf 119307817394325) (lf 119307817394325)) (node (lf 100617327796375) (lf 864793388808405050) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401671) (lf 82472499068936) (lf 5973401671) (lf 5973401671)) (node (lf 3293463) (lf 7969885243834116915238) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 106113677893777) (lf 9371810766343270563868) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235375299) (lf 9371954905720602493000) (lf 15235375299) (lf 15235375299)) (node (lf 16577847527) (lf 7231799293808627335180) (lf 16577847527) (lf 16577847527))) (node (node (lf 7526974222789667537028) (lf 1053936880133685292) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879637157) (lf 8855446056262632734764) (lf 11879637157) (lf 11879637157)) (node (lf 14564335817) (lf 131956697071702) (lf 14564335817) (lf 14564335817)) (node (lf 132507192090799) (lf 114359142055956) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108525670547) (lf 1053962168901124186) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 139654621200510) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 96767761055776) (lf 13893198023) (lf 13893198023)) (node (lf 140754603131118) (lf 7453277327278972731424) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 120407194837147) (lf 8265042148516679974936) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276699) (lf 1117015865373229114) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762026649) (lf 6272631650169745866760) (lf 136903762026649) (lf 136903762026649)) (node (lf 3260711) (lf 7674728333653995716650) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (node (lf 2886000675) (lf 9371954881531346681884) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 1008918473160179788) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040037) (lf 7969732107153134878732) (lf 2040037) (lf 2040037))) (node (node (lf 1433759) (lf 100064618528822) (lf 1433759) (lf 1433759)) (node (lf 90068884478223274941366282) (lf 125357211942976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314784459) (lf 9371981937213971415130) (lf 129207314784459) (lf 129207314784459)) (node (lf 9372026984762097385646) (lf 6272631657866327261206) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822230220957683957892) (lf 702645110525100056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953460911) (lf 1026930678417653814) (lf 12953460911) (lf 12953460911)) (node (lf 114912858317001) (lf 1769560) (lf 114912858317001) (lf 114912858317001)) (node (lf 3187075) (lf 91270471270436) (lf 3187075) (lf 3187075))) (node (node (lf 1279039888305635348) (lf 136353670168600) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691405487) (lf 1144030866470584384) (lf 106115691405487) (lf 106115691405487)) (node (lf 14698561690) (lf 7010528434717234380808) (lf 14698561690) (lf 14698561690)) (node (lf 3408183) (lf 7969885249331675054128) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9731907717) (lf 100064618266635) (lf 9731907717) (lf 9731907717)) (node (lf 12148056227) (lf 954863188103839788) (lf 12148056227) (lf 12148056227)) (node (lf 113812943986883) (lf 16644735062) (lf 113812943986883) (lf 113812943986883)) (node (lf 130307900137643) (lf 111060070252556) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10805715085) (lf 1080966174479351866) (lf 10805715085) (lf 10805715085)) (node (lf 26941055131685) (lf 119860995981402) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104460) (lf 1080992568731107434) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 17248952529) (lf 7453340372176197894166) (lf 17248952529) (lf 17248952529))) (node (node (lf 13745439023113) (lf 900818891721736216) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282388643) (lf 8486511180285328752694) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609772716176) (lf 7453115184498247565320) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3244301) (lf 7674701308757696561188) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 8486511163792654336024) (lf 2080595991) (lf 2080595991)) (node (lf 9371810785588751548590) (lf 1144039662563606592) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1585320401054597152) (lf 111059801817096) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195205) (lf 130855172161606) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 130856380121176) (lf 155653)) (node (lf 516127) (lf 1035953268822163480) (lf 516127) (lf 516127)) (node (lf 1581121) (lf 918844280918343752) (lf 1581121) (lf 1581121)) (node (lf 140752589619408) (lf 7305766411889671651336) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 13490135177) (lf 702645114081869848) (lf 13490135177) (lf 13490135177)) (node (lf 12148121765) (lf 7084387488397454164012) (lf 12148121765) (lf 12148121765)) (node (lf 1035937878814244998) (lf 136354073313370) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071986469458690250) (lf 7453340366678639755276) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14026940553) (lf 918844284475113544) (lf 14026940553) (lf 14026940553)) (node (lf 1351106279510409228) (lf 123157382692950) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886871749) (lf 139654621593726) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023651) (lf 7674728322658879438870) (lf 2023651) (lf 2023651))) (node (node (lf 18143619751945) (lf 125356406407192) (lf 18143619751945) (lf 18143619751945)) (node (lf 99517816152213) (lf 136354744156214) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569875) (lf 5903624711100845686792) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 93469628776486) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597575) (lf 3244369) (lf 7674755370644922777670) (lf 1597575)) (node (lf 87046201075363972919820304) (lf 7084369465202851627036) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4765294659) (lf 1053952271081717832) (lf 4765294659) (lf 4765294659)) (node (lf 15369789637) (lf 8781587002582412951560) (lf 15369789637) (lf 15369789637))) (node (node (lf 81000833945388945089052676) (lf 1008892087766876188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10847144912192639614982) (lf 125358554054700) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101460473106039078920) (lf 1144046260975550576) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1957999) (lf 7305631310497920057364) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 16644735115) (lf 12013756563) (lf 12013756563)) (node (lf 3288719399) (lf 131956697628784) (lf 3288719399) (lf 3288719399)) (node (lf 663631) (lf 104463000387596) (lf 663631) (lf 663631)) (node (lf 16712130777) (lf 114359544709146) (lf 16712130777) (lf 16712130777))) (node (node (lf 972865490711134356) (lf 1116994972370288664) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1107989974220161190) (lf 1026930678686089274) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 7969669054559328321544) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 7969786166841337839658) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454617) (lf 9371846795140289593372) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111478853827) (lf 1117019164847685704) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726941383) (lf 7010456379322219577356) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187979) (lf 14228553863) (lf 1187979) (lf 1187979)) (node (lf 11879620745) (lf 1117021361991925804) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 136355146186838) (lf 1663051) (lf 1663051)) (node (lf 140203773485287) (lf 84672461881366) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 99516071190661) (lf 16644866055) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040452263) (lf 1026922981836144694) (lf 16040452263) (lf 16040452263)) (node (lf 62127843434569) (lf 1359910) (lf 62127843434569) (lf 62127843434569)) (node (lf 17249067257) (lf 111061412429856) (lf 17249067257) (lf 17249067257))) (node (node (lf 120409073868947) (lf 9371846792941266337816) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155389082) (lf 8855473085556978401338) (lf 104466155389082) (lf 104466155389082)) (node (lf 1117015867454554312) (lf 7969732104954111623176) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244331) (lf 107763951239216) (lf 3244331) (lf 3244331)))) (node (node (node (lf 188423) (lf 3539313) (lf 188423) (lf 188423)) (node (lf 11476983971) (lf 1144050655263965212) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 9371954907919625748556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117024664420122824) (lf 7453250294686092181516) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1140957193) (lf 1053942377691824182) (lf 1140957193) (lf 1140957193)) (node (lf 129205167038635) (lf 918844287226576968) (lf 129205167038635) (lf 129205167038635)) (node (lf 8043708269824413548682) (lf 136354744500320) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202317723713584) (lf 93468555034646) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 84023517546408279848181766) (lf 1116978479695626264) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106114751766673) (lf 116560447062070) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724066449) (lf 114362497499206) (lf 114912724066449) (lf 114912724066449)) (node (lf 3482023) (lf 96768029491236) (lf 3482023) (lf 3482023))) (node (node (lf 88521223348365) (lf 1035911484024733720) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200686117047) (lf 1026940574693539904) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510272591) (lf 8781415865796572561416) (lf 6510272591) (lf 6510272591)) (node (lf 3473723) (lf 114361960628286) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286739) (lf 3424585) (lf 8781532989073698357310) (lf 286739)) (node (lf 10671579287) (lf 1144039659879251992) (lf 10671579287) (lf 10671579287)) (node (lf 1441187619047604256) (lf 9371864833728054919240) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214162190496) (lf 8781505937789120135176) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 221195) (lf 83571944112152) (lf 221195) (lf 221195)) (node (lf 15369412773) (lf 7379562415175108132908) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453701) (lf 128658163007594) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071985919098699946) (lf 7969885229540465754124) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7674638256168252833928) (lf 136352864755784) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 130303739125925) (lf 131953475846230) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 1144050660230021222) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 7969885235038023893014) (lf 1859763) (lf 1859763))) (node (node (lf 88520954929301) (lf 6863008534118911098904) (lf 88520954929301) (lf 88520954929301)) (node (lf 99517749035156) (lf 8855491097756464660534) (lf 99517749035156) (lf 99517749035156)) (node (lf 117112149942421) (lf 7453151213295266594824) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326223) (lf 111061815083046) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3342681) (lf 8781623065464292442182) (lf 1335443)) (node (lf 123705863954589) (lf 1116994972638724124) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624713411) (lf 8265123239698251857992) (lf 13624713411) (lf 13624713411)) (node (lf 15369543845) (lf 7305577262904345001996) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479126669) (lf 1144000076588236828) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282290339) (lf 125355868995628) (lf 12282290339) (lf 12282290339)) (node (lf 14027399367) (lf 1080983764853276758) (lf 14027399367) (lf 14027399367)) (node (lf 69826438324327) (lf 93468420816916) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10182728842672787832836) (lf 126452897726550) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4228243499) (lf 1080990366486626406) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 93468555034646) (lf 7449731147) (lf 7449731147)) (node (lf 2097388) (lf 7674737332057157451802) (lf 2097388) (lf 2097388))) (node (node (lf 1269787) (lf 8633941001194523066392) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 116560715497530) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 7969687068957837836296) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244321) (lf 111062083518506) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000343173) (lf 3359083) (lf 10000343173) (lf 10000343173)) (node (lf 8265006124671624773784) (lf 136353670201372) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 125908377182403) (lf 9371999941716876279880) (lf 125908377182403) (lf 125908377182403)) (node (lf 1974503) (lf 7010483400919983849484) (lf 1974503) (lf 1974503))) (node (node (lf 1695889) (lf 128654940913675) (lf 1695889) (lf 1695889)) (node (lf 96768164659336) (lf 125356540854326) (lf 96768164659336) (lf 96768164659336)) (node (lf 99740291233317385855918090) (lf 139654620758102) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773485231) (lf 6272613643467817746454) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670533) (lf 136354877718539) (lf 117108525670533) (lf 117108525670533)) (node (lf 62126769446957) (lf 7379562420672666271798) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192777) (lf 118758665027626) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249018097) (lf 7231979448788838760480) (lf 17249018097) (lf 17249018097))) (node (node (lf 8043618171440365453450) (lf 1117004867975086104) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356244535) (lf 1026930679088742464) (lf 35738356244535) (lf 35738356244535)) (node (lf 1117015867454455960) (lf 7305658325498614562824) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3178801) (lf 118759067680816) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 15235113123) (lf 125356406571052) (lf 15235113123) (lf 15235113123)) (node (lf 47833655337027) (lf 1144050658485190732) (lf 47833655337027) (lf 47833655337027)) (node (lf 199018987479082) (lf 7010555458514021908492) (lf 199018987479082) (lf 199018987479082))) (node (node (lf 2214731785) (lf 900822189384204346) (lf 2214731785) (lf 2214731785)) (node (lf 129205167022243) (lf 1053952276047937608) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058124478159274122) (lf 1117024664016519264) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952559) (lf 107762206408726) (lf 17248952559) (lf 17248952559))) (node (node (lf 6715326495144419672198) (lf 954857689203441688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16174686353) (lf 1080980471016194102) (lf 16174686353) (lf 16174686353)) (node (lf 123709085524113) (lf 6051162634893771505672) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211529) (lf 104464611000356) (lf 3211529) (lf 3211529))) (node (node (lf 86321998758028) (lf 8265123213309972791320) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015911309471) (lf 8486511185782886891584) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913153246644708950046) (lf 7453277314084833198088) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3309887) (lf 111063828348996) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 8781541996272953114686) (lf 1106053)) (node (lf 1318945) (lf 9371999915328597213208) (lf 1318945) (lf 1318945)) (node (lf 141300197744801) (lf 1053958874459881544) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789603) (lf 7969876220142187741192) (lf 15369789603) (lf 15369789603))) (node (node (lf 1269899) (lf 125354527252504) (lf 1269899) (lf 1269899)) (node (lf 125905692565637) (lf 1026930677746565164) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 1053968770869837926) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726061) (lf 82473304375316) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812127763) (lf 1008918476045942860) (lf 1812127763) (lf 1812127763)) (node (lf 130303739076749) (lf 125358956773466) (lf 130303739076749) (lf 130303739076749)) (node (lf 936861435992506508) (lf 1114120) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130791) (lf 7010483408616565243930) (lf 16712130791) (lf 16712130791))) (node (node (lf 119307817394327) (lf 1026920780799590424) (lf 119307817394327) (lf 119307817394327)) (node (lf 170428463505430) (lf 1144050657008795702) (lf 170428463505430) (lf 170428463505430)) (node (lf 972894631594852500) (lf 5903633718300100444168) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3211543) (lf 7305793449980110340134) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3211615) (lf 1089541) (lf 1089541)) (node (lf 88521223381137) (lf 8486367050803601473564) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161600707) (lf 1026943873765343304) (lf 14161600707) (lf 14161600707)) (node (lf 196819964190790) (lf 6493929530858903093260) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 112711552835717) (lf 94567328825388) (lf 112711552835717) (lf 112711552835717)) (node (lf 15503646887) (lf 1117012565898772524) (lf 15503646887) (lf 15503646887)) (node (lf 14564270277) (lf 1080987063388209238) (lf 14564270277) (lf 14564270277)) (node (lf 132507192090855) (lf 107762072190996) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516071190675) (lf 16643702795) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 136355146793066) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 130851950936086) (lf 14027448523) (lf 14027448523)) (node (lf 141304358953199) (lf 6494019613846566944800) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 85232590957989897410068490) (lf 7527172385566955733016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 172627486793754) (lf 1144030866067931194) (lf 172627486793754) (lf 172627486793754)) (node (lf 123709622493337) (lf 7305631303900850290696) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162407) (lf 7674701312056231444522) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 1335331) (lf 8486511165991677591580) (lf 1335331) (lf 1335331)) (node (lf 117111478853765) (lf 125358554316876) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712081637) (lf 90169349013516) (lf 16712081637) (lf 16712081637))) (node (node (lf 1302663) (lf 837769595577647158) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 136351925567546) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509478091) (lf 1080989269525135450) (lf 129206509478091) (lf 129206509478091)) (node (lf 9372026984762366017710) (lf 7453205264187376533526) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7822122132367603810436) (lf 139654620864638) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11216124835161333678096) (lf 1026926280371077174) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901283135817486237712) (lf 1605700) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17248952513) (lf 7674728328156437577760) (lf 17248952513) (lf 17248952513))) (node (node (lf 18143888236557) (lf 1035944472729141272) (lf 18143888236557) (lf 18143888236557)) (node (lf 96111964126363120197550110) (lf 116561118150720) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 190221619118106) (lf 8781397851398063046664) (lf 190221619118106) (lf 190221619118106)) (node (lf 3309873) (lf 7305793455477668479024) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9739988966106397196292) (lf 3473791) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1315075282931302404) (lf 1144013272942362668) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 98530627489893313900199942) (lf 126458065109078) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407546245291) (lf 104463000387596) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5436088337) (lf 1008908580441292858) (lf 5436088337) (lf 5436088337)) (node (lf 8633913990596238000266) (lf 125358017249356) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 42336231399437) (lf 1080990369707851878) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177937) (lf 118757322850326) (lf 16175177937) (lf 16175177937))) (node (node (lf 819742003734659206) (lf 8855211858086892765208) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12148170915) (lf 1080963973643943990) (lf 12148170915) (lf 12148170915)) (node (lf 8855378520966094717072) (lf 7010393326728413020168) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3326217) (lf 118758262374436) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 1117012564556595224) (lf 2214846487) (lf 2214846487)) (node (lf 140200551833775) (lf 1035953271506518080) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510288977) (lf 104462731952136) (lf 6510288977) (lf 6510288977)) (node (lf 3506497) (lf 111063962566726) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 8781623061066245931070) (lf 1597573)) (node (lf 53330676293657) (lf 1116987276057215004) (lf 53330676293657) (lf 53330676293657)) (node (lf 140750441922720) (lf 981894675970048072) (lf 140750441922720) (lf 140750441922720)) (node (lf 15772442819) (lf 8781541966586139164680) (lf 15772442819) (lf 15772442819))) (node (node (lf 24740957921293) (lf 819740903416971292) (lf 24740957921293) (lf 24740957921293)) (node (lf 30239724199971) (lf 8855355984270085161004) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933166948361) (lf 1080992567657365610) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676941) (lf 7010456383720266088468) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 119860995645530) (lf 14161191059) (lf 14161191059)) (node (lf 1062944631225090188) (lf 136354475704416) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062963875027648652) (lf 118756383326216) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16577781943) (lf 7305676349792728727578) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307280490633) (lf 954865385784950808) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015642742935) (lf 8265006138411358617658) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401623) (lf 7231799291609604079624) (lf 5973401623) (lf 5973401623)) (node (lf 3326231) (lf 7969930279830390702118) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3342687) (lf 4630585349) (lf 4630585349)) (node (lf 123705863938193) (lf 8043681221830785957916) (lf 123705863938193) (lf 123705863938193)) (node (lf 8338874188302428700867) (lf 1053967670552903752) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911047) (lf 7453160222693544607756) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046280383705464964) (lf 136350985707564) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11208532105) (lf 1117015864433705004) (lf 11208532105) (lf 11208532105)) (node (lf 119311039013001) (lf 16644866134) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203907735783) (lf 118757188632596) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136283283) (lf 136354072715354) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 7379535399074901999670) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 1310752) (lf 16040714443) (lf 16040714443)) (node (lf 1153061708850118846) (lf 8781442900588476366880) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 102814874558611) (lf 1026930676404387864) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 9371954898024021098554) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930377) (lf 6493992579054663139336) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309863) (lf 7453376411968333201450) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3408241) (lf 13221798021) (lf 13221798021)) (node (lf 11208532131) (lf 1080989265364385820) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 136353132757068) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876169) (lf 91268860657676) (lf 1876169) (lf 1876169))) (node (node (lf 1695903) (lf 100064886964278) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 1035933479491911744) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416439491) (lf 1117024663613866074) (lf 120410416439491) (lf 120410416439491)) (node (lf 9372022478413690945710) (lf 6493992586751244533782) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7822230220957885309060) (lf 1026906487148216344) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16174686383) (lf 8633977046484216512566) (lf 16174686383) (lf 16174686383)) (node (lf 123709085573325) (lf 1949806) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195139) (lf 93469494558756) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305635340) (lf 1144030863786229784) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691405471) (lf 1008911876090413120) (lf 106115691405471) (lf 106115691405471)) (node (lf 14698496154) (lf 7231889363602151653384) (lf 14698496154) (lf 14698496154)) (node (lf 3424567) (lf 7969930285327948841008) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10268778629) (lf 112159246352395) (lf 10268778629) (lf 10268778629)) (node (lf 15369281699) (lf 8486322023603420708908) (lf 15369281699) (lf 15369281699)) (node (lf 127007083520195) (lf 139652204838998) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407411962059) (lf 114358605185036) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456909) (lf 136351925231674) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131661) (lf 123159530864736) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920055308) (lf 136355147186282) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 17248952497) (lf 7969849206241004863510) (lf 17248952497) (lf 17248952497))) (node (node (lf 48929945346069) (lf 116560313384984) (lf 48929945346069) (lf 48929945346069)) (node (lf 12282388627) (lf 8855446061760190873654) (lf 12282388627) (lf 12282388627)) (node (lf 14698586323) (lf 7674476113383164837896) (lf 14698586323) (lf 14698586323)) (node (lf 3260685) (lf 8781505953182282924068) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 8634085116382599184408) (lf 4228112411) (lf 4228112411)) (node (lf 9371810785588751548574) (lf 9371981922920320254016) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 141302345441489) (lf 114358336749576) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227973) (lf 114362765934666) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 7305793463174249873470) (lf 286725)) (node (lf 10805829787) (lf 1053967667331678232) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 8043699260418551283784) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709555343520) (lf 7453340364479616499720) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 7379382255801213173892) (lf 837753102903230488) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611185285) (lf 7379535393577343860780) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177416278150) (lf 125359359688800) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1071986469458690218) (lf 7674701295563557027852) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879587985) (lf 116561655455816) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292645) (lf 15302295638) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 1117021365884239974) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 7969876227838769135638) (lf 2023635) (lf 2023635))) (node (node (lf 48930482233365) (lf 1080962876816883736) (lf 48930482233365) (lf 48930482233365)) (node (lf 12148162724) (lf 1144039661892517942) (lf 12148162724) (lf 12148162724)) (node (lf 981901281160872082) (lf 81372987424776) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244303) (lf 96768163708966) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204363) (lf 3342673) (lf 8781560015069509140550) (lf 1204363)) (node (lf 87046201075363972919787536) (lf 1116992773615435804) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033730115) (lf 1080973869248593992) (lf 5033730115) (lf 5033730115)) (node (lf 15369789605) (lf 8781623031379431981064) (lf 15369789605) (lf 15369789605))) (node (node (lf 81000834017446539126980612) (lf 125354795687964) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10847144912193109417990) (lf 1080980470345105452) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455614661) (lf 139654621462654) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856929895) (lf 7674566191972782178324) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161240211) (lf 119856096297046) (lf 14161240211) (lf 14161240211)) (node (lf 4228259887) (lf 16644866228) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 108861046964236) (lf 7449747535) (lf 7449747535)) (node (lf 17249018073) (lf 118757591285786) (lf 17249018073) (lf 17249018073))) (node (node (lf 972861642219094152) (lf 9371783742546483036184) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107989974220161174) (lf 1117002671233499194) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348809) (lf 8781325793804024987656) (lf 53332287348809) (lf 53332287348809)) (node (lf 3391773) (lf 104465013653546) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3359079) (lf 4630683653) (lf 4630683653)) (node (lf 123708011454609) (lf 1117004868243521564) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571876035) (lf 9371981927318366765128) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870067985174806694) (lf 7305604284502109274124) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187975) (lf 14228553867) (lf 1187975) (lf 1187975)) (node (lf 1450149) (lf 1117024660526858284) (lf 1450149) (lf 1450149)) (node (lf 58829979623499) (lf 1144042956669141078) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994831) (lf 7010456384819777716246) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117108257235077) (lf 16644866183) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040583343) (lf 8486340043499488362550) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 96768432144426) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249067249) (lf 114359947362336) (lf 17249067249) (lf 17249067249))) (node (node (lf 6862900449933387776138) (lf 8265060162915189489688) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816283967642) (lf 9371981919621785370682) (lf 102816283967642) (lf 102816283967642)) (node (lf 1008925627771322520) (lf 6272640657369000624136) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3309867) (lf 108863462883376) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 12013854883) (lf 918833291573428268) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 136354744336460) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 7674611223571009454092) (lf 1925227) (lf 1925227))) (node (node (lf 2214731789) (lf 1080963975187660854) (lf 2214731789) (lf 2214731789)) (node (lf 102816082649251) (lf 109963243077704) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634004080183119200394) (lf 8855473106447699329120) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657386792661942320) (lf 7010528442413815775254) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 84023517546408279781031942) (lf 9371648634557661675544) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132504104607917) (lf 981901279213862966) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353741) (lf 130855172161606) (lf 132506252353741) (lf 132506252353741)) (node (lf 3514795) (lf 7010555471708161441828) (lf 3514795) (lf 3514795))) (node (node (lf 720662262378037388) (lf 1053925882802651160) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200686117039) (lf 1117012567240949824) (lf 140200686117039) (lf 140200686117039)) (node (lf 8523620439) (lf 96766150443016) (lf 8523620439) (lf 8523620439)) (node (lf 3506491) (lf 118760007204926) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548883) (lf 3457353) (lf 7453376422963449479230) (lf 548883)) (node (lf 12819095707) (lf 1117019161626460184) (lf 12819095707) (lf 12819095707)) (node (lf 175926222913568) (lf 116561655021640) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504023779) (lf 7305793433487435923464) (lf 15504023779) (lf 15504023779))) (node (node (lf 352267) (lf 83572212547608) (lf 352267) (lf 352267)) (node (lf 15369281669) (lf 1116998272247398444) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964805) (lf 131956697890928) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177963) (lf 7969930265536739541004) (lf 16175177963) (lf 16175177963))) (node (node (lf 1204243) (lf 116561923891276) (lf 1204243) (lf 1204243)) (node (lf 130303739125901) (lf 16644472918) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 1117024664687607914) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 7674755344256643710998) (lf 1728691) (lf 1728691))) (node (node (lf 84122774184073) (lf 7084369463003828371480) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148048020) (lf 1117021362663014454) (lf 12148048020) (lf 12148048020)) (node (lf 119311307415701) (lf 7674512142180183867400) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195157) (lf 114360350015526) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3473755) (lf 1597587) (lf 1597587)) (node (lf 106113677910169) (lf 9371783744745506291740) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161584323) (lf 1026940575230410824) (lf 14161584323) (lf 14161584323)) (node (lf 1062975421309026468) (lf 5903633720499123699724) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 112711552868493) (lf 819749699509993516) (lf 112711552868493) (lf 112711552868493)) (node (lf 15503515811) (lf 136350985273388) (lf 15503515811) (lf 15503515811)) (node (lf 14564270279) (lf 136354072313942) (lf 14564270279) (lf 14564270279)) (node (lf 69826438291535) (lf 7305676346494193844244) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10182728842672787832836) (lf 128652189450326) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7449468971) (lf 136354878357606) (lf 7449468971) (lf 7449468971)) (node (lf 647239) (lf 1228822) (lf 647239) (lf 647239)) (node (lf 2089087) (lf 7969930273233320935450) (lf 2089087) (lf 2089087))) (node (node (lf 32437539397651) (lf 8855301930079440338968) (lf 32437539397651) (lf 32437539397651)) (node (lf 1531963) (lf 125358554169402) (lf 1531963) (lf 1531963)) (node (lf 1549291054346977304) (lf 87970057289736) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3277089) (lf 114360618450986) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074084997) (lf 3391851) (lf 11074084997) (lf 11074084997)) (node (lf 8265006124671624773776) (lf 1008892084881113116) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111747322053) (lf 1117024662405906504) (lf 117111747322053) (lf 117111747322053)) (node (lf 16711999689) (lf 7305631306099873546252) (lf 16711999689) (lf 16711999689))) (node (node (lf 1302667) (lf 131953475846155) (lf 1302667) (lf 1302667)) (node (lf 1400875) (lf 1080963978207559734) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 8486511200076538052698) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773452495) (lf 87970996813846) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117110136348821) (lf 136355146457194) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695672337) (lf 954868686333149238) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750363153) (lf 130853293113386) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249018081) (lf 7674701306558673305632) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618172539877081226) (lf 116558433796120) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823350956091) (lf 1117002671636152384) (lf 69823350956091) (lf 69823350956091)) (node (lf 9150593986187708924056) (lf 7453232278088559411208) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3211569) (lf 130853695766576) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 8338730055520019054755) (lf 1035926881885274156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56629748359235) (lf 119860995244118) (lf 56629748359235) (lf 56629748359235)) (node (lf 1630363545428901930) (lf 7305703363693911605260) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288473609) (lf 116560715931706) (lf 3288473609) (lf 3288473609)) (node (lf 6862972516324592599178) (lf 1080973873812209736) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 9372026976508780085344) (lf 1679437) (lf 1679437)) (node (lf 16175194321) (lf 108861718052886) (lf 16175194321) (lf 16175194321))) (node (node (lf 711652314142883974) (lf 774702704563159064) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8855301943827497320592) (lf 136353670414390) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353681) (lf 6272523563778688778248) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227913) (lf 107763145932836) (lf 3227913) (lf 3227913))) (node (node (lf 87971467526284) (lf 1026940572009185304) (lf 87971467526284) (lf 87971467526284)) (node (lf 140200551866551) (lf 8634085138372831739968) (lf 140200551866551) (lf 140200551866551)) (node (lf 12913288357932333383710) (lf 7674638242969750470664) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 3350935) (lf 114362363281476) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 7969903271426765963326) (lf 1138821)) (node (lf 35736342732825) (lf 1117024659184680984) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197630113) (lf 1080980472224153672) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772475619) (lf 8781532959386884407304) (lf 15772475619) (lf 15772475619))) (node (node (lf 1400971) (lf 136349643530264) (lf 1400971) (lf 1400971)) (node (lf 125906229436549) (lf 1117002670293975084) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964745) (lf 1080990368634110054) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177957) (lf 7231799298206673846292) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 1053954472319729740) (lf 10134659219) (lf 10134659219)) (node (lf 792728653582860428) (lf 136354073051226) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707800064226900869260) (lf 104462731952136) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712130743) (lf 7305631313796454940698) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307280507017) (lf 1116992773347000344) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642841255) (lf 7379562422871689527354) (lf 105015642841255) (lf 105015642841255)) (node (lf 117112082825364) (lf 6124994647185017716744) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227927) (lf 7674728331454972461094) (lf 3227927) (lf 3227927)))) (node (node (node (lf 872488965) (lf 3244383) (lf 872488965) (lf 872488965)) (node (lf 106113677893785) (lf 8633941003393546321948) (lf 106113677893785) (lf 106113677893785)) (node (lf 15235342531) (lf 8855446071655795523656) (lf 15235342531) (lf 15235342531)) (node (lf 196819964190758) (lf 82472767504396) (lf 196819964190758) (lf 196819964190758))) (node (node (lf 112711552966797) (lf 981879286095626284) (lf 112711552966797) (lf 112711552966797)) (node (lf 127005875298467) (lf 9371927868729675431980) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502109321) (lf 136354475016278) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203907735787) (lf 108861583835156) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108257235091) (lf 139647305891926) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 1144042960293183594) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 93468823470106) (lf 14027448519) (lf 14027448519)) (node (lf 141304358953151) (lf 7010528447911373914144) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 87421711769747) (lf 954873082366459928) (lf 87421711769747) (lf 87421711769747)) (node (lf 172627285327898) (lf 136351924797498) (lf 172627285327898) (lf 172627285327898)) (node (lf 136903762026697) (lf 7674566185375712411656) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211559) (lf 7969849217236121141290) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 2617548835) (lf 8634085118581622439964) (lf 2617548835) (lf 2617548835)) (node (lf 125907571875973) (lf 136353670594636) (lf 125907571875973) (lf 125907571875973)) (node (lf 1974501) (lf 7010501415318493364236) (lf 1974501) (lf 1974501))) (node (node (lf 1433735) (lf 864791193341919286) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 105565196566592) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410282221763) (lf 136354744451162) (lf 120410282221763) (lf 120410282221763)) (node (lf 8855513644349823500462) (lf 7674566193072293806102) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7822230220957885309074) (lf 7379400274593406222360) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879702701) (lf 8486367065097252634678) (lf 11879702701) (lf 11879702701)) (node (lf 101553901350691461298487312) (lf 1654858) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17248821441) (lf 7674737335355692335136) (lf 17248821441) (lf 17248821441))) (node (node (lf 15944730714125) (lf 1053958871238656024) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251527134608588390430) (lf 125358554218560) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 120410684874907) (lf 6494019600652427411464) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326257) (lf 7674728336952530599984) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9740205138888510980100) (lf 3539327) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 160531180961796) (lf 6863008545114027376684) (lf 160531180961796) (lf 160531180961796)) (node (lf 98531217785703672605851654) (lf 128657088397398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307900334283) (lf 107761535320076) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 5436219409) (lf 1035930178205564986) (lf 5436219409) (lf 5436219409)) (node (lf 8633913991695749628042) (lf 1080976072835465292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388872717) (lf 136354878750822) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177905) (lf 130851950936086) (lf 16175177905) (lf 16175177905))) (node (node (lf 1253401) (lf 1116987275788779544) (lf 1253401) (lf 1253401)) (node (lf 12148170899) (lf 1144014369366655030) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906966672) (lf 7231754255613330292744) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3178765) (lf 130852890460196) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 9371927857734559154200) (lf 4228128799) (lf 4228128799)) (node (lf 140200551833759) (lf 1053967670016032832) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510288929) (lf 107761266884616) (lf 6510288929) (lf 6510288929)) (node (lf 3522881) (lf 114362497499206) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3440973) (lf 7674737355146901635140) (lf 1138823)) (node (lf 53330676293649) (lf 1080962877085319196) (lf 53330676293649) (lf 53330676293649)) (node (lf 1153027620231053472) (lf 1008916274136924232) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15772442787) (lf 7674755336560062316552) (lf 15772442787) (lf 15772442787))) (node (node (lf 24740957888517) (lf 116558702665756) (lf 24740957888517) (lf 24740957888517)) (node (lf 56628540203047) (lf 1117004869317263404) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852041) (lf 136355147055210) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676909) (lf 7305604288900155785236) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 123159530528864) (lf 10403111059) (lf 10403111059)) (node (lf 1062946280693858444) (lf 1144037462735044704) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 81373255860236) (lf 1695823) (lf 1695823)) (node (lf 1144050661371723958) (lf 104463939911706) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 119307817394313) (lf 837753099346460696) (lf 119307817394313) (lf 119307817394313)) (node (lf 135802505322663) (lf 1026926280639512634) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106488855) (lf 7305586267904576503816) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195163) (lf 96768432144426) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454621) (lf 8265042150715703230492) (lf 123708011454621) (lf 123708011454621)) (node (lf 1613893) (lf 136354744303688) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 7674521151578461880332) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980976582794) (lf 1144008872681259052) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1368229) (lf 9371954890327439704108) (lf 1368229) (lf 1368229)) (node (lf 14027399305) (lf 139653278580822) (lf 14027399305) (lf 14027399305)) (node (lf 132507192058031) (lf 130851816718356) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86321931657349) (lf 1144034161448697946) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819226795) (lf 954865387798216758) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 104464342564896) (lf 16040714439) (lf 16040714439)) (node (lf 140754603131070) (lf 104464342564896) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 120407060603027) (lf 8633977029991542095896) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816351084699) (lf 1080989267377651770) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622395033) (lf 90169080578056) (lf 123709622395033) (lf 123709622395033)) (node (lf 3326247) (lf 7674737340853250474026) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7231862348606289805445) (lf 3441009) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11476967587) (lf 136354743943196) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 8265123241897275113548) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040049) (lf 93467883945996) (lf 2040049) (lf 2040049))) (node (node (lf 1695919) (lf 981884783653765174) (lf 1695919) (lf 1695919)) (node (lf 129204361732267) (lf 1080969475765698624) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206509461699) (lf 9372026973210245202010) (lf 129206509461699) (lf 129206509461699)) (node (lf 1974385) (lf 90170020102166) (lf 1974385) (lf 1974385))) (node (node (lf 47832447000599) (lf 8486204919017992585240) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460909) (lf 1117002670965063734) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573321) (lf 107764890763326) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293443) (lf 7010528450110397169700) (lf 3293443) (lf 3293443))) (node (node (lf 88521223397525) (lf 981868287690981400) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200686117051) (lf 125357211172928) (lf 140200686117051) (lf 140200686117051)) (node (lf 120410617757850) (lf 7453250292487068925960) (lf 120410617757850) (lf 120410617757850)) (node (lf 3359035) (lf 107764890763326) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13490004101) (lf 9060401163) (lf 13490004101) (lf 13490004101)) (node (lf 99517413499043) (lf 8855256905078282829868) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007486173379) (lf 1008926177526284378) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407411962027) (lf 118756651761676) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14026940557) (lf 1144016569262653498) (lf 14026940557) (lf 14026940557)) (node (lf 24741897609229) (lf 15302557876) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 1144042963514409066) (lf 114912724082885) (lf 114912724082885)) (node (lf 16174948529) (lf 8781505945485701529622) (lf 16174948529) (lf 16174948529))) (node (node (lf 18143619768329) (lf 98966247751704) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824099) (lf 1117015865104793654) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 7969624018563054534664) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 7674737337554715590692) (lf 3293453) (lf 3293453))) (node (node (lf 253979) (lf 8855446045267516456984) (lf 253979) (lf 253979)) (node (lf 9371810785588751483038) (lf 1117021363334103104) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123709622460577) (lf 118756383326216) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342661) (lf 118760812511306) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 7674728344649111994430) (lf 548869)) (node (lf 10805829783) (lf 1080989265095950360) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028272) (lf 1026932878648901704) (lf 175926223028272) (lf 175926223028272)) (node (lf 140752589619360) (lf 7674701293364533772296) (lf 140752589619360) (lf 140752589619360))) (node (node (lf 1138699) (lf 918817896196046872) (lf 1138699) (lf 1138699)) (node (lf 15369347237) (lf 1116994973712465964) (lf 15369347237) (lf 15369347237)) (node (lf 1035941177349128326) (lf 136354475966560) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071986469458493610) (lf 8781505939988143390732) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14027071633) (lf 125357748445256) (lf 14027071633) (lf 14027071633)) (node (lf 97318390292621) (lf 126455917625430) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871693) (lf 1117024664419172454) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023603) (lf 7453376400973216923670) (lf 2023603) (lf 2023603))) (node (node (lf 48929945329673) (lf 136351522684952) (lf 48929945329673) (lf 48929945329673)) (node (lf 12148162708) (lf 8855473083357955145782) (lf 12148162708) (lf 12148162708)) (node (lf 119311307530437) (lf 7231790284410349322248) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260687) (lf 107763280150566) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335435) (lf 3408215) (lf 7969930297422576746566) (lf 1335435)) (node (lf 88521357631641) (lf 9371765730346996776988) (lf 88521357631641) (lf 88521357631641)) (node (lf 5033746499) (lf 136352864321608) (lf 5033746499) (lf 5033746499)) (node (lf 15906676933) (lf 81373255860236) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017453136196747268) (lf 1053928084040663068) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 88859811120685952352403462) (lf 136353670332460) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 125358956036182) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574827) (lf 7969714097152671875092) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7748434236364146507923) (lf 123154631229526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449485359) (lf 139653279023230) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 114358605185036) (lf 5302214727) (lf 5302214727)) (node (lf 140754200477912) (lf 130852219371546) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 972865490711134344) (lf 8265006119719660945432) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1107986125593821334) (lf 9371846811632964010042) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348761) (lf 84671522357256) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178785) (lf 107763548586026) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630814725) (lf 3408231) (lf 4630814725) (lf 4630814725)) (node (lf 7084274890716363292816) (lf 125358553923612) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 117111747289283) (lf 8855491107652069310536) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892581) (lf 7453178237092054122508) (lf 1892581) (lf 1892581))) (node (node (lf 1302673) (lf 12080701526) (lf 1302673) (lf 1302673)) (node (lf 1351817) (lf 1144050656337707052) (lf 1351817) (lf 1351817)) (node (lf 99739700883462732043010058) (lf 136355548889174) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411994799) (lf 7231817313704694988822) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117110136316053) (lf 16644866187) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715651750) (lf 8855274924974350483510) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418185) (lf 104465013653546) (lf 62127843418185) (lf 62127843418185)) (node (lf 17249067233) (lf 118757993938976) (lf 17249067233) (lf 17249067233))) (node (node (lf 8043492070650799079562) (lf 1026932875427676184) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855786745484361882) (lf 1117024661466382394) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1117015867454554264) (lf 91268592222216) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3457325) (lf 111062486171696) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 15235080355) (lf 116560313548844) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 1117021364139409484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076604459) (lf 7969759128750899150860) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473613) (lf 136351656796214) (lf 3288473613) (lf 3288473613)) (node (lf 129204361715875) (lf 125357748813896) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634058124478226456714) (lf 9371981940512506298464) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 202317723467824) (lf 96767089967126) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 100615582834835) (lf 7379472332187444281368) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953460881) (lf 125358554136630) (lf 12953460881) (lf 12953460881)) (node (lf 123709085556881) (lf 118761215164496) (lf 123709085556881) (lf 123709085556881)) (node (lf 3383707) (lf 7305703376888051138596) (lf 3383707) (lf 3383707))) (node (node (lf 87971467575444) (lf 136349643096088) (lf 87971467575444) (lf 87971467575444)) (node (lf 140200686117023) (lf 9371927879724791709760) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510272543) (lf 7231916385199915925512) (lf 6510272543) (lf 6510272543)) (node (lf 3162431) (lf 130854635290686) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548899) (lf 3162443) (lf 7674737351848366751806) (lf 548899)) (node (lf 12819095703) (lf 8855491081263790243864) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 1008922878186094664) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772459235) (lf 7453367386077380771848) (lf 15772459235) (lf 15772459235))) (node (node (lf 614411) (lf 981868290979348504) (lf 614411) (lf 614411)) (node (lf 99517413499013) (lf 9371810775139363586092) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 16644866260) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726117) (lf 5903633724897170210836) (lf 15906726117) (lf 15906726117))) (node (node (lf 1543675923) (lf 112159514869836) (lf 1543675923) (lf 1543675923)) (node (lf 97318390243469) (lf 139650057355350) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 1144050660498456682) (lf 130305886822541) (lf 130305886822541)) (node (lf 135255098540210) (lf 7969930271034297679894) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 119307280507029) (lf 954863186761662488) (lf 119307280507029) (lf 119307280507029)) (node (lf 1499191) (lf 9371999931821271629878) (lf 1499191) (lf 1499191)) (node (lf 118761551708356) (lf 7969660047360073564168) (lf 118761551708356) (lf 118761551708356)) (node (lf 3293461) (lf 118758396592166) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597603) (lf 3490139) (lf 1597603) (lf 1597603)) (node (lf 123705863954585) (lf 7379562406379015110684) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235326147) (lf 8486484168583169130568) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 6051207673089068548108) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 837764098019508268) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282355879) (lf 1144008871808516140) (lf 12282355879) (lf 12282355879)) (node (lf 14027399365) (lf 125359358738518) (lf 14027399365) (lf 14027399365)) (node (lf 110620845065368920025317422) (lf 96766955749396) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1243006692703223812) (lf 131950455947350) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4228243495) (lf 1144040761269928038) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 111060741341206) (lf 7449731143) (lf 7449731143)) (node (lf 8523735103) (lf 8781587012478017601562) (lf 8523735103) (lf 8523735103))) (node (node (lf 50031738724379) (lf 1116998270905221144) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 1080980471284629562) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493385) (lf 7010483398720960593928) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195173) (lf 118758665027626) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3457387) (lf 13221568645) (lf 13221568645)) (node (lf 8265006124671624741008) (lf 136349911531548) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125907840344261) (lf 9372026963314640552008) (lf 125907840344261) (lf 125907840344261)) (node (lf 2040039) (lf 7674566187574735667212) (lf 2040039) (lf 2040039))) (node (node (lf 1433739) (lf 16644472843) (lf 1433739) (lf 1433739)) (node (lf 32438747504683) (lf 136351657132086) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813212455107) (lf 8855446081551400173658) (lf 113813212455107) (lf 113813212455107)) (node (lf 140203773452463) (lf 7231844335302459260950) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136283269) (lf 1144042957541720170) (lf 117110136283269) (lf 117110136283269)) (node (lf 11215908654132681342992) (lf 864791189785149494) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192721) (lf 1441840) (lf 62128917192721) (lf 62128917192721)) (node (lf 17249018049) (lf 7969849211738563002400) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 1008922874964869144) (lf 1286173) (lf 1286173)) (node (lf 69823350956087) (lf 9371846814931498893376) (lf 69823350956087) (lf 69823350956087)) (node (lf 1794139) (lf 7674593206973476683784) (lf 1794139) (lf 1794139)) (node (lf 3244337) (lf 7305766433879904206896) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (node (lf 1351717) (lf 1080962878159061036) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 123159530176598) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407546245347) (lf 7674638245168773726220) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 5435957257) (lf 102263910219834) (lf 5435957257) (lf 5435957257)) (node (lf 8633859947400709554314) (lf 136352865091656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 1144050659827368032) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194289) (lf 111060741341206) (lf 16175194289) (lf 16175194289))) (node (node (lf 819738705199775878) (lf 1026915283241369624) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12282405043) (lf 1144030865799495734) (lf 12282405043) (lf 12282405043)) (node (lf 8855446076609906966728) (lf 6493884492663606050824) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3260681) (lf 108862657576996) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 8634058094784834912280) (lf 1302559) (lf 1302559)) (node (lf 140200551866543) (lf 1117015865775882304) (lf 140200551866543) (lf 140200551866543)) (node (lf 12913288357932064948254) (lf 7969786148149640167432) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3375425) (lf 118760409858116) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 7969930293024530235454) (lf 1204357)) (node (lf 53328528777241) (lf 9372026936926361485336) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115624206496) (lf 136353670561864) (lf 106115624206496) (lf 106115624206496)) (node (lf 15504007363) (lf 7674737322161552801800) (lf 15504007363) (lf 15504007363))) (node (node (lf 1663115) (lf 1143997877564981272) (lf 1663115) (lf 1663115)) (node (lf 8412526040113556504708) (lf 9371846803936382615596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 136354878619750) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177933) (lf 7969669061156398088212) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094675) (lf 1080976070084001868) (lf 10403094675) (lf 10403094675)) (node (lf 1062946280693907620) (lf 1144034164200161370) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062963875027697804) (lf 108860778528776) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114783975) (lf 7674566195271317061658) (lf 17114783975) (lf 17114783975))) (node (node (lf 88520954912905) (lf 9371765728147973521432) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642841239) (lf 954868686601584698) (lf 105015642841239) (lf 105015642841239)) (node (lf 118761551593620) (lf 6272568599774962565128) (lf 118761551593620) (lf 118761551593620)) (node (lf 3277079) (lf 7674737338654227218470) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3277151) (lf 1409359877) (lf 1409359877)) (node (lf 123705863938201) (lf 1116998271173656604) (lf 123705863938201) (lf 123705863938201)) (node (lf 14161633475) (lf 1117015866312753224) (lf 14161633475) (lf 14161633475)) (node (lf 16040911075) (lf 7010438364923710062604) (lf 16040911075) (lf 16040911075))) (node (node (lf 6346382602072256233604) (lf 1035922481624170540) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8486322024707295297670) (lf 1026943871886295084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495625) (lf 126459138850902) (lf 13490495625) (lf 13490495625)) (node (lf 132507192090831) (lf 111060607123476) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 99516339626131) (lf 1008926172627337306) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 136355549446256) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 108861986488346) (lf 16040730831) (lf 16040730831)) (node (lf 140204310388927) (lf 96767761055776) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 102815008792731) (lf 900803494129762328) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276715) (lf 1144016568389910586) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311307448473) (lf 7969714090555602108424) (lf 119311307448473) (lf 119311307448473)) (node (lf 3227943) (lf 8781505956480817807402) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (node (lf 2885984291) (lf 1117015863359963164) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 981896874993303628) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711983305) (lf 7305649320498383061004) (lf 16711983305) (lf 16711983305))) (node (node (lf 1695879) (lf 918834388870463542) (lf 1695879) (lf 1695879)) (node (lf 90067113590792198824411146) (lf 981890283963367488) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206375243971) (lf 1144039664308437082) (lf 129206375243971) (lf 129206375243971)) (node (lf 9372026984762365821102) (lf 7969714098252183502870) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7822230218758660702340) (lf 954848893110288408) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751783085) (lf 1116998272918487094) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901350691461298454544) (lf 1704016) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9482770504547611443392) (lf 7969930276531855818784) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 18143888187405) (lf 1080980469002928152) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405495) (lf 136353670496320) (lf 106115691405495) (lf 106115691405495)) (node (lf 14698561738) (lf 93467615510536) (lf 14698561738) (lf 14698561738)) (node (lf 3359031) (lf 7674737344151785357360) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205143286557491204) (lf 83571943604235) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11611185315) (lf 7084369473998944649260) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 131955623329878) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307900334251) (lf 108861046964236) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 9731940489) (lf 1053944576715079738) (lf 9731940489) (lf 9731940489)) (node (lf 1417261) (lf 136353133527116) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104516) (lf 1144040764491153510) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507057660081) (lf 7305766419586253045782) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18143619768341) (lf 9371720692151699734552) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550856883) (lf 1117012566569861174) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609906933904) (lf 7305541231908302716936) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3195149) (lf 7305766427282834440228) (lf 3195149) (lf 3195149))) (node (node (lf 270367) (lf 1026943870544117784) (lf 270367) (lf 270367)) (node (lf 7084410014100092207262) (lf 136354744238144) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510223393) (lf 108860778528776) (lf 6510223393) (lf 6510223393)) (node (lf 3547567) (lf 118760544075846) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3539277) (lf 7969885260326791331908) (lf 1204359)) (node (lf 87045020344130017658339344) (lf 136351522717724) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 140750441808032) (lf 125357748043848) (lf 140750441808032) (lf 140750441808032)) (node (lf 8634112179769926238370) (lf 7969903241739952013320) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 42334217805837) (lf 85771235803164) (lf 42334217805837) (lf 42334217805837)) (node (lf 10846928735012479320070) (lf 9371864818334892130348) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101460473106039095364) (lf 1144042962440667242) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906480301) (lf 87970862596116) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 15302557835) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 126459139489894) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 87970325725196) (lf 5436465227) (lf 5436465227)) (node (lf 17249018103) (lf 107762474844186) (lf 17249018103) (lf 17249018103))) (node (node (lf 720660063086346376) (lf 1026922979822878744) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 135801968320663) (lf 8486367067296275890234) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839052823) (lf 7453160220494521352200) (lf 5839052823) (lf 5839052823)) (node (lf 3277083) (lf 7010555475006696325162) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 106113677861009) (lf 1026930676672823324) (lf 106113677861009) (lf 106113677861009)) (node (lf 11953832472922519257092) (lf 8634112164368642523208) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577781959) (lf 6272586616372495335436) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980775231620) (lf 109963242962955) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450151) (lf 136354744074284) (lf 1450151) (lf 1450151)) (node (lf 14564270217) (lf 1144040757645852758) (lf 14564270217) (lf 14564270217)) (node (lf 140203907735759) (lf 7969885233938512265236) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 99516339658901) (lf 1144037459983581280) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 837769592020877366) (lf 16040452267) (lf 16040452267)) (node (lf 1071971074416656582) (lf 108862389141536) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 140754603065534) (lf 107762877497376) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 120409073885339) (lf 8855337958876459368472) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155454634) (lf 136354744188986) (lf 104466155454634) (lf 104466155454634)) (node (lf 136904298930329) (lf 7010501413119470108680) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162411) (lf 7969930282029413957674) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 12013838499) (lf 1117021360918183964) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167502018) (lf 1117012568046256204) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1974473) (lf 7010528436916257636364) (lf 1974473) (lf 1974473))) (node (node (lf 7600842271574581133446) (lf 1008906381149601846) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 102815948431523) (lf 136352328220736) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314800843) (lf 1144050659424714842) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856716849) (lf 91269531746326) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84022336846697872777953286) (lf 8633778871607937433624) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686289) (lf 9371846809433940754486) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353743) (lf 118760007204926) (lf 132506252353743) (lf 132506252353743)) (node (lf 3318163) (lf 7305676355290286866468) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397517) (lf 1008889885857857560) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691372719) (lf 136352327450688) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510305367) (lf 7674611221371986198536) (lf 6510305367) (lf 6510305367)) (node (lf 3391803) (lf 108864402407486) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10268844169) (lf 119856096296967) (lf 10268844169) (lf 10268844169)) (node (lf 125905692565667) (lf 1116992774689177644) (lf 125905692565667) (lf 125905692565667)) (node (lf 927851487757353094) (lf 1035947775290556506) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407411765419) (lf 130851279847436) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10805715081) (lf 136352327884864) (lf 10805715081) (lf 10805715081)) (node (lf 26941055082509) (lf 16644735156) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 136355549839472) (lf 130306155323595) (lf 130306155323595)) (node (lf 141303419117745) (lf 7305793441184017317910) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 48930482233367) (lf 981883685014552600) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550824083) (lf 9371954895824997842998) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 5534689829625983565832) (lf 14295916691) (lf 14295916691)) (node (lf 3326221) (lf 7969885242734605287460) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 1117015863091527704) (lf 4228112407) (lf 4228112407)) (node (lf 9371810785588483047582) (lf 1117024661869035584) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345441441) (lf 130851011411976) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162439) (lf 118761215164496) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p39774 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4172817c06d205d45d63a3872a8f7f1efc16c51738d361caa8b8c6110875087e10f8072a1ab081c035818b21a945be30d8030a2db04540b7c06b02dd1f1e43087c6a20f03b4883516b8a1a41328b4c20702e301ac0b8516581f2024405c80b70492459412351678d3e0c5a878c32501e210141a747c1a1e21f028b2c7552081458e2fe8576a2c317fc395448780de121a8afc6930631457635a915b8e8a1cfa869c1070ae51fae41c87eaa1933e2c1c88eee902f07fc86947bb8fda205a3bec32301ce432417d877c8ebb00443ae87baa2b3043c0bb815ea2af00b42335045812a4112258c04f0961430e19f86da8183030436f90c2a2ab0bfc07390c68543019415051238bda03048918836a1f701a487d47878f0e03028a9c59b16e94396084853501bd315e2cf8c56945343940524a2194420f3c514515186b2037a8a7c35b01bd453607e81eca2971ffc3b4486390c61fdc3fa840ca2931e74400513980c244e2899c427226543a687480c0a28f0ca48645145900220464358810a287025419a80de89cf025c2735141820a0922875c0c121d6058289fc39b080113ae04b84eaa27b0e448695137a26e13aa89dc03501491f0e3b687c2a2730d4c83b90c8a26f008c06f478b8f1603023c0c0c10f0221a43b48074a26b01840be8160a267199c2665131889218b2897c7810181430e8618352a19b4334150477d81421df43dd512b80c244aa896c76d0f9d44ae01c8072a25305f4075832321a543de03090c0a1a7018487b88390f760a7c005800521a543de03087710f3243da874d0e905490f5639783d48fd321543f450dd8022030486e875a90cb03742bb47fb90ca1fea893c25d063120263f68808a1cb439406047838f06030210fd111043d1de63b68778a24b0cdc1fe42d7811a0b5a3efc86d0fbd1f163e2877d90721df2882c09101f60c3c882475f8ebe20923aec8390eb9448e42a8786a0eb12ac2b947898f1203023dfc7bf20ea0d3a3eec4070ecf1d9c3ee512185720e8a88fc23d083944761068400a2370b1420c5119883e438e07c90e2a17342e455951178802082420f51158a6e037a3d9c0f70f6542f606380cd2179444e43487be8f6f21943db51118f561db6432876ca20f0194883510f80c603048758164a21b21c43ee510b820e17f4127510981b61002837c04b20dd441e01b80728eef21ac3bb50c5a18a0d42882c053016d43f6046806504b243f416c87b510d61f02874d0e90f6d440e11e841ea203019487e50e58f0221a43ba480781ce0bfc1a847b38122012405b47618092012c0f5475f81821d843c547598f661eec3ac875f0ed2201c87247858f0a0302872d0e500e9200e4328802a1ff1eec41c8806a1fb096415050fb897a02125e1c2d3178543e6213859f08ed43de039800302bd43d6050834f21e71ddc878c86b0f9943be04b90ed8a66037a873d0e701811e564328794a1d71e54874c8650f09439e3c3906d02bd1f4e3af87d2a1cb001c23a50e38122078c85e479190d21e42860c073018243043b4479f90aa1e7a870c1f902bd437e43487b28f3b21ac3ce47ff90d21ffa86ec86b0f05436e20783fc8f4f1e9c11050d98f6621a43d341c98126072286bc401066e107a86ac11502d51e5e3cb88550f71434e0af807321a31e4443487688f1b21ac3c650cb812a432a867c75f0f752136436884ca19b1eec060875f0f11432e19e82f0839b024c0e650c984b20a7a0e6c11d0399431e1a790c58182430e3e590c190d21e0285fc2c5083d42f602880b6a1770324200485f90e61b8c3b1c76310bd42e62f48aaca16f0a2c1c243fb812607321fcc3fb01b20fe285ac0db07f9099e226858e84cb0994133870ea16708fc858c367083d42be055851aa15b06bc0ec50ab86de0e1a3f7c71521311d9e3b387ee8ecb21043b287f3081142a609f90a6872710241c987d78fde21c43eb50a786e20e1a852c233214705040f350a186e2427e0a38386a13b1aa42389028a13705741c950998e9e1c9a84bc7110e7520be091870e8fcb20bc42187e4a12b08f4305509387820f0c1be82eea1234234387508f8dd21caa846c02b005a187a845c0ab047607a2844c33d05d9421e19d82ee8af31a6c22b85108adf15bc0658578a10b005c016846084bf097c12e83c4a1070f041e29081812a097419e82eea0ff0f741e0507d870604640a8507b822a054283cc35120ef1ecc83ac8690f951f9e43487e6a0e71d2439550718196036c124447f80de11fa837c06901fe065c0424805900a41b642a8796a0d70dc41c2506981a2035c018426184be0984387506780de14e423f506581fe081c0c882468b0b046c2c250638a3e1552830c02d085a10bc0ac83830e1d417e07f82070322092282ec0ff00d2067425a8084a0b706642e6483190d220c282cc18b20af04540a94251818a034c126424b84a2031c12550558e221c9a829c10506d9414638887170cc5413e19c86d8a09b1804395504b8eaa1caa824c09708564122258c069020612c4042504989fa14cc2715047852a0a040185045867e0bc2821c26305d919b6262866ca0831a7c395503f8e1a1c14105820d074940f626285d28abb15742b580de90df21c4437503b8e9a40e62df8726a06f04940e350358afa15fc018503386961b9a818c3cb076140be131833b056d40b62a3854b18c1) (ReplayFast.packedGroup 6 0x126478251ed85f647b2943c05702ad4a163bc80a0a507025419e80dea5031a443424e9581da01ca748c03900763a448948e94a1d7048c1fd47c380c643aa16bc7c305ad49fe12c82d6a4fb016c018527b8e8e1ce293cc0ff033a021293bc6170e361c3a93ac3630d3e02b418c47c186420d3c3e082d685b30c8412b82f905b149ce8798350a4e3082c08e8172929714e44a5526f841a0eec19e83f6a4db0eec844526b8e2a1c9a934c31124cf03ec05d526585a61a9c7db526387ae0ddc1df5261816a07b292fc6070c1216f42b9525d866e100292dc2c9034d4966121860690bf217c398525786ba107a92ac13f070d494e1418384a4a31d3c395415b822e07120aac15b002e05523d2c7a51079493e226859684cf15ec133524d867a0ffa925c57b0b1d49262d8923ea48f1a34395494b886212024a0c94b12814916083824e88d31d2c395445f88be006c234524381fa02ea4a5c65912954906385862ca47f15ec2c8523d86e20f1291dc57b0b2948e6148838aa46f0dc41c5523588ae1652919c28b071148c62288596a45f0a2c1c6522d8eaa180a915c7510e5548a604181a8a44f1d442b4860aa44b0dbc1c4522388ae18b2910c2e30789487e3078682a43b08f420d521b89b2175a90cc1bf0bb1485e3a98369083d4856227851aa4271d4c3955211843617e2907c14b0b29483630986110061482e2bd85d6a4131c142eb52078d821afc06f92030ada1822902c6c101bd480e11d822b01bd48060a6838aa3ff05042c851fd8ce21caa8fdc2e30d0947e617183bea3ef097417751f586ba10620edc21903b547ce29d86d4a23b0cf41dd911ca3e3024407c80dea297015405c4ec583fa080c1008ec490031ddc4004e6f81de038c0768e6e88eb11d48a58074a3df185434151ed81ce13cc020886ca3d7012405c51e986721bc48f3c5370da94796105811d0389478e34f8518a3c3048c1b881c4a3bf07fc1c8815ea3bb18ac2318467096616428edc117040a07740e251d981d2010427a80a4a3431a3c8d051d7838a072409285d6a3ab03742b951d38412093a8e8c53d0875473e107816ca2df18748b750238a4614b481151cd8c3e1c3a8e5c33706d9472638c8738a38f0824123517d886a10cc38747978722043c8a3879702bd43268648fe0882b105439547e9862245f20fdc7e903f5471635f8738a3870dbc1c251c180d6083c06f51bf8d221a2237fc6b50d0d1bde37f86f70e5546f6071803500e546ee06e8570a37304142b885730dee41328dbc6970e5546d61fe83ff06ee0f128d9c3db01bd46c60a9815b02320e128d7c6d90dae46b630a8688a357108c23951a98d6e037a8d3c11502e5469611080a30eee1ea28d1d12f08c946863078688a223444411047c585fa1f128cbc535232d467e27a80a2a33b119434d8516a33714d423f50cd8df203e486646f98df21bcc395519986261caa8cbc42908fd465601784628257073c09547a790761e9a8c9c3450db146460158296a31f04dc13c8030a2ff45fc1fb518d8d12183c30e8296a31710a42435189841e05c28c3c261052d46163b68074a30714f48c0c429090145fe1a28738a2fb143405d517b841e45e608a816aa2ef10a42538464a2d720842a851658d221caa8acc02b023e0e1c14b51558c56119289dc76d00e544e607e850b01751f1601f825701421f1416c5135820e0922899c7f5081144be217842d0e1d44a602983130a1e02ea87fc07321a2438282ac74320a943f603990f98ed61e3409550f5864628a6073803f05fe28a2874c1070ae1439608a816ca19b15dc8b58572875301440f1916487430e8438383a8a0c30a9487f84748f7f0c843df4a29811243d23bec0890ef921c6044915490db0224514486b80ca4332434c06521d1219e02c906090c30c8c89c475980ce1d6242bc08f2265215629490f890a707cc8ac484f80de4392425c1f3226921260f99128908b022489d4843865243f203ac06100e901ce030807280ef018403b429f80ca0a7a052c0890149029e04480a685b3023416c41b1811606c20d9c08b036511d603384748143022405044c9811e1322239c06708e511de03384768547019415142a780ca0a9a152c06505490596031816482c3018c0b0416380c6058a0afc06302bd131e04784c68997023c26540a38112028a27bc54909ed133604784cc9083219c424480b90ce202a3edc8670fb5206e436881a8f4b21b43d2483b90d244ba407c86910a51fde434880e8feb1fdc3fa47c98fee1f2241cc843108120de430884e901b2184406482b90e2212a412c87110891fb63f688568ffb1fb441d47f98fda20aa3d8c7ed10491ebe3f687fc8f5b20e43d8475b90aa20da1e9c8550f5900464358010875f21ac3fc432b90d61eba008c75b0021087e0758061043d07ee1d781fb06560f4a8a3c065228d4386089806321c1421e04a9086a1130254844507d80ae41f2271c09709c502fe04880be8177024405d44e5812e1392274c09709d10ade03682b685eb025417a42ed812a0bb2177c09505dd0bc604a82f0a087025482142f3812a0bca240c06f090105ae035816a82e701ac0b9408580d2021205cc091017102de04880b6817b024405e416d80d605b281bc093206d071e04981c6838b024c0e241cb8126072a241c06f090512160378484a0cf10c4833505d809e)) (q (ReplayFast.packedGroup 6 0x1c641f18d3491bb1ca488f48d384124a0a45ec1e903ce014405d48b989b2146245bc60f05ba1a1245ac72909a6145a459c7290a3617ec2c748b186ea04ec1c548af8d4a19a2455c69f016a0c62453c01722ad228e2d9923e9143015405f489f812e02548d6489d9fe237fc2478ff89137371c7c3848f1f11221e7c18f8b0cce3e4243fc87f010d221604880950d3a0a4418d487f812202541ae865385060c5228ac28307190b463a7809b8b721c9a043c08711f6021c04d865d115e23e447980d10186198447585770a96024404a8e7b1f5a0bec17e8fc9058a3dc204dc09b0b6223b204dc74f11de234c95d80d1019e033439387130e22223447a86db080223f447b86ab1dea0574442824324b6105a043c89b010e1d54168809b0ca61c9c44685151171194e2d888b08a2b199406880cf019a1c4c38888b70db6100445e86ab07a23f9a04dc7551eca4aec06780cd012a026c44f8515114e0b4c32987270e22100445583d11f49194e04a85bf110605747714515812e02548d088a481371d547b292bb0a2a173c0d7809b0e4e1c44446890105a624b42f4894e8137024c0488e41013e009400a80950b6216fc2dd8153258a17f404d85e3122a243c44382d302ba3b022f1c097012200a400a919d0a25026e0618015010a025c014809523424b5c6aa8465121e221c0ae809a8a2b1d5432985e305a621fc28a888d81a2033c04b80950e061c4c38892da90ff24e496389208ca74b341e48755013a3c4a2f1c0cf019a02547d284010e22145696687270b62246a168c0871eca22ec45482d10a2a4b3449d451591763d9445481af0a2a4b444a64515a59e025c048809523421a4428b86890ac2185433142d1812e025448c809f05a20b4c2f1894c85a3024404a8e5c810f025c04a808711760b44963893b0a2a246432992e11299194e0438097012a178e8d089468a2b03440618097012214544a686910a324b5428b4515a58e24ec45d809101260b4c48081af115223440a681ea85a3021c49141ad85fe3972043c0970126176c04382d1035a178c492874f0e4e025c04980951aaa174432980911c8200a400a88b3124e227c4968661013e17848d0890f126a1194348873911ba1452329c0cd0186024c2dc8927113e4b6444645e3924a22cc04a809305a6227c0d78f18835b1d3c04382d1012e024404a809303d61cac2f181ad234224a2310c5470dc1178e06780cd0dd21bd439c840108310b463888925124e178449a41ad8e9e1cac06880c3012e024439386610cb21a842bb86530b1a144a04dc09101260b3c48889030ba2364476484991d8d021e3a7889b2576025c048808725ba4b3404d88e30e221ce40ae8727035a171425c84b31aaa0b3c32982d0859f0b3c71e84ef1c710b4648985df12210b3e27884f31e0506b604b8091004a009c04985b503d61cac46e85890b1a0534374851307021c3c33786210d410276388873c810f227404387110137026c49b85e51279026e2ef85e9127d021e06880cd113a1d3c44d92bb018600a4049872711c216d42dc847f0492238c0ae8ec3010e228c2ef88a0810f07f404b8091010e02540d781ad116a21fc49b85e3042e3b2c7168ed31da20b3c168809b013a109c86e48e3911e177c44848e1913a24742ef891a91bb034406188ad8dda15da44ed2c7115a22c43a787270ca603440618097012202543308571113a24744868905013e151473282d3123d194e04b80910ca612e425985128ca703440618097012200a400a865308ca144c28c88d78de615da329c0d10186025c048869b0ca64b02456c09701261c142ee489b9136237447085df11b5226e47388dd0e9e3d9444d81af11ae22b246ec0970126176c46e48d7812202540498f191c820b4c04f88e322ca235a971c243083d21be4378730a5af025c04a91a1012200a400a869125ad1bfe34686fea5c30b4c2628faaa5bf1a54395491f9242468448f52dd8122024c11a81e8a5b71a24345868d0db1389e74f8e9903a6389a96cc249042e3c42967c697259d4b5e28c85170ac2119296ac44d0e561d4c2bb52d38b5e163a965c091012607aa7b2c09101264b2a735c2fd05f239aa72ace5505f63d92968c2d312014b3e04b80910aca145a966c0970126176a965c23d03d14b1e04b8093258d4b26048809303d14b1e2bd85dc9a6b1d2439e46378c6e1c3a480c095012634d2474c2d3076a19ac3f1c8370fc5235648088e9079a2352480c3cb07a22402789c93d07a2237237fc097012a1bfa750c2830635390e04880931c53390c7148ea103aa392a721ce431e254b1604880931e2239040eb8e98a5870b0c20f52c18aee145a95fc23508354af60488093046e07a295dc025019a05ca95cc3490dc93a6e35a87009c873a6c0eb8e429c5307440e98e2891e3178447852b79d763c940ea8e7ca56b43440af52b380aa02ea958c26904d61c3a957c70f04d60f12956c08d06421e22955c1090ae93d2e08987c29e533d2c0e98f28a553023c294883aa54f0cbc1018784a54b050c1c64e8389de13d474152a381f60c1c05d52a1841a0eec0e2529f8cca0bba94ec1052537082406f52999fde12647ff52978a7a121294ac6fd0a6a15ca949c25d05d94a461048337081e0fda947c02d24ee40d40a9528d809a0212945d28301be024c1e252898d161a442714f05893a) (q (ReplayFast.packedGroup 6 0x34c00f81c70342345c03780090252031400980b9110244141c69309259e230c28285870bad22067e78ec9018a004c05c80b70d3e07cc24c818301d601bc2828fd30e5621242fb8523227a0e3c6da900525de22027e7cec901a6007c0f981c5030603ac0378fcf0a4636d27e7c08d011e3eec1dd913d20193b26037801f06460cbc1948fcf25423e826dac1f3030603ac01b805f218136ce0e8806f1e4136c60f98ec89ac307cc0758ec8834307dc24480d7018a3c6468b8009030603ac01b81a10f5744ec3d541a18be2345c004818301d6088403780091a2e06840eb8e768343073c0c181a09113166c44541a1818a004c05c850b025212240358069260e06842cb88889257075c495492f811a0964008492b81ca028a3fec69724551bce0eb91a48bdf1c242ca400981ae17bc06284891e321bcc004806f00d237dc6fa848b1bf51e2e6d88db5091636ca2f7c5ef0de60024495806f00d237dc6fa8dad091617f46fd45ef925e17c4379800912561224037806903ee37dc6fa852d0916108c6fd85ef0f164c1c6b8478b8efe035c062806900be007c04480e500821e2c472832f065215cc6f98dd709da028c0e781d32542369a2f7c06900de37dc0358d990b3e14b406b80d510121ff423b85ef0c5e18c43968d611bfd4c1e2fd872b0e52035c062850d260e15ca980c32326014c0e2458da0a6030ca46ea4d618dda1b62497c6f300da01a46e346f380de01b49818f8912561bcc6b0919d125e35866b08499260644460378ff49d9305f488880728de7358401d849926060024495848901ae0354062806f00d6017c01092ed1dda1bcc98088d7040215cc7f98ec91e821a7c348808f0a5203ac1778fa90652430298bc76900e54c5617f80a491af17f446b4d6180124c0c0378d60a607123c0048d52a5fb167c4454f8b8bfa3cfa3afc75f0aa9253e12a829e8013002424480230026253c232930b12563e2c8cec5fb0e553e2e06b80c525f9253e0048489125601bc035858d1d6a3a4c2cf894f1d3e344e2fe8f8a929f01ac74980691b0a084c0be819f11150026495806f00d200242c682759b0a3ad42498eb8801301a4495848900da01ac02f82750a5a344c75c8dfb1de23e34100859f22aa4c0c7b8894f1e8a00e407580730ed21ffc3c8816310960024006919d08ed344e13a80690926344a13ac92b091201bc75a8ff504ea4c0e0cc93030bfe1c942e6427580d201bc6fb8ec904ea3d02989d3131bee126c7f45313892a12346fa52f7891e3fba495c92b26114bbe06a80d30eaa1d1c1ff492f89123e2a495d2f70912035c062806f00d64bbc2bb893f12561254776859b125d24ae037806d00d63fdc7798f8f2006167c318864b12554bbe97b806f26264bbc7fb531380de12240358069093612547f48eed261606042cd930f11154bde244806f00d601a46fb8d991bfa16642468df526164bdc497c48901ae03142bb86dd125e24c297bd04d25ed4c3e82681a6a5df4c24244806b00d2123c24a8ef31fde167c985904d034e4bbc445530980de4c2498784952623124c7ff530f9fee4c3624e8ff490d70964435530b81ae031428492e10ae54c2603780691bee37f42488dfaa5ef36b40d392f686570cac3e653078026490c982c6990e554c0e395858d24b535ee70e84f31af54c0606b80c50de64bfe27f857284eb1224075806f00da124c7c491551ede00e412a82749ea73d142498f409ea33d442498f52a5fb19542bb52fb8df215ca97cc5090e554bde0bf859d111509d6039876b065609d297ac32f22794bce909824ea5e33bac0be8f3ea5df3bcc0be8f46a5db3fd4975c48f1fd94556011801322a943f60e790fc9c8b391478a81d51c9939160eb81d11c894ba626c86829a2f01a40378d16a5cf1a7c05a851aa5cb109c2634f4b83f23d2a970c02300261a5c3138462a5bb034c0628175049e44fa96cc6970d1a139243dc0690112023c43d8d710a0a37e243ec87d0f85239619883231bfe1bbc6f248dfa59e37da23ac8e511bd003e007800508e94b5688d838ca5a301a46fa513f80d601a489f492f8cba24ba472c54b11c94b3e24984991fd14b163b487ff08e5496e01180130c4e11928e2c69d20e546b634e872aa33b44ac3b4829d107546166fe817f1b3144fe86e913f1b0a01ac034915782ee366289fc06b21ba01a46d650dda1ba05f40c18e92a1bb3a7c0bc8ecc9f4b05e477848d781ae031446b4f8b818a035c78cc6f90aed3c4e3fa88749da706fc0f34ecb87ba1072764c06f00d601a47768df71d8f05f47a04e398d3a0a44716d2410709253e03580691de237ec0be8f44927f035c06288ac8eb31d64150493d8e121c3413649398b1e055a49bc551104746144114935809203dc04248138036008c014802f206a164a3fdc51f09de131c21f87fb102524b68348480924f14f424049258c2a1a2a490c7452389247e1a0913e923b141448dc42b09c5044608881d50361245638c873a92230c9c0738784836717440d9490f88721c3a486c0c5018610ac02c80308317062c0b642a786520a9a3f6c12102e51ef6318808f0cce096443582a110861ef41a687ed0d5d241622e80570c59240612285670c1123e60f481ed022e0fea47ac53b0cf610e427248efa4061822416c837105923b60d788e88d771aec475c7170e71238e2be846291c3) (ReplayFast.packedGroup 6 0x17e02784b70109008e3a6872a803f077c05c4013807a1bca004c40d0bf220e43f94001801201a40008013003e05e40bd8dfc803f004c00f806b00d2366424a8ef2802700240948001227e05d4034801f091201ac0098d990926008c7d240138012000400f817900be167c009405f80d200240948001227e007c24492d10916344c6fd401380d200040048179091205d4094913f004637ec0098129071a231a011c0d701a6031446b85fd25e615da009c001001204a4244915500264b742d889308027004c2448023000200240bc862b08c613b403480a51ae203a400f8521025601b46e3810f01aa0084201805f0d3e1a4428182ef1bf20b146eb9301084e1abc6f282fb0f9a0d3a02fd04b242601b40348001001205e46e38129227e01ac395841300bd02960368069000200240bc8dc7025244fc0ba848901a6031403580a4825701b40348001001205e46e38129227e05d424480d3018a01ac01e8045008635c46fa8dbd014b0a6c894872b1bf617fc12784130ea6017e1d08df3072211d2000c01f001201ac034812f1b32043c2958dfb0a4208042cf884b1bca1bec09584ed000201a40978489001201ac6cc810f0a564c246fd801f0a42122c6fa82010b3e212c6f2878f0f261e343bb830900da371c06a80c500be04b492d91551b7a095400884271bf2141420a8d7101d202943e182f711ca0db2096c06900d63664087806d1b8e034c062812d039e0944126840f074237cc1c888d884a316cc445412b80d204bc244800900d63664087852b261237ec00f8521091637d4100859f109637943c787930f1a0c2406980c50046004c23084630c4e18ac20a8dbd008604b40e782510b66091a000c78f0f261e340978069003e14ac6fd848b1bea00240358d99021e0224000887b1ae213b4095484b80d201ac6cc806d1b8e0c8c07a887c8f1f04bc034801f001201ac4258d988df7010c1628dbc8a57122406b80c50a563c62357c08900da01a46e380d500be00844088777002224bc26482551bae19946de82ef05ee0c1405280e71bc914ae184812f003e0024094806b00d217f46fe81a50b32222a184c06900d604bc6cc801f001204a40cf92fc85374c2c06b80c50a1615c49158572825f04bc07580ed01c6007c249848905363f247348d3f1e6d0a6e09780eb01c6007c24784950912035c062829b0dfa15cc2bb83090a163e2c7f743099c9217f473e429b85361bd437d872a85374c24037801f09264bb409780e31cf600240358ef1021e03ac7a9806d1f1a00dc06a80c5058a3dc412a829b0a1e10541b680b522c2094214dc0c5002602ec09582f70f1e1eb4139412f801200dc039829b0012007c249806b1de2043c3b5878d006e04ba14dc30905361dac3bb8769101e002401b801f092a122406b80d5018a01b403580211a7e14ac76f8ef31c6a17f42b88577127e13b427e86dd0dfa3bd40528eef1dce14bc31883270d5e199c17b866505de3b8a295c48901ae03142958069003e0024094806b034a4bf214dc7690f221dac0048037003e1254094848900da01ac034805f033e21dc44088791e8e3bcc7c78db110a607cc0878ffd0a4e109c14d488180d20024094806b033e21dc3b487910ed6007c249803700da017c7a28ef11f1a214c0f9810f02c211ac237829b8536004243cc00900d612243b58777006e035c062930b233a15c4276850b10f23b344958e3490f300243b48791003e212e08783518402167c0b0429b853620ea184c7690f22007c249848f092a00240358fef1fda3bac08783090bfa3cfc2cf884a8613007c247806d1f0e124c7f687710fa61da440790df0912035c06a80c500de01a40108577127e1b7437e889d1f8614bc318832706a2440435782f7253e3e9a00fc48901ae03140378d17003e222418492cf1fea14ae2fe8f1886132224004806b00de3bb468b8179003e00dc244852b1fea03bc98b8d17001201ac0378eed02f2043c2448037003e22242958ff501de36cc100852310f217fc1848fc5081e2204395430980de01b47c4806900be00841a48323061136ce68b806f0912002401b801f00d63bb40bc88890a563fd4077810f00da3e24034805f0042080429188791b663f1419191070ed20c2641d808d0112022c7d48e771e420b2c184926c9b67345c004806b00de3bb40bc810f091200dc00f88890a563fd407782010a4621e406980c5081e43f4126487980d601bc776806d1f12017c1d08fdf065e0e4443c90e68a5701ac0378eed01ae031402f85fd1a7e15c42bb893f1cee13f437e8ff90112038c7f980731f8a0c9c2958769040220ea444cd17001201ac0378eed02f201a40948ff7034a2222095c0c5002604ac05c4db18046004c27e9049247e118269fc0d721993496100815e91870d2c206488181aa0314011801325c20db434f869d08c50b5e0ff92f4803f007c0378d3e83431d0c395401f803e345c0758009006e01bc03581a10bee36c4776421f83e6087a0d0c1a12221007e0d08d170012060c07580d3018a01bc036806b003e004c0e781d703a222047cb8f091d123cac0f980b7038a0bdc1d688c3220a0c1c7be8fbd2256095419482d69187007c06981c5075a01ac0378f0900da3e5c7eb8ec9220e44f43b4900f22264a8493f8fbc910301bc0358eed00de01b47c48009039e36cc0eb806f1a4a)))) (q (q (ReplayFast.packedGroup 6 0x2c02588cb11160617a458e53b3a7420f049d8c20903cd4ebe1e083c3012a4e9a9d6c093012a0f0a9d5c0c3019a093c9644f4d8bea17cc7a653a99e9e17dc80b53a786fa0dfc01853a5849e07a2849c3c3078202543839092a66b4cd49cc53a387ba106a9d0c1e703d603e41275319a63214629cfc0fd0aed4e761a58406a1271d241ee909307860cfc39d539b887600c29ccc74907ba1cf29cbc457272b10ac2725393858a18b29c8c14126b942762a3909ca71f0ddc1df86af115d4e0e2dc9382a71b07ac0f38db309a247c29c5c37707da0f029c4c37707da0efa326c713037e24bc26a84d10bb21abc84387090c994e1e1a586e2a6ab10ac27453498e864d22584cb090e924d521e3c39b078d4e160ee81c6a70705042cb538186b60b2a653c5e1194d4dfe32e9366a6fb16540a085ca96ef2ddc5f283cf19bd4dee38d93798c321c3a9bbc5e90bc232d29bacb27106e2c7a9b8c7090e0a4dc2996c377265a045c1e25373878a0f0419e82eea6e30ad4322536f8e160efa9b6c43d0b294dae2bd858f247e10ac9b4c05908c54d9e32a8b24a6cb15ec9b1c05b127f015c2ca48378d5620dc49f536186ee1c54387535f87fe0efa9aec23503d94d6e02d8464a6870acc9a1535980560bba9abc0f9016d4cb61bb83c5265a071a9aac3dd11994d4e38a83a2a6a307041f885d90e0a1cf29a7c36908314d3638d83a6a697036412352d1815607a496881eaa29f1594304436b86d6453a9a4c7110e71250602980be921f10dc487493f8d5619a2134c93f128236cc3578097187e06fc0f480dd01b6136c83485d903d6424c134870502ae062c11a83a707fd4d1e29d80dea68b0ddc1eb83c0a6871c6c45753418e0a176249fc02b005a24fa99fc05301714cf62998602a67710e430f53398a6614ec38053378b06070c2ec53358e0e41fa999c53309c94cc61f687190e7944ce38683c090eb44cc43a532f850e0c5a87dc42b21f52336466873ca65b0ddc1f583bea6570efc10681c6a6531bb439c5327942216a4624532589724b9a991c6450cc54c862998576a63f1c4c322531d819613aa4fbc219042a27da98dc7250e554c6627585330a35344e04b803102a2344a98bc65f0b952cc65988a30a62b036c1ff495f8432257a653c5e5194d483e22c920ea617476c30349098e8602723f2c00112110ed63f283b4a61300ac01682f501ba13aa94ac0d901b64a52983c33d25fb08341fe52f5805a006c0ab52f380560fea977c44f25cd158e2b180dea5db15943a88602a5c30d8418e482b9056216296ec22701bd4b461198156a53b0fb494e52b98aee041c0f452a78e8e23aa94fc7490e714a7638c8740a5331c5c322529585ea00bc2755289874a49fe105811d038d496e083857696130f74584521f8a761b5a64dc84d10b61b8259ac35d1669324e6498c9aa3d70fac1d24c938d52324a8eecfc90bee3cda620c6a70d563102672c6a70d56339264ac6a70d5632528e4c5e10bca31b28d2c5850e1d32c62f48cb0a33f4a646fe518f8ea218228b0c879034d035601080d505e92c263a48b08a2b303641274c998d4a32628aac4710c65311e1e68bbe8c9b1914326847e90e70d7418e48399072311a41bc83710e61cc289fc45b227b0a4c316513b95fe444632c8afca20f1aa43985101840a037a87ec45b0a3543ee143862ca19b0b2418e4b35850e0c72598c21713512ca663885a518211e9632a8afc83b308642fc87a503b10cee131833b05e92c2639f873d0e2e0a9a575cb3516622bac5948b090a96427284bc35f0639421e19f86d6926f03bc49b47bd86421ef2748c0371d21410e02d91dca01b0a248c74e6b822a45623bec0650ef91efe04687be8027039400947fb884a1fea72ace6b1ca9244604489109f9f0194953479783fe1e5a430c0ed10c104ae349812a9f7b00fc98a41b383fa06ca7dcc0e9233d3e9608492949f170cdc94e48578a4e215a42ac06710a924ae01e892a916f1a4c45b418b840e062a48fc20f123d1fa607e87e8908b038c4224f7d86e20efa795c68f243d3c6609f90aa8d771d1435d4ec98e86425a74ac33b208536d67de8fb9091e377a6d9c8e5128202ea6d8c053052d34fe325865f0901345e27384e50af6344e2158594987f139c272802f086e486417949418032006c49fc2ef01ba1392007c631001d24c60df85da925f06fc2ec870d0789239606480cb05de00bc27248d9867e037a466c707077d232e39f841d0d464ae2463c5af0c05230611e8608917f06fc3c648af86ee0e8a445c72911b113e627c88c10d36232240cc5b10e4d13e6464808f0112231c45f888b119a151c27c881910561a3c46588af0c8e250246cc58f11af1c1439348c78cb62322445c695119122269448684910303b4007487d8e1a0e9a43dc371078121e60b891a703511d6607e80bc854f14ec19f867f0da9003e007875884b3096415348778e8e1cf2429c05702b1212e41c8c450d4a312a41cc6a90d4e30fa295c0350a551fce12a832f053d1e3e07b91ea8f1b15ec2ec46fb8c3200c2379cfc5232e3f22369c63b124d1b4608190fa8d5f098c843452b81c64a14039447587fa47241fb440d8d22186c26b868286131d44982429b806e3a52128c20f07fd04be12d82b6825b1b4406e86d282570b8c18b40d7846a1d2420d40c580aa02da052c5a7190d) (q (ReplayFast.packedGroup 6 0x6f487d5457866a0ce43425455866a0bb2a29c2d3076123a635588e8a7db031c9f65451841605b27b5cfc11ce60bfc7b54fb980823ee2a27c25d05e54fee105811d02d53b5e10683fa995b32b49fd8cc29d4f10ac0184e9781ba0bb26c7ced71d4e363c0be8e9682c3043c0b0436586ca0c7276bcdb71b46060c76b4db782ee05e46db50238a52408aa26c33d05e950e6a1c8a70a89716542cb87050e1a15fc81a85b304b6473e1d391cf07451bbe30786eea6ef4ddc65685e519a151267d38dd7091e3ea27ebc3450db506d60da81e7040e049a7eac59f1e952f265e483cb172510261e684089bdb37b47ea848f1fad3d4e7a98daca88f06e42ec5445a85e04e40dd812703ce064c9d948499de637f47e58f8f10923d1aa21d0472866510a5abc71b22721c3a5a4cb4916ad510e09b838696770f3459d5441885250caa1fc3a7287b0484387543b8192031c1fe543995a60b4c59954378d121ae41765435826e00c2a19c37306ea00c28e4c44b239144e61bc9432957b015489c4ab58192032c36d4aaf957a2ad42ef8aae8ddf1bbc342543386f600c28e4c14d28652d5e5d083d116ad27ae8e489ea97cf2f842ef8be6a86722c41c58373006150c60a6838ca85f40d401881390b2150b605a8516a85737f42958e7ca85304fc1c654278e1a0e8a59fc3cd079e2cfaa12d031176125fe4bf85e912f931f67f28fcb080a3d1a4d2c3cb134927ae63785e918f9158e2b189eb0bd2277a4fac9f513d3177c4f44b978e3a1c3a5a6cb9707a22d325a4c3cf079a2d22a11c7152839508608c811b0e1d507e06580db049d50761bd83a2a5bb08cc96e4fc79f8e13c47344af5822e07a2377c60f0d261a2429d8287062e1bbc57a541b815207a287dc5830bb12bd618b8647209d24be171892f283643ea576caf50a8a2bb2a0dc69305c602d4143831aa3671cdc38750fb85c6183c34986890d0a14ec87d84e287b30f648d94ce599ca0e12a0ccc7b13b616a460c54178b021392a0ac23d27454c9e9938cc2a82716a4508541189fe1caa63ac70d0b1d304e63a89d50b52304aa07cc7913b216a460b4f03a3ee3df277fcf031b36124c77f540da4e2079aa05c2ff0a555026382858e845708ac0ee924ca80f17a462d54058192031c1ff540385560e9aa00c42909054ffe2af856d251529ae29d8a6aa7f7131462d53f987ae106a9efc15d1de54f5e89b8384a76f1be430551558d4a45529c6d3fb00453c4e2b085c88e633c4c398503d87e206dc1e04cab8ace156c06f482d905a40f2004d3b700122c941b88b1119554dd61a58ee68df7185c37d534fa6f600c2968c4470b294abe3a9934ea5470574766513784f20a240184ce5a10607741c34cd78d2e146a655c009276e323a653c289071521be3a291b690b321bc42c400980124edc64293c1163117ae3c3875b0bd529ae04b913684d333949eb8cec801300249db8a6b04d2329c593426984d229ac3a781bf24321cac386857b0b060f149b98019195608d420f81e92546141c4984cab837e4dcc010801907820f641ed83c502ae4e344984a6b80124edc9ef81bf14d530fe1bf937295d705b456bc2bd074d09a60048269276e29ae6538cbd0bbe335a4eec5e10bca32aa431c1410f4b16e42c845638bc217944ee44698d2e11a2134c0090ac606fc90c870d0af60f1443190a904d1193695793728ac706fc00492190e1a4dcc00c857b0b06158c85492d107820f241e28661276e176c26187a50c9a1344153857726ea419c5754269837e09a42ed4863837e30fa004d3bd27f21d0c39593b70cc20024854869716462b9c2a58afd270616e458285090b4a359a004c66127f21d0c3958697276e158c9ff8b2315ae2b9c53589830a960d2c2d5821b00111b9e43186e695af2b5c2ef8ad4a7ff4f049e64407869640cc9f78406a79b19849d2c7430e2217143934563917e06fc2b183712749158e2b1870d24310e4e0ae83928ac74f349b945598ab2158a9fec3ef1d920cfc7be53fb8cba1a829fcd3b727eb1d0c9fa53f7a25e118a9fac65d16cf1a8439549d196ce27440ae8c70a7e745f424353f1867e0bba9efc37127bd30360288156939b273460685a713694e960df93de987f0f142ed8c3f1b66239406d93a4a7df1d8c3f853ed81b615c29dbd3e5276d4aae955810901ba0db29f5c33f0e921cfa9f4c12102dd4f9e06d8574a7cb0dc485b53e38a66139a9f0cca50bc2320a9efd083070927362d285ab13994f769e993db80aa07aa926c3c5249a0f029ecc6a5270d4f3600c802b279920964128858a7af1a946734c598bd231629dbc659276d4f56394841ea1270f7484953d383ce07ac07c80baa7a300640178460a1fb1a6c05890fca79f1a6c00d80b108b64c629e6c15727654b0604880970186034496053b7a76e2bfa9e5c093003a4eba9e3d3c7190d4f269d383be814b27640528c78a15f041c85748179de63e3c6fe8fcb1d763f94197839102f203b440b53c798f2169460b53c582da0e829e1c61304f618b29e0c371162305341c34b0196022c429dfc5490a962b8a852c141214a4acc0f553bd8e224e629dbc659276d4eee27393b98a764d229dbd3b506e2053491953b5917e2c6c58a937d8bbe2c3258ec6a50cd52c5e9be858e92f32c5c4bc85a715c92c5e2d585a512f92c065808b170bbe2c3a580c5e50bc2) (ReplayFast.packedGroup 6 0x11928a4c091012a4eb4043835d23ea1ca418c4855812a024c91e41b390aa45240d94db99ada36e417f8dd4aae300bc0168380aadf0a0ca1445ef88ae17bc91153798e2e4de206ac31b063a03548a1556d8b02175aab5c4d10bad55a604a8097234144f634e845d2279559e171812b2acb0c6cab1c0fb01715586309827f2445557e14183168e630f343988408aabb1944833555b868a1a12422c53b23251de63bc8844aab303fc9464ae59616152c572512da25a0d4a151c2550545555e0df9344aaab140407e85330ae5554e11e8606aaa30afc20c554f8592107a009c1f700255536285914aaa971ddc0515549856e0b2a4fac2350351158e2b189f51401030607a80c0aa8f081499a43ab87da0ddc9c5811d075555161ca870eaa870fd40b65541a84200c2a9fc3a3074e083ca1f816caa7b1d241f191f4aa770f7420c519580324652a9cc051017d54de2e5858eaa6b03fc124553388ae163aa98c4d9126154be395850f0d3a4aca195c4670b5e118a138c06100c6019c6ce425781da0c8412b803905f20d3c1958270804300bc013802100324f22a3cc5b30b2d01260249478aa57014c9214e4180b2163a3e8d52b0fa23902a96c11702361762a48c095067e5242a95c1d71c8154a619782a4a84f135421d4b9f8e0a509a5aacbfb173e0f445aa5527a1120bbc8538f2b052d003e297800eaa4b038c03a55238e7a04b2a90c33f05e9547e29a84848fbb40c41e587dc9d471d24a44873c9d3b180c08386069c5738ac75181d31d39390672481d11c811f460ea8f1087a70d1436b422384460f4c3e85185a30a06240be8ef2aa3b00ac0a8551b8052118aa8cc03501411eae01a87aaaa2f12bc3055515a5620bb2a89c20d0776475aa88c0351ac1543e2e781c6a18f0c84863550d85f60c841a7550b8c56536aa84d2b12111541e3d582248def1cac28486f7021215caa82c32f107512962529196aa07031c06d8572aa0314cc9ca54ff952a027c60454fd8eaa1822a7dc1c529e7005ca7954f9805a005c348868f08c553de1cd8416a9eb02340458e3e81830c9c06047c184ae0be43e054f3805a118aa78c02f005a0e0489754ef811a0c8417c90c6a9db0c841a954eb9f120e447ef4a538d26008a519c66112692576529895d043628ca521c0ff040e093a51dca43147a178451d53a98e9a182a7a6cf4d275151469d0820703cd047608e9450a0f7012c83d54e98096055aa73c0ff049d53960b8816f018e005c0424a598a7210c4243496592ca2fc44d88217147125964b28a59042a28024b2c21b04322592a5fc68f297d538e49a82caa9c313642ee533da67a175aa6fc3d91efa450c20c54dd828e0e32097c343025d154e28f8552a9b7016c14b54d9a86600c40998386a0b31c641b79255238642ac3a483e3213e015c1d290590835535e0a6923ea9ab1a449284b1186de2c42a69c6590d41534681a858ea99f08b4a66c3e1082d532e27085d6a99308d420b510d81ea148c86341db83b60f2c3d1c7a3221a0eca64dcc9b0cd14ebe02d8e6680d701ac9d7811d00612206191888085b70ba416d8008a1db0814049810721d9531e10281c4a1b7082486d54c583c2071a3c0c0610f011f563d887d4a98708042cd816088e7149c213847284d70bc4176826b0d055306209872aa10f19fc84354bf8c1e1a12a5ec6b50d0952ee2dc9054a9733e3c1c88fe4a96f18543f954b586ee0e9aa59c705243152c625985caa95f19fc27254ad8b6e48fa319c6a30c6552ae3858703074d52a66e386311bed529e3a28914a3f71a742f7862c8fe71a4c8fd475d84aa1d743f953a38e924e8a8f1c0b523c523063aa88c0a27f1a7c89f52238d36488a7dec0e71f7922e634888b89f4b12ac7d2409d8e8602720c5c11503154a3e38a903aa4b300bc94752078e8a481a873c06321cd0a863aa9258800b01cc00282a09e97022c7a554a5a86649521abc36306ae037aa51c7470c11528602c908502a502763888739068a0272a4fc04b010952762d78606a9371c5c367873aa93347a439f50398e8e1c4481c549780b21182a4ac17329270dd41c35491820e4452a47c245291152362d98590a9170d2c20552058d7e4812a44c3e707ca037a46ec74707ca1cec19c88dca90f3aec6fe81791de5521606480cb0dad520e06c80db0dad52063428e950c8943d67e58f731cfa43d47c7547f8122025c28c547d8126025c2ee547b8b3e3fda9e5c167074d46d60498095019a033c8da93caa8f303dc05d5477847a485aa3ace670bb951ce3858703074951c6309827b28df0aac136546d807a1df2a35c23d03d9262e1e6898aa88b4e9ca2251c988ba4722a34c57b0afe0feaa33c20d03d1519696581412755511681a944500611af635986bd05e9518e0649158a8c308141fd545f80b2055aa2ec1bd026207aaa2dc37b07f52f265e48c00a88708240f252f3806206ec9d75277852a510a7b4c1ed03d204dc7b4515786de49da86ed0dd1b5a455c6c24fa3898a20da7cfc4570a353e76225857d0b293da604980309ec308247aed43b049d3d6e0498095078906b67ce81ad1eb53a9e97982ec9ce33ebc7e582fb1cf9397e7ee872f1fe1395672a8f9f1cbe0bfc7ae4e67812e3a9a72cce591f4639c417e8f689cb3396417c82ff1ccd396672c82fb1ec129d61e783cd14e9516609f824ea1f7))) (q (ReplayFast.packedGroup 6 0x19a2416ca93152919a641686689527196454942d18e220b42b0ec049033d586e1f19120ab5b1a3cad6553b8e9254ea548d61b15221984553561b8b4a2a8246bc8630b72235a265c51f09e2132ab0cc4b90add4e6e0a5858d2735087e0be821eac2f4d1c30f908d00320542b0ac57b2435584e3a7841aa8831c5c366873880df01bca2056118bae072a707ce1109e2383a780c2cf1e013b8602c92f508c93b6604c8e2f1db20bfc7704dc181320bec0d6403f806a00fc0208dc0ac1f45f423f560d803200ac0a9534b81924d2ab05c0592345582607c80bcac0f1c5c39e517fa2fe1cf25e9cb3f17a52f3e1e583d1179d581629984e2a58b1dc429092c4ac0707a402881e6ac03015c02981eaab0f030c066824ca1870b4c58e47e3828e1644386857d0afe561a1d8c66b0fc60ec27ebd0c31fae0efaaffc69324a14d3e1b79157269d57f690682912b8557ee08b81c6abf3045c10281c6abef03e4afac051017157ce1ba816eabe345f424155ef8c9e172a818c751248d2d3e4b2824b1e8d2c0e59f8b4e95cb2b94581491d8d120c6c29d891c8ecf1a34349836c88170f2c8188767081557b69bb8ceeabd7151c37352e98d224ba2af4c02f05da0bcc19f840cabcf37947e484991f8557960cd8bb6abc71a4c171831aa5c31a6414292e0abc31ad439d51eb82d20ddc8f551a98d7246a2aefd4330715577622c8594abb7470c02b90aa809b015c02681a4abb30a0c8e1548b8d3e0c72890c36f2386448420c53ef8696522c9f786e2a68f00b400d815080db025c0368343268d575e3948418abab0ccc3e255d39de23ae40bc8dfa99bb177c6644ca9995217946664ccf999e277466e54878bc232caa2dc37728b5061ea4395d31d26061c6cc55d3830205ec6c255d18e0a1c341d255cf857e105aae6c2d308e23ea290ec7552439572e5a984991c3157269578662ab8f18543078662a6a71d3caa89352a18b022419082fb2189461634c869f0ae521ae194886a979346145e455c58d4a1b82ae1c69d0c5957063498682ab7f172c2c8540da81a067aad8c69305c61a22a62c14f26ca48da79dc4d9237d3ce6147814f07153cce10a834b1e723cec3338f32a85b00c481a92d0a70b1ca494dc5110a323a9e07e80b69333081475390a7022e4e124cbc0b108b214624c5c69f28591eee385870307451e861a2929a8f3f045ca62477b81e256c23aec98b132e0f3c1e889988363043c1c8875c800f148c07484f10ba206c43d0879f0f761dec26380070145315e2e88c56a8870834a2155bd8d3e146aaddc0551ccd56e609686d90a761a22adbc69123dd44ae28292b2a1a3057c868912a9c2700ec24c8e12ab6b18ec94b508f832605b2404c6eb211d000e2cf816508e6000c40487730ee1154e01d84990aa556ce25787ad89fa15ca3b8c4931c2509ce12a80391c2609cc3d68770ab630c9c3c255afa23a105aad6c60f0c5956ae31d918b0da61b5433184350d1e18b28b1c1070dda14dc8b155a98c560b2aad3c693063956960fb92a8a22b042488a537b8cfe5482402c5d909d505960b2880508e54dc61bc937126f5445619c9114ab47006c04251ab891646aaad0c6f10aed567e95882f4895312a4a8f5501886616528b1c4b922c550f629e8486a4fb083c0b950f1884a132283bc3450da614f401480dea043047ca1e4edb80d2040406f4e8f8956466a713d12f24f9002e005829e9c2703bc03a42a7867e14ec33f86db054e13943a2802f260a0bba435c08d10d5311e83b82a4978b03d41988493001d088e27e950083eb43c420281f5044518de31c8636978302a40f64b858b2247fc0ad4b559242037a5a9cb531c26124c8104b538916123c7104b43870a42ac02b8152951f1a641b0955e8fa31f447134a89988e2fda541cb55178a0f2c5c44a81970a2fe41e58bc094eb29d45a983d1173929d61e783cd168526c65aa83cf079a2d124d2c9a514ee2a0c1e88a8e934b29d454083cb1511265e4c589a51361262e4c5899697933d1c6d681811d992e6e5a48bc896a32d441e88b9a9c6706040c381891d1d38be71782fd05f238ca717ce2f05f63b6aacece292b3a1f4474f559d880a1f447574823a5e237d22a9c0ef1046154aacdc17d02c55666103816cab2f043c873559580b6119aac9c05902b1154e2778552ab2310ac232558f838221eaac6c3c5041a0efaac5c22f0c095626ab8870e97c308bc303498b931626325a0c3cd079e2d025ecc12303892ede081949e96770f3c59d4bb396de2ecc1e58bd896eb2edc5ba83cb17c1561e89b8388ab0b0064ac1c02f08c956060a692caaaff04fc965557d8a9217e23eec34b0fb93a8634d957c91ef0b4c47b4e3f8122025475048f7812e024404a8093013e398c71f84c5035e23da913c5af244d55f622b947ea46316bc9184b358d3a2cd2abdc5af0b211f0675c8ea91d5e3aac07a87c0a293033c066840122910076963801d012200a40128015004e054c7b48156aaf3024404a915eaaef024404a87290635227e349889e90ff215443f4925812e02544925575813e13eaab9d1af0d0d391679e817d1dd138ae0bc8eb09b77033c06687431eb60ff26dcc69b2582113ca3f4d6f9c8a38aa6b5cdb91b7635ac17c8d6e9b770bec17e8dbaa5b7033c066808707ed374e06880cf012e025496d4dc59b8a199c6e9523d8b1a) (q (ReplayFast.packedGroup 6 0x744727510181264402060c52501815aceb598e7b01ea39a2b59c0e701d23f22b58c2f91ca55abe1fb929f0801391e044808f1c8d29b62fb8a6cad5b033442a83fc82cb167c0b24e63811a02240478e62ad5716bc2cb56a9a06a16527eac08b1fa95a9e2cf859b20215a9677484051dcd40963a3949a9e1b1c3c780c5830b0200c277cd0030dbe3f2a71dc3cb14550b3e1678f011c7613d47864ee58412093242bcefd1dee3b9442b8ef88a3f1484292851f20495a8e353901a8aaf149436f8556ad430414207836cad3f046c429569d8c1e5a6eb348c0ead331d1c43b86072c6e180ab4bd5b10a761fcaad2c60f2ce955062b68700aa4b031c06484750e7d35be2388d6ea95f172c9b5525f8d2618741708684a3b308048864e2b9c5637ca8b5c0752a4a00dc68e509d85c6457a614ce9521960e8a539c53b295d29be2c18126900346ac40091d894db147c07995a522d529a610683b917b128b606480dd24bd22062498880801f038c0074a23818e036c2bb4a219442288c51649778bc2177c614497187ba0efa034c069009655024b4c97312ee25c44b6909d12d129965398a6d14de299484e8a68ad2b12fc2e45693a14e42ac1fc56918c361384345568f8e1219d42ee568d80960b1c8d8568b8af6160c0a956898eaa1062b43c6610b8d034e5ec965b01a657dca195685806e03ac0c18072ad070b1c1c65681811a0c843c25145821215da685cc370b4e2702682cd051a1511ce972914508e53b2e3a48ecaacff1d54aeb948f083d1cc610a8730acfb0b8ca5f51078e1a15f42bf9137240121d643a9106acf7279c61385ab196959e62cc859b1ded031628b80c50a2159de05a869f263159d614395c2a8df0b8430e946eace71c6443b567180fe0b2aae2d60f0c89493ea998709244543ce2db924e9f7b152cae248079f7a43cc4034ba796762e9ab37c5370aed546e00a951aacdb08248bf417f82fe35fa721ce43115159ae012815082b300b400d8158acd31b1c8f75667aba20d0443e4a219446288251cc08b0ba214a42f54a2784ee0a140184a23944e288c51c52c5a10a564a511c3d114453f0674e82470c0d289e1e683cb144d2fb67f18fc10dbe3f9a52acbd92122071251eceb11e7a05dc7744a2f857e0cec18a49fba9e61652023cf3f1e8236b47988f451ea6108c02392c492bf257c5f68a55042a27ea4d6c9fd135a08644b0495592aa28bc10d8a3caccb1e3c1655663a05e0adc1a194beacc323d42eb4a81a876093253aca751501597e383870d2b3d597608f927cacb7048c0e556598c8e2c9262ec54b0a8e3172b28c0db01ba03449d3913907ed58e609a8145006158be30a962eac6f041cb1b43d584060f52afcd1652ca1566e0f9959aab6714ccad955f789aa55b2a86c0e72a19485634d9214a5cb149c972435182120d42af0c74f2c71554e3aa9552a35714848d5508f8e8a578283dc207211d36ee3a78dba831b063483d5525806a5492521c1911485436e19b90daa10f14ec84354c382f6530aa5ec68d297946d601491b486cb1a641b255e58e8e5102aa6c1e32bed12ee25d95e4a9eb0774afc420b811253d20e6c20b039950fe07e954ca4b300a492c4fd58a5a3f52a1bc37b287d4fae3469436854316cc1504ce586e233923dec3e527d514be29787bc9cd7005c7354db782f636da8dac015236924063aa8900aa0310a4a804c31983630c42f28c2aa32f419c8cb851691b31a0c344853d11b1452e07c914a803f03e400f55a182a2055402c924aaa3300b40b751df805a05bc1cc839f22f9002e3ca87b70016477a939c2fb2a3141861648fcaa03f0154215850508c51eb629987ac87ab0ccc1ea501d88221caa708c0e724e60282706c33120c121f6382887c96a738345a98495092212347084e0da03e383424d84971c2d383680e849d1c19407ead0901e91bf237c7fa56578b6259563a68602946b1c0c38595f093571d3c549495f92be085c10d8a3492bf257c4d556538796426ab28d0410011593e9dc86d4ac9b05747874b3386ce08e420f4b2196661964590564b8b621642b24c16d251e05cab23c7ed234e1642b22c5b323fd590e15782b30da94a2638c938b06ee0fb494456418c1a488ab1fc2b3074158f63548858ac77492c111920aac731c4c39356378a6e1e82b1ac6992095453e3a8914eab970fcc48a55a1ab96409a997c69d06ba4cbaac1ce9d0ae6180aa3ad61f205e0efa860c70d06ee0de40e294749a1f560c14b4d079f6239fc17d8fcc9a0b341468386ab1a19341635386a91a09342e6858d110d4a343a722ce451be51ffe7a48ef502fa37fa23bc69b09aa112428c43518a6e568214ec0e3006a01cc3b487910ffe022403082010a5a0d442cf90c1001a058c14e8476a0c314bc3189060ac675364b18c14321554a7606f86c90bb6175c8eb87050e124e6494e874124de1a2ab17c6c323de1a2c3498e94aa871c641d19543074d48f630a861905e931be26c85d70b06054c02c80511171303e3448683139f0cfc36c485990b21b824e6c9cd181e273c2d48c6e9db316347704e3180b248f2717ced91c5e38c2b16c105049d58aeab8917cac530bac136562780b216348428156ac4b06fc9b94a85879a2a12b11c3f91fc95886165961f86820ada856c20d07fd1e8e0d7821507961e8c8564a93870a1c1c3934669898a) (ReplayFast.packedGroup 6 0x5a649a448d7987a1d0c6088b110e565d7446b8ba3179630cc5ac8c1f13760e4e1e5821b07255d760a685b12c9648042cb857d00b6118c2849656aeb713ec2315759a2720e9a9b5d36b24155d5e156893caeab41148658740aea706a40d2822702e55d4613282b72c3e0d0c3a05451823a5142a06c2c728195716384870d2b895d3e82e893503d90596100810f02c945364779203229a037ab6ac0cd01b2036c10682092e5223bc28681e8a76308349d856cdab020534820828f04fa4fde9fb8000a53b036c36a4305ac1a0e2a026d6d507ba4eb41b888e12d9a21ec1c292712a764e8c8538305009a097419a822d047e04cca7a803105de138494e574d87ba5d1ca9d93a32b1e0d9c124515186ce4542ba5c0c90ae55d26153974787ba21ecb6683712a764e8c929835913315aa607d80bc9ca3027c728400180025aa2880c00122013c360008f0c9e030004780569980025a62883c001220d289e0008a26ac730004b1c56518002594246cc00111b14a76000929ca18300048605637800258dab19c0012c650dae000836aa73700049cd47e380021f8aaefc0012bbd57f600095fc91df000447746fb80021bea9a7c001269d46a600091a8a0ef000483b50ef800243baaddc0012b75389e0008e26a75f00049d75115800244523d0c0010f4150b6000942c96ab00045aa4b5780022d5a906c0012419454600091509d47000475154d180025342a48c00129214f2600093c886af00041ab548980025222a47c001291d43b600090eca94b0004a5254df8002537aa6cc00129b148160009204a5e7000497952dd80024b72a22c0012889399e0008e66a8970004a254f6980023da293bc00124ed0f6600083d8a85f0004a175433800250ca8e4c001239132ae0008caaa7ff00049ff5139800244e22acc0010ab144de0009136a74f00049d34d138002344a469c00111a5450e0009142a4b3000492c528380024a0a945c00125153e2e0008f8aa3e300048f852038002480a903c001240d4036000900ca08f000482340df8002037a2aec0010ab900c60008030a06b000481a4847909a211aba2c3f112114e2e9c59743823a0e92ba0c37124a55cfe10681c50b062952a0bc5d9282e176ab9ed0670c895cee3a29246ae6b1ad43a2915d0e721c143819734ae73482493d57378d6a49ecb81915d0e0a5cd638c94bd24de1762b99d4290b895c869669720ae6313642ed572f85a60ec2b96d1d70bb55cae00088c1222a440ab94c00101b6540c4775727800202d493092e723c643b40f5572580021c5caf28ea2ae471a7c928572180021c4404e890912020f9c7518cab2772176c46091d6ae3f1c1c3858373211f423c84494bcae3b1724305552185ea548419e873aa9031854a40571b86ba14540cc841eae331d0c82057178e92410247cc00111f1586e38c961a91f308f447c80c701b63a8ab8ac69f016a0c6ab89d06f083d207600087492bca412c11e881d2c0607a4a44926908395c463889098ae1f1b249a4567f80023a8c1b3967eae1b1854361868aae1719cc3954c1b8ba2306a9b7c2e326de56c2482c45d120a1652b84c0bf114201442ca5707817e228402995acac03515c07d836caa63486ca9887092a251f2600081bf2c0248640a487c8aa27136479d95130bb55c160008f01299600c2b00d23706e206fca98960124424f4ab81c7090e06175c33d927aae031c442bd934912121e34905867b14d21c3ab7fd16f0e1d5bf638885b12df545be000916eadf70004966969924f55be609993d780024f5ab7bc00104f244dc30d8f0cacf709348b040a981524272685cd0b2cf50a9e9cc87050e920f74b03873f119a175c8ba8b090d2e0a9ab7ac7470c0d5bce938878c8ecb1a4c39545f98eca17e2475c6150d861a1439488eaade351840f656ef840a077412356ed888e163a868c0ed21a120062cf8800a86b00040a49434add700ac16f9460a04340840b64e0f9c1e35d2b74c48f1f2942563aa9094adcf49a40f656e5858a470a007c331001d5b8e211843eadc31d54121841aadbf0a4418e56dd8d36412ab6dc69120955b667fb8f8f0c62400ab5fd6bf070d440e3aa9102adaf1d2420056d5a14e06649d156c7829a5b1a900c14d2d7e4802798cf310bee3dc2b69cdad0bee37eab68d24700115b3e34986849eab123c7aa56cd86e225c2b65c6d50e715b262e784e2ad8f48044a2c70d0b291f9605d81e480031f9400089448fcb196c32c87e4ad8705342cb56b78d4a2c82095c12b07f95a9e05a948aad031a7401154b9a9723bcaa0dc59f1e814f6e0a6936d8b2a3bee3868386920f16cc2c740018cb2198400089069def53ac77b49439b26123c768481fad4e3bea40ec23928351f263868f010bcf0bac1e244fb80b24f6a251c57b206d11be36188ea8603427c1c696c12d860dd42dc8301128a44da180c515071a0a2484f870d25a25adc05f96c10b7216dc2d985a304de05d44a18ce318ca32ec55f8c3d14ba027c68e936d013e151427d881d103e202c3e484a3093e0c0c180829b08de03b43b685e72d015b1629d929ead87051c855887ead83051c84f96bf8e1a1642991c2bd26455af63668662ad771a0c344833f2a295ae606e96aead6f051c85593d3046a07b4b0ed2712c395ad60a385149d4b4624484409b8e2a026a0e8c1d103aa074c75241d19a3a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1c2bd923f26161762417d52d2b412076b7b938e86570cac5e547fb94d218da3e0c21525450cae01d8a3f182230f42d88c3304320cac69d440b8696102a3d7c1272bba00c2366c0c923a9140e1aa835f01bd11cea818608887f1d1c304950322fd0cae01d8c11065630f2212c73f041211d21d7c6a122e90cae2dc85b104950b5606580db048d094e1ca82ca8077235c01d93bd187900ee46b832b00765c4203ad23f0b2215fca6b403b9822235c19583af007607a416a8253027253544848ed70c9e593a023ce351dba0bf4771403b98220b542c481e104a6235c3a4872b0a0e177419582d1126a1434055814d075e4b24b91814b0e22461c2c685b129aa13b49a4890911c25d5475191890d9a14f4ba889bb0076011cb698df91b4e1744615404782fa506c023403b84e200ec6d08d931b3e365c6ca832914d900ee978803b084a1ebc3b98e1300ea03ac76a43af85aa0cac46b8c1104a65c8c2c694d505a208e411491db07524d2404e89090f1a29acb6685370a250b56129832b0e22235c60887490e564b2c16a81ed03ce02c42878507000200acb7842d59822235c19582d104a65c8c3a4871105aa08a42bd8909137615fca6b89350e56143428382392d9a1c2481094690b0e15f427681cf26921b34a1e95d3075e140c6fa843f1b0236242398d8a887f01146d3843f1bf1140e07790f91d6e3a6475a84738ba2167c23943af875e35fc6cd8d911b3e011421fc5d10ff50ebe74880ef00ea1dac1d78eeb084b10fcb7184251e0d0d8e3a4840f0e790b5660888d706564b2c11c82530e921cac2ca850f11f1094e46b832b0e22426460888d70656094c16a92c902721d2439585890a0607a41b1841e8f7f45bc34543638e221d249a4882f2de20d8c33886a08a07304412982d50296235c3a4890b0e5513ce571830d861a13c627984f109de39d2279cfeb09ea39e216ac8d7047a15bc1958c110e92094c0c5906f2a9a476c11482390e564d24484840f20aa16342c4907704e20b5435086c92d990b56608878d013a1c4420182f72bfe567c9dd831504160af460382d5059d0c4e7078d7b09de13d46bc42d584020b54186ce7b1ff613cc7f642d59f8e443419183211f05094e19588d71822140c2bd857f04a6079c76b890884a7304446b832b0a0615fc2bd94d7103a161c2be85b1259608e483d94611212103ca448c1111ae0b4449a856f2772147496587490e56100c0e793490a7a1b2413886a105ee02bc189830d0062094c58e8c5705aa03b40778fc885ab43e475b87c11d563abc75c808f0f7e0b548ec4c579bf637dc6fc8df509de315c6d350f9821e00dc03a817921f12c761388ee71de23b747618ee301ea07f4a7745038e921cac2ca850303da0154485d269083d140e2ca92cb0472140c47cc1eb105f1c443a493491d464ee436486cd2de24234417450384721c443a4872b00aa44a42318909225e0f8c1c695708657235c608874906565c5c4858139163a140c382857b2b7e1c1411c874911c21cf439c80872d7a5222281d0511822235c195890b163a5ad40f4813911f21d243958b170a065bc6baf873cad6b4144b5a56cd87c64b6ca4456b59822235c195890b02960534b8b9187163a050409c88f90e921cac34885cb1a161d24baa873d07ca5a8472c8a94963b304446b832b121604e447c809101565ad4382874916395ad63a4872b0a1e2c5a47cc7490e561a4411e88f903d25b3476b96072d695b36a5184ff24155ad676b83fb01b2036cac4c6d50e7d4d7676b887692171d24395890b26ba1d24395890b0e0a15ec2bf94d70a1e165c2e582352b12079aa6bd6f103d54d762c885950b96143c9ae490ba8d623e628688c08657235c19587490e561a842378662903b48fc2c885970afe15f4231975b00aa5bc2195d051182220742bd832a903b304447c813911ae1d2440e890b29ae56fe0f495899dae1cf2a6bc74904722c7639e874929125af439c481d91ae1d24395954d16390cae47c8141103a0cac46b85cb11c25d7247cc32b11ae30443a4872b11f21c142c885950b9608d40f381ed015e0c4480f8463083a00b4baf48f9903a235c60887490e560cac47c857b247e16542e5823503da02bc1888463083a0f8ca7848f991ae1d2439588f9046a07b458ec311083d23e61958c11163a23e40f581ed29e6518247cc81d11ae02bc23188e129e12076608832b029a5ad447c881d0e0a56fa47cc5cb29ad2076608814d11ae1d2440e81eb03da0814a3090eb2d9a22c240ecc1111ae05343a4872b06260e32195c8d718220cac828881c91eb0fec0f4481d8e921cac350881d0272052c47a927b0ce2482a47ac23d118221dc92188dd9dae07a240ecf650e921cac46e87392e521b248a6432b9822235c470955320a25d843a4872b0d263d9411e832b0b12207447c94a324f6482c29b88f52b12139240ecf6503c22074331432b847a1d24395946b03ce02bc188841d07ce51a42ca94f106555d8611e87490e560534a3581e706260c4445896c7083a407cbafd20b1dad235e60888d727822b9a9c3c1410e8e08dc2d981ed0c162af42cb4b1d8b96165a471c14d2402165c2c8805b11c520ae16986a5163a20ac9c3564fa6920274b27920aaebb16442c7814b29e2118a94ec7110e864d2404e929d22fd235e46b8ae6a04b0fcc8124ba38e22) (ReplayFast.packedGroup 6 0x1bbaafec8852bf94f269d693c8a4ef49dcbdb4a519462256c10d8a50a5ef4bdc6fe4301af3e0c02c0bc2c522055f760a6922f2b02441ca3b97dcb02b01648d85813a2da524c0b75167ae820d7428a82830ca260448d886538a2a053cba0835d22ce194a8e4d5812391425e1588355059502b634f80ad212d4d7eac6935eb02301440258a2f0595194e1ae8515050650c40a78653145e0cec05c80f927aa557ac07c69f050614549298373301246c4059980d863a602eb2f831ab0135c54b53965f86aa0bd28b3c28322ce0cec329d25305060b2c49a80850ca60324b2f5807a416139406d980582b61e32bd3c70d2f4e1762233d12f00b2119ac01d20303cd600606d973eafef1c5cbfb57ff8e1e44bc2c59496affb1c342bf857d226e0e22883d10725a25ee2bfdc45325a55fe6058805c994f582c65391a2afef1becb8856ad819e5ab2a0dc2b307460e9c107941aafeb051c85557f38aee144abf8c28900b20e32bf7c7172f9a17241b88855298a5b8c99b86fa91b7236c1958b62afdb1c3496897e6afd75604bdc844727b55fa6958913707195f9e1b992b12bba50ca1f8c3f12c0d59b6b368876af5750ccbd557e58e1a15fcbf1c57d27ad114e2298443256240d4abd57cf847a2bd4a3542ad855a5f3aa13c61708f611042c09426af57536401593d6ad8f090cb7080832fa10a560a696c70b2a0a54bd557e183d6507c88057df8e8e5e52477d5e50e8e4a9c36788eeafbb440c1ae97838d42412a933c11702ad0c3ebc1830f24cd5f6e37d96e2afb305bc8b6857f0b215f5e0b89189040e106a133c5af2496099c2bd933d2416110c27257d5805a1392bcac7172bca5e52b7cd6f9214d5f4e12196e12fa3458410781a6a54b0a2495257cf85be09b2be6c7172df55266a4c841caf970d745e757c98a6e5aba67bc6a719ed5f1e77481811be55f1629b86d6af873d147248f3f1e82200476657519fc63f7c7748fdd100239ca108c3f904960842658c87b1efa06dc16d80de95073f8c7f08f1d000e39ca0d9c113036507060e09750936326c45414ca9995217846584c3f838630fabe0ca69041a5efe0ad8386af7b05349ed83872f77114c22194328d2b1a5490957b9af6e0a2413c97b4af6f0e141c6814928655ed6a1a9433070d5ece1188608af63032412457af8106051c2db81a9034a081c12650ad86e241acbd690ad21055eb61b8906b23ee0efaa56c14729590c161b98304a67f4cfc18b56618e065982bd5c28120695ea60a68f9d24021644823c57f208d5e9e5348876af4b1c5c9cc57a3851650a2bd0c44b06e64ac2bcfc28b29b958760a0823503da58740f3579d8d3645d2bcdd35d037245fabccc19f0b913c0e06c83db1e055e5e200841caf2b34d4751948f2161362e09f8d8b28515e4e8c28608af23066420d578fa4f63c048f985d6acc31c24b30927aaf1b1eec810578b81960db2bc4d24303d150f6a1e8738af0f52fc8d086c909c55e16a108152af07014c02b81eca94f0fcc36094a6af0315fcbba577f9e02175abbec0cb016d5dee14591c2aef30d7488157778d3a412abbac28d04f600c2a46d03529195dce1ef83a0aee3046ca2f56df8d3a5b7abb7c6110c264ac2bb6c0c901ba15d2b37d4852cdd5dae16a8608a91b58e4a465769882a1822bb3cbc90ac55d960b483eb074127e61f08169074125764ae8215043227e299fd33f06315d8e22e920caec337f475d81831e8d5d7e2ef8ce6aebb032c06d824caeb71c641fa873c938f256c4e3809f12dd5d5649e8000aea33c042ee574d802e02ea502ca0513da282c7d189c6ae93062c1d057438452106a135c26b0d0d5cfe91d94fba9f61e32b9ed41b074d5c4681a870eae0301540f656f1a106002425156e38af61c3ab5ec04b0b295ad60c983a6a47b0cf491e569987e6037aadfc3e907d6037aa95c5810b061394a6385daa4b3006c92c541b86de05b408a8386a563053c95853cba77616442c784472c714eee2be90352c7211642cb538f86ee5d0c1e0538b81be15b48c75365841a037a720ce410b2141de2bd9076a68714d4b07530b822e072a978c2410f414b8e09d8e98a56304ec01851d58e360acc88f9631269d447e1bd93ca91f31d1c47c510d8bae55ac46084db09be4cca537c1bd14dd43e69078139006141de9b291869f8f04e40004f0787da4e2a77cc3d72685207638c83ed103a4a2276ac6fb1e193ade08a83a69d3344dc8e14e91a2721c3a73cc2452161384e1b883850512420c8538e0f822e054a6cfc4d72709366e77c8ffe9b2f082485d82489b2b090c20b4d8b846e07b418487fd2a56463a60ecc310bc217a460e4d81ab02441a68fc14d2b02347a6bdc0b503d1347e883859098af0d74a71887298671d5488f4bcf8eaa4b8a5d3c23703ce07340d14b5f8d8a1b1c06f4b3b96762d7c5a54b95807235825afcb3b179e2e5259dcba707962cec5af4c2dae7a47ba615c2d30769307e95882f29797086458ec09f1a3d27ee484820d0f1900ee01d865d1879174e81b81c72bf627ea1dac4c5035e0ed42e947fba60a5b423f1c74526090cae2d987e28077304461e832b20aa16c49de8711007630cc60f8d350bbe30b42bd871126925c043c687fb2e7d2b8ea91873a94db5d24ba64301828e0c02195cc3d0656415251fc74726a23f02485d0350b2123e6b4c873891af)) (q (ReplayFast.packedGroup 6 0x30541218bcf2dc23c9c02683e72f7e323cbce83370eaa3e9494b91e90daa032c8d692a5245e02dc0cd8f53149631542a392c29f4b325c62a86a508e2151c7fc8fa5200142061698aa69e4f328460acbcf0eaa4a3c2df8a9305865f4a2a7c54f182931d62a28c68982b170c548d3c71ab1153e2a790552bc204b45488f269653126c24a8ff128023fe2548c74f0a9e26ac84c8707070e31d482a95e1025a3054594884b2006050c8598283058a02dc54884192102341a594c9ab0e9e152c89685a518e61a948008b2922e615ba896cc4b1ffe15bc676c50924a130563a789ab21321c1c1c38c75028630540ba8ced21660a0c16282bd016e2a92676c5a518ed2a968018dfd1f963e3c73e833101da44b48de454f8e9e153c8e18aa5215533768a2925b083d153e327854e999f32cc67685e9199d27764ee8cdd199d153e9a7854e8f5703ac0f98e7f0f5608922a7c54f025a3c9e1348d5a8a9f1d3c2a790a720d62a960cc90be8a9f1d3c55292d522121214be0812d0e9e05d4952887f2e3642ccbd590cb0aee00bc0168d572c3e49f42a5854f10963bd47c88f271ff23ec41948fd4a59f4b3c2458df4954b04b43a792a510fe5c6cbd5802f05e64b543a7971b182a4a9485980b7221212142bb8d572e365ae42078aa519463254683510981ba442296ad79125a94d3e9a7865919094d3e9a7865919195ae620f82c90bee3d4a9a7c6590e221d3c01d854b10fe42cc7518d57264f14dc9a452c39e46074c73d516789323cfa660cb2117eb33045fa5057870a0e1c02b90569dcf0ce436a4e318462106a34ccd050d31330632d866119f52fd65fa89bd0602330464e4ce1a14e0e34be091050fa1330677385b92d81312e7f78c4b233d31d60cb92c298970b1ca8f8b8b9bfa123c7fb4a0f8aee458cb5c49bd97ea26f499385a3308e304a4decbf5137a283a52fc0591c6200b40a94a0f929a283c52f8c9d209630ec33191672fca1a842c8858f088e4b8c5c54c3b8c52189c611cc7507092e2e5088b8d1986604c9ef4a5f9892297c5088d0d19d2152c10b8fff16b63d1a507c94d0b922e2c50791c32156576c2c4813b269e412c314866297172e345088cc330266142507cce91892343452f8a11042e612469d49bd937a61346608a0f302661445c549bd98961d3c4de89ab20aa1c9c389812d058a107c6cd8b5ba0e2496a4decce10e9e26f48e1872b0c5230ea4dec9bd1846604c5ad985182ba34b2670cce1309b1c541b791c30e9e44841f082bd2e793386c26865918963384327874f0a9661246ab841f23d24d22c26cee70ca61964391874f1dce312cc26885506e241ac85390831e06162409d814f038e1c3c13086fb309f4cec905584d99c2612e2a59849083e106c92e8a231aad6126838925b0a96355a528ce390b1a2942148ce3905226056c0a838cb08b0d7428a9741050660448d84c4b8e9e61144d590550e4e1c1c3898387025a400cc2392f7107320e462558478e9e1c9c38383870e0a26ac3f7858f02761cac315887f0ca609e4bf484470d414bde02b8153005a120c7fb8659058e119497b58458b623b9e32c8c8a8dbf3bd477886df1dcd610e8e19841a1560dbc38a8b43022a2b5a5facbfd0cb22fd2c1fc7192df560f622e814b247515e62f78ea108ae1a6c7ce931900a60004ab080b7019603f42758578b077480cb0158379c8e1c64c1b927b2e5a14ec2729417307300b40e2583787da59cac1ac71924f5334e50391551405296e52d81af19a506f60de803095e300ec5785309ad4e22ac973898b04ba025402d842b275e4bcc87d9308b06715849775831a1c602dc2b3860ab0530d0c39d55df9d4217bc9118135028a4832920c28b248248ca1c5c38b110a0a4471c8385028660a2823cea1028e411a898c5ef08ae5584149800087170a4434f838b2bbe1c2c89855df852222141c595df0e1644fabdfd1e12f7d1bf67ff86fd1f9511563a3979a888b0a444428e39070a111422a9432b05f1c5cc16d7a70e1d4eee7509561277654ca91cc4572475411e22b8b3125a2411c2ca4a51910a0a4452892391f3a1174a19582b878a5634afd5829889250cac13d7e7070d60963a385610c05608e2259432b04305bc86e581f829604e4906581d8e0a21dac0dd2e71cce262abb7c647050e1a7432d8be8ae53152c54c4699825a400a1b0c3610d322fa2afed02f0595538e9a591f08fcb05c4938916d018e081c3f2493da06a0b7c49e4f3981b25ca214ac28b05292fa618b831d205e538a0dac16f02e2047c0da4b31a4463a84bb785ee94a322c4afe95c30e163ce24fbca5113ee2cc45f45819890610cc2c757e78e1a5f9abdec5b32aa523be96688eeadf30dc4b7c57218e8e2f82536c04d14d95b361ee96cc8f934b343e45541854e5c82939c7512a81155e07a8556a393038c9394295a3920a52bd3c7072f4d0a56ac08294af535604bde579fab025ea2bb8c58b2ee10136854804c99af159466b575b8e92586ab50c3372d4159763a791f49c8f1d1cbad408b8116391aad5c3972cb94b462be92d0a73716249cd552784ba549a48ec91d0d0906c603281b08007124c00150c186f64302862c0e72189559e29e95aa96870dbc5a154df90aa537a6e0c3491b8107d607881f4800f07f40034b85a8d22e12a97c6932acd4eb607c952e80d74eb403546ef8d26) (q (ReplayFast.packedGroup 6 0xe0c20d83c916522d1c3ff86a719962e4c0238ac6968f28645a2c6a710b12ca650a8cc7158a2e44023c15d008d2b063aa872b14f230ec6fe8ff70d42123c2848fee94f31d5453c85fd083e106c16288b1070a470c386870b06e629a443f97e90f1a10ec27f93e2954325ac3aa872b154230ec6fe8fff0cc6124c2a78ff6954325ac3aa872b0602194c53c88df20ce29f428986a1245e0a2c85b86470b1241ac3839297253e307c68289dd1bfe12647f84a7d8eaa0244bf28595029e29ee87190b1016d29e62c68627214e42ac3508087142d237e46f92cf25d637ea50bc58d13e3111cc13496b860225ac4f1c9e30b5616944f349e393fe16a465a49dda0023fec3338fac93b75f942c78591088e04ec4ebd7e727ad26864d08dfb092237da4d0c495261925ae18085cb1ab1220622b856e8a9f0c0432990670c7618fc7fe90030cce3ebc1e9c09513425f943878371183d09a62b78b5282fb0c040be85a3308d05f6134817d04d2193c440812d12d630d462785e5184909a618085b1308d05f63a7817d13561c9c82a8713025a0b1c80182bd058a37f4625912d1f1e3f2c5e294011fed05f60be83d302fa0c04327812d309a21fc4eb8301309a193c3a7854f2c26106483884850c9e1d3c180826893af5f9418086530cb20dc483590a721063c0c13c813b2bf65fa4928889d8d421eae26a85d68a9f193c88484850e9e193c18087230a9e082420f8269858a0b241c6858d113a612c13446df93ba333a2a7d25d2d5e5ec420f43d38cb232e418086530c9e1d3c2a79613083241c40828359090a092488097ad05e2081c3c683d306de1c541d2454f8e460c0432986590c9e613443f97e50a9e0dc483590a721063c0c3878279309e57ea2a7d0cb2f820c04c0991090f1a12141e9c54f142e27f42f089f082fb0f4c18088e130261d3c38893bd0c9e1964329887f12da34d4bf283e52f821eac0be8cb70d4a356c36a93b920e2107c16482c513ae43720bec7111a6a432c1f2864f0e9e1b7c4ed815d13c61b548388537083e0b247a9859f02fa37da4f1cff91f6211c45a282d314f5276e7768ec31dea11c436a93b90f1a14dc7778ef10ba2152c66646df8c9e1a9436f815d17011b7e35187111a6a1d3c77186671dde4ee466e948906ce1b7a3d5c7111a6a0f2432783010ca619641e993bd108e1eaa4ebc14f0b1a0e14a1989d38e1610ea4d0c70b0c2e18644b9d2b1070d0f4e18088e130261c449de864f0cb2194c69a83c921960f4c4b68cb90a9f25cc0ae8ee31dda11c42a74973968e2e1cae68a7c92db4a5c9a4454f97862b021e9c9a112e60b4c1d886a326910c1e2a783070eaa0f4c2d1940f24d626acc09872720aa1c1c3899419070e04b402b8153005a120c163896d18823bd47fc8dff0b3a06044db496d992a2ca46ff43d3860e0f4c4b68c16933f2704613981327be2d724b6c96d060e0f4c2e487550d32267c1b7871b22420f84159973c933f604c4cdc99b1de526760ae8b82933727644c7cc7902ba2db24b7d18910ed25b618383d30eaa25b4bef961b10fd25b62e48663051648bc8d8801b00b2012c241841397163fba1e9c64f082625b41e9812d12d7212c6ad441392da0f4cc228e130c9e610cc09896b082625bc5b18c7b17560f4453c496f82ba275a209c12d0826326477a496bb08a384c4ed898f13360f444b5496d93a622023d5c9e312da1eac4ce484799a625bc5018847133d274e38893bd07a6274c5d58d35079229e6327984518e61eac55049d387a6274cc2198130e224ef4c21864f0cb2611469a90cb13ae05747718a49975a0b4c55149d796d22cf453c9155108f211c86149d38e224ef44cd8d35079225ae327984513a625ac3d5c6a52e5d0f4e1e998430f55220632c803a8f5731dc65189d730262dac0ae864f082704b464a8ef487a7610cc098711277a29244eb8b6b18ee2ebc0ae8d3507ce5f0476181af19025504b9693b9282d0c1e3d588811cba305c3d588811cba27342e283d30826106c20b8f470e523c9c3539003290a520cb3783391ffe487c816854b018a145caf683071efa5cb2209c5c5139a41c492d8f4887a727342e28fa51e8e103c20983d29f4b27342e28f270d4e400cb378f499ffe152c6434f27943233bc10b8a6287a7107c83883d319ba366a72ec9cd0b8a1d3c3938a930e0e1c4c1c3812d25ee212c80148818f5632844e685c50e9e1c9c54987070e260e1c09692f72006217e6208c4e8f5727342e287490f56217c440841b20e2041412480d919c3581cac448818b8a27343d590550e920f9c1f1840f02e23d1c7798a951102305a54ac9e7196a085c52748819102152c7ff8cdd0a6a51ea440c9ff02ba2df242fc7490832107c7e583e507ce41c41248cdd01fe3ffc6cd8dfd0daa18bc31e863b0a463e3c4408ff68f57415450a8cc711c2604c9ef8b908a9f153c3d58bcf2dc2305454a8f2707920d2442f4ca5af8a181254acbcf0eaa090c82c97d305860e14383887f2f2a18148f4929e8f57153c54a8c150f562e963238c8e90bf3294353885e8f572f3c12185f11a0a04b47a486632dba48bc0ba81430336063cab18dff0f563bd254acc152dc22f3c3aa8243009a3e9401d8a41174a5e748d68ce118122a54865814305a6027cab18e5c9f4b013482c8c15191e3e943aa91ad010e5e527d2cc1518f2) (ReplayFast.packedGroup 6 0x2fd2045c08b185e0e341c2870b00960c1c383978503362a848e1906b20de30c490b887f06e601a4369842b09ae137427095ad1d4615cc61e82c9179e4f1c73746d381161b4c617838d070a1c2c183870720d641bc38696bb0e52553a369cc2f071a022c1c2870b00960c1c383978503362a848e1906b20de30c490b83750e1a1a4c1ae97cb2abe21cc20b841f278e4a843c7874929c20e2c3698e6f18793b7e2cf8cba9cdf3ffc36f854b2bd930be163808a9817025c26b97aa8da715dc0688537081a5eaa182c3d921121a2434587290f42107a045c3071b921b4c0458307181630bc8e18305302a283c6d4d5ad0cc530be045830705160a2413c8283184230bc6084ccd8516198a625ceb51d5e2f1475e44738c6211ca007cc45189606047768e35001e3bd2625ce7d1fee003c8014c459f1e060476f4c2188be11942158691081a00b430d8689067e3082617c30701161b4c60582890506312c6178c4516a5312e8338483090a4a5c51a802d01ba1a0c34581532a4e575a622c6d3011617243a7984d08321c8c46f8dcd09060dc48be4c2f851630bc3698755083e17f4605951f2626104a617cc0b0da6022c5ad8f810cc530861768153214d302e3238c058c9e323a369c08b060e0da41b3835d06b20b148e18305302a0e14835838d2b5a1c1c38594552362006c3698c050cc626ac2e296db1f6217f42b995032f92584a602c87f06b20d9c1b4864f0b9230f45a982bf1806312cb6d95028da7419c369868a980715bc511835121de56da5b4cc0b180a17a46014473988a30842f48c2e8117022c8e1838506e611cc3a98f5888e74a9404591c310fe0e14a19837320d60c1c23982cb141e333411f822d0562598c33142b1856236a406f95d709ba58bc8844a0f8e9e193c5604473860e4a9404583850e160dd41b9906b06ba51546f38e15238621fca198a0f187a198c23997d316d22d4c70cd0670c761a2a239c307254a022c1c2837506e641ac1ae94551bce283c331838d238606642e184732dc1283e0458a0f1355379ead68e67234111ce3aa96db10fe5e54239925c982b419c46f4a0f81160e340cc835d254a0d9c835838506e651548e1887f28660dd438587070e1a0c1c507864f0cb23054b098dcd1bce385421d88df09ba00ec8c94e1588be399c8df4de7881a1a2cb48845f09ba3a8c6e7c8df12ed022e183808b1b931d4c9234da996be0ac48f784dd01bd1efe2b9853721de03443df41b38c6206ca5e1d2970d152da62b783510819022e1458c8f058a2f3c15e828304f20a2c95283070e9e283c3278f8116d242cc20c887f2f562f0c84c808b22ca117a060c977198203045528dab1c3235f46f78da301ce0c8c7ea4aa589263fda060cfdb1c423c3c8138f2d064639bc7ea408ba0aa00b430d80b702ea100c5528d9b20ce4a5c345926d2e0a25dc0458dc900ca373c24e84971b5238546f381fd0181373e6fd849b1fd937266e48dcf09363e526e4c49d092e37226cdcb5318212a9666792971b362a92667c705005a49f430d843b09ba234c6674bc3860e4a941628f81057a2da443f97ab0c3600b4141874f0832193c5078279051606648538dcd2112416422f8bc3237d41661458fb191be30427d2d02d19413e6e7fb93111bf93e667c484931f193e5eadc86849f270cfc1764f838d0a1a1c04b916e9f031d3c20f4f7fa0de0e327acc3690c962b027a4c0592f09370e6e18f8109263dfa784c92122113c0e02c84649d1f2d4c61e4e79861a302272ecef31fee0a7473e4e4da09a44d2712c45f11bd2eae5d5841a9c3f0e141b98ac0860f0c1c32e8df18caa323a6f4d0ab13dd378e07180eb1c91377e9e3919e9bab459c7a2432986520cc46f14dd19eb2396c17e8f829b9b25b48848484998337447cc84931f3530967e28fc3091e37925d6d29708752e065c08bac94271a7461249efa92a06924f2c9e513de17a45094307860e100c6604dcb805a006c0a94dc5a3620e32669c0c919a533b68848a23217615da669c0d90491333e7388ef31cfa3fdc7ff88011fdd33365e784170b865f4265bc69b089238b265ac47d01bd320642a83711e1900160768323069e1f3c3b687b7000931ee8ce8cab0d410c1e201830698e71c6c1d14c4f8a6a4512625d11523361912620c47f16a530ee1b7871b07460f8461ac36f0e365cf2618c0c9018e040420f96d7082d30961c6814320d60e2cb6f831701720324acf4c1d8c7e30668be90692c1d2f0e9d7842b050211925d6cbad1b9d25de60e8c3112ee30e25d7c03b18312eb66e4848b1b952eae1c395ab033d2e2e6f886671ba92e065c0849909263e4a5c0d6e91f2d2dae01b80351a392da63f7836f0e2a5ad25b1cde11c4a199c70f485f9bce122c6f4484b9096217a5a3cdc51b99283e327951f0e9e30549528a0f0ade337439380d10a661c1438197ab19da10ea594c499091e3c22560d62108312a8616389ab03360e32507c74f2166288c66e85372692283c16291c320d60e3492e9790941f288c391874f083e10640cc90a72156283a53ece231c3a199c6ef496b9c9e124c726454f860e05f402344a5a51a02140a7838c87a71d5473c404792d61d5402382c705925c4c1c640478602194c4b587550e562a842a08ac12a3e3a3c29a84a50a9e18ec31f80290afa455ca80917d2cfe29f42fe83d33026)))) (q (q (ReplayFast.packedGroup 6 0x6ce24e84931d1506062a081811b8e369c6fb8dff1b3206cc6fc41818d6231143698181092a3bb2369cef31fee400c7fe81b31e491ac635884950de63e247908eed064603b42cd8f4a8d6339747c74653a6d625dc2aac56f0a5f26847cd44f184e20824a7985b10b1a1c8cb0c8cd3214e5454b088401041600ec6ab875f09e2124c6f28d711b32375c9808fd489e33f147768fa91cee0c8c7ea44118da627f42a389c48503011c04582812b8e10441c295ad0e1a198c2c7838506e60e340a791c310fe21cc383870d20d60c042e5904b0d260ac416594551c3210ec338864485630f4c3aa82bf056208c420f44118502022c180828b18ba198c43f97e50b1e022c13c828910fe21cc01683010516172c208936d07063cb2140c0470116193c32c94d50502470c1c2906b071a26ac43f870d0e160dcc0a785b12c3221cc50795ff28aa0c1c21d88df09c2133601d8976860f419c5e142818116011ca6a86590c9e1d3c1808283051209e4162817d213240d47c0841910e6186c2c785b10e465864838870f090a0dc44e4425ba0ce4a5c795417d86026132023c08b0ca605f43aa825b23860e141c6909906e6053c8258873008e111cbd08f590d41011e0be825b070a412c38386532386426414082cb07a61bd41ac8307008e14ec751921e808f05f4329825b23864264045838d029e0e141b9887307a60a041658359008e0c1c266906720961bd43aa8a7b0e1a163c2d8870b0e0e19143318b31253e237c41c8b691fe239fc27a9000899b1d54bd984db01bd0c1e023828104b60b2c1ac817d01160e1482586f50eaa194c1c6814f14f61c342c785b10b46470c84c837310e641ac179870b0e0e0c0420185d70876559c94f89bd0a262774278830716d10ca62898c58808f0a0412d82cb02fa022c1c2904b0dea1c342c785b10b46194c53c951f0c8e30f40238cfa850305f412d838506e61c1c83591c30eaa0afc20f8419158208c41a0863d2d5d096e0be875504b61be4301825b06d20a24329817d07a602dc04583010502426426686f924561ba432e981304f221cc194842904e210ac3fe802d242e08c43aa8fed051617c42c690a7070e5cfc29f8c3d298e1c1c75180df063e355cb59852f1aaa1d7c3588da71bee36642aa859f14711ac635889e48ebf3e646e3452f9cde221c3588de51bee37fc6fc8dd70aaa14ba358c4931896154e0bc8eec899b4abc13c864b2c3d0ca60be808b0ca60a0484c97e50516163c2d88c3d04b60a04045865321325f940be92170b1e17f460a825b06d20a0413c92af0116194c84c97e5051205f41e980b726da485c2c785fd057a192c91586e90b6221cc21087551fda1b742f88403241653d453e871d0e5a5b3428e96b32bce0ca46aa855306460d4c3e687cb1022203c26484cd0d6213c42e88f2e8aa73e1c7c685531b8d0ca6af396b31cc60ca444389dd00c20c8c24c84f10ebe07f478f4a9d859e29145d48a9d18be0b4c0d78ec094fb022c0be936d0706194c12d921705024264bf2858f04f20a242fe887322fa237a3eaceff165230c2140c25b0dba022c0be87550ca60c0485595db0276342c140858b0b1a49ac976862b232a118ca8d8fed275e485c957836907a610a493196110462062c1ef80df245614742af86e9187a29f43ea941319851f561388aa51b5637846be8def0faa368a53ec9a1154a2d8a140c28b01160dbc18082810b1e1c1438482bd2a7d0a060be808b04b64abc32987552156342c915921707ae5f043c685fd04f23fb42d8975b0dd20a0461e47d583f24312140ccd7182a0a022aac1fd04023642194ca7d06262d1c1948b8b01ea0d4c3ea855497172e2c6f542818502319e1868c66850327742788c5b18d617a462f425b8ca6022c12d805b21624264140865321624264045817d04b6016c7ca89db2f0542c612d862b0116096c329817d00b63e543aa926b0602317261dc2b318753e562c690ab070e4264a198a172096112c350425b811605f43298f950b1e096cbf2909990aa021a12dc7550b1e1c14393857d0e124db41c1813b029e0c04a9f825b20d2560cb6e8c5c9fdb0bbc17980c901b20374a6f4fd585f647627cac08b02fa0a2c2d8841126da0e0c09d814f0cc609e4796cc1d11be30f277dd0b9158d39be4f389f30bd22862685d1052231317633182bd187510463aa85fd217d05f6045830102fa470c1c2906b0e0e104490987530dd21bd420f841919a60824b5749c99b2e237c01d4411811605f41c28373071a053c32991c320d6021c43982f30602604c4e4858d08565e8422389ab24161a8405f89e30e56308c72c8411082a0afca5c8bc91329308e5598abb0bbe2ab24e4c17d1392308c0454c59861a2d82618d3031b392f3e2b78cdd09fe14d421d417d811605f490b8301255e30c43a98bcf0b96278c8db907121d20a2c61e8301041209240618279051221cc2148f9a954b2a947ff4c31811605f490b8301255e082412480c32fca2f3ca9b4c2f96a625da5e7c65d02fb2f3c0be8ccc97eb547c27f843a979f0a2c4e495e1187a022c18089c92bc20c1c4f1c9e31a150a06140844b10e5194e04583010ca5272604583010b9605f6045840302fa2fd2425ccd3082d20e6425883892e741c420f4873a86625ca369c5450a9627222c9cefb0b25153e36f8c5d0a963162183c4030a9e) (q (ReplayFast.packedGroup 6 0x3a32187d01709324022023c30f008e123c24c900e861f401c70084932009068e24c84931fa5022e0168464801f022c0078aa101560b247c040abaab23dfa007c08b001e02acaa99103058650c4a1485c8815702ac187808b001e42ac1c6838705860dd41d4841703da49f40d18934875308d4aac430f8116003c09f814920de021406480c706ce107c20b8749058e470c83584008117003c04583a90e9e1bdc18786950b8a08f4881921d0fd242ac8538387101e079a3f4c00f01160ea4187874f0dee1a542e28149302e4874881823d0e9e470c83583850046203c0f487e90c11203e10690eb2a82497234ad581142e4f6a187c00f0d2a203c881823d071a0c3ca35480f801e1a5488196e5001e05241d48695302e48748818f65047a41ac011926903d2083492e972b26911a5600783a90e9e1bdc04585c5029a4f6ca188295278253cc8ca84730e561a5411c91292416535a34ac74f029a1cac9ed97f12dce3e021d4c08b001e02ac11e8f650eaa440c37b85c9029a4f6c0f697f12096285c93440ab8b860c042e5408b811626ac055862924a102ae007808b2aa602ac3a787270e0e0e1c0a689cd0e0a49ac82a89ab2bc20ea41628f810832077434a95f919da37342ec86f59f3625da34ac08b0e9e1c9c4d583a9058a3e043838387001e1064a6081e3047249ac43f900d0506554c055814d139a1b4c2b786a1199e419c186919f180d09ce7878f051b45095eac0814d13e1087e2b782728117022c1d4800f2aa6087c12b862b089236e4bdb42578752003c055821f0cc630ec12b44619792282212bc87f13b6323a10fc00f0156554c4f1808b2fe20ea42b786d32f3e189c315908508c2470c1c6816f0852191c12b89c1039e100c6e184111c423c3c01c821f1eae553420a8e8d28160c1212bc08b2fe2003cbcf8461085202ac8e1908502de0e349e89553075215bc4f181cf08062f24aa6841505960adc817831f0d2a370c1828257145206cc6be46d39a3e117a182cdef1fb6124c7ec42579c42095c7df42738d2a2702045c08b2ef6022c0078e39213249dc30882730e520a2c3164273811645cc045800f1c72426493b801b005e5b0c1829095278e1b4c14586472b5a38b45608fed24d20afc6fe8fff1ee63ebc73e8f8f05fa09ca369c00f060a5b0c84a8dde8d2b309c5ae86492c9911f6178826c860b003caa9808b075215bc34d828b1c59022e007808b015704fc4fa408b8752022c055800f2d861d546ef8c168157198c0078c3b10fe5ee430b98132d861d549e387490ade288c18282bd050602ac0048ced29722db2055c72909ae103428c80ab16bd0c163aa856f0e520e14835870d060a146421d80ab0a6a15da182ca230ade00b426a9555099e0fec95c408b801e554c007808b2d861bdca07872b20820ea43318c3b213230f4bdc919f0cc6185c66e8bcf0a6a14dc382870d26460e12045c00f2aa60ea42b7800f2d861bdca07872b0cc630ec43f97b901160b14141841f08321a8411c830516a6267a182c617005e419c23e830481170ea4331800f10fe5ee430b802f20d630f45a990670c761904165835d28aa022a324cc4d1812152461b43a9801e1d4c37b83a90cba19221d4c3a90ea6003c32a8695029a480436985908d2b19541d48753236e117a1d4c3a90ea6003c37b93db28ee1712324c753248e003c2e497dd0b950ea63a99247001e554c39593050dea002420c8695075219249358dcc87531a543a9800f2aa61cac37a8419248e4c1400483a921560e1c383864b1e1212121d4c69520ce1d4c00793db0dee554c4e6872b0dea107c11486970df20ea48cf8e788d2b1be434a865d1d1d1bde11a813f17551b4e2be805b236e118a358d4f510f5194ea4494988c7b26fc4d985491371022e34586a0808f380c2458e06801f022c180800f094a030c1b380ff07a65f947c085cb0b2204ec0238555805e0dcc9eb404781160c0400784a5018e0d9c07f841f01861d2420b8079019221cc02384010a5f0b1c835404781160c0400784a506ce03fc06197e507a63e042e5858f0896164490b836f24b2198a007c0471b92003a278d2930d121ca488b95d688e75fc404b842b10e50ac69a283d7050304741d0417d8d221462007c04701160c0414097f102fa571c239800f1162470c1c2906b071a604c43f870d0e0e0dcc03797a110e6399c331920b09e25aec394852f0596575c20f962f0562365a297c6632b8e0afca2a86452e1a1b1437b860313c6158c5e4840f29722e0a278c69306ba47bc0c0c63d0595003e0458047050205f423983010516317443f97e50b220a04bf882830116011c0be847306020a2c62e887f13b602fc13c8873085210ac01697e50cc6604c16282bd2b8e0e0cbfb863723de1a2c39495d724da107c10490890bba003c1e992830a3a30f41d68180801f15bc4f180c10aaa003c68d4473ab8e0c042e5858d2db61d5482583d3071a42ac28a90a7245e546ca7c8279058a4ebc331979508324424182417d8502022c0be838d0b1a26aa0bec2812fe21964045804729aa53cca8d916f2fca4654733864f28021d3c180840305060af4162817d017e3e0420c981309e21c9c82a8707070e494432983d3060a147499e910929ea0eb41e2867303022d644dd800f1b8e11cc0ae8da7183637e2239cd9d08e636920c0c1810a5d) (ReplayFast.packedGroup 6 0x32406380cb05da05ac61b8563029e02fc83582ed009a4ac462c824b08f22f2476d84cf0c9e1c9c3948f96899f278c72c8c2288f341ac2b7804d07f24ac462c85cb0b1a193c36c84851b9e3b6c36f8a7517d90c061c2838d06e64ac462c8563094a0e141c6906b06e64ac462c870b009a092c8b68bc90b9616344bb864f0e4a1cac348856f11be0ae62428e97060d01a62b788de809b0ae43a4961b0572003c43f804d0602301c0344301a43a0f941f3855d118101a6026800f10fe01a41458279182a1ac203ec6c90e7d01a603e82b914da21fc02683d32fbe1d241c683850e0e1c2c1b98d351d4601a456083e507ce5f241b1860880fb0ae4536800f10fe01341e98661005e00b400d8c1502a60e341c3870d0e0e1c2cbd38d351d4630ec1f283e708f25abc535843b058e25bc2598b8a809b0ae43a4800f00fa020c37b807d0572013418092a510fe5eac007865b0e9242cc04188a7142e0a0c05b8c090882133c3838717070e312c06e855898971d24a448c4b0831133e69a8ea307ca0f9cbe484cf0a253026007808305721d24859865b254a5eac50b828316cd285e15c8749001e0e14604870d0e0e1c2c1ae8ea308f2285c5b3407d90fe003c330807d04f20a2c1448c5d10e6323a62ec2b900fa0a0c453828b001e198432f87490e561a84afb8ca88ab3036c267855898971d24a448ee70e7d31169f1843a914f21fc15c8749114e4a9402690b32f5630ec3839253070a31740178c449877186c0178ea318761b2426e95c098774e6469a8ea32112312a453c07d050609e443f82b91876229cbdc8cbf29665d1a65fc7491666446c622c73721123114a4448a798761c1c1c382b90e2e1c0c03e828905160a0c13c8749001e19845368cbf0b8e054c016811722361cdc84492810d164d044538a592c0a279265fc07d05120a2c13c800f10fe19844398c591953338c65d85df19a931763a4911a98b313849054c4b8d92311626e8b28987701f4145800f0cc2323c03e800f10fe09e414488732fca110c30d870f0706165261bc70b16c650ca603c5bd2d8d2d66afb92cd00612d0e32d8c8e8ab311042ac499986e20efc1e082e924e226640d343018cbe003a15cc2b906022eac00744f185da3e5a15cc2b909e20e34855800f0cc248bc13c887f182a323a15cc4f1180e605c2788b59180e0e0c3aa800f186e30ec5a19057004a0ae41f083df0aba180a61dc4f1180e003c330828b04f2251c60a4c37980e0a2c278800f0cc216bc6474c318a721a2a15cc41905720e8260dc5610d4239325acc4f1180e09e443f8b59182b003c22997e525a530268e1800f0ca2387a54eca9d061a057462d4c07a38613c48359149001e0e1438683732ff62eae32d86b18cc2323a278c00f0cbe003c358866100fa42acc0984f12f52171c1638b8b830e2762278c6b1070e13c453490ab001e01f41419099051209e4c0986610e1a17645d585c709660002278c6b12156604c00783870cc20dd403e828321320a24a1990a704f22e2cbd48651058a105caeb823909e20bcc0968c07057a0d1a603c0a50b8e0adca5c82c7179f061c4ca44f189e2138426b8bc38176535a5c5c6b12156604c1c3837500fa1c348538b8b058a105ca6385d91757158c163818697171ac403e8283001e0e1c33090ab21321c342e397bb0b291ac603e86b1029a2d66007866114f92baeba4841693cb0b1c26048878c363e0c83486d88d6327943588b43022e046c007866116b11ac644389e507ae215409d807d05120a0c13c82b105721ac2443c00f15d6198409d89e500fa0a241458279110e1c142c78443128e00c25b1c4d7237d221e443807c95d7003c2da858913ca01f457597c116b317644f84aeb95d60af41d04aeb83160b1420b48878706221c1f08aea910f221c0c583a49653186c34544f18c3613c2552c6a519ed13c63418689067e13c22acd3850ab2342c28949e593ca2a945944b47858e2f22594ca7d00f92a96330800e93cb21fc03e8279001e5f9409d97e90886163c4f2813b10fe01f413c97e9001e0e0c2da871d13e22a86b71843924151ac620b8f7d0d62334cb8282ee8d631ac420b4a6394c63c9c58e8c6a94fb0a2c6474a7b995233642ef8cbe94f332a46734a3988f610d45cb4a178882283e267843a93e34ddc4f849fd814a356203ec00f00fa5ea433080a50b8e35624edc0a50b8e02ec425ce59154d01f60078385071a470c43f884b00fa1c348d897bb097e163a425c00f070a1c1c33091c306e61c341c689db05961944b0f902f1096105caeb8d35062e5ea40ee81e30b8e029472c85d91df5276e00786610cb6276cbd48c8e93eb0c3463249db801e19844ed49dd8f1a27724f9c9e713fe177c4f949f1999633bc2ef8cde93cb194400749db871a003c32d89db029e323a4edc367070a1c2c383870d238621fc1c6800f236250ccbdd89db1d4611e4b62843a93b7003c32d89da93bb32ec68185e919a9276e65d8d030bca338a4e4d28d010a012c1c649c5862a0c74349959e92071a447cb428f812e0244186890284fb5edc13e828f2f6926fe41c8d07105926f67158ee89367135c8d049ab8122025c06180d12fe5267e32082ca910f0e8c15c841690f70dcc15b4401818e1002425d61f10960ada407c58d11bd1fa6bf8806e8d2b124c77643a9a1aa524c0b541b38366))) (q (ReplayFast.packedGroup 6 0x1ca45f483552ac60bd418d41d385761454929837325620a0c38683710e0e084402683750b1a05bc4db81d311be10c4905856314a2494c1b8804d06ea05bc26741d3a4a60a0c38683710e0e08441b5870b0ade074c34f8a0f17d1133e12584a587f229d472242bb81820aec70982bb0182133c390838d070e0b1c1448375009a0fe412582c5057a255c25289cd131912969fd816b018e02dc2524957849605bc5e44721ad1a0134390865d114f02941fc8fe516922d3a390c04d07f2092c8b68bc90eba1564327812d139a3d3c80d896512be1a9c4d64559814a357a267c2bb0b8912961fc824b0eba38a44ab42bb809a0304125855905760dc483590a7215a0a2c35c80c9094a1c8432e846085771564026824b07f2229c32e84cf071a0e1c14582890e1a0dd4a1996ed141202fc0b789e30575133e2ac88a70cba01341fc80c1049604ec0a784cf0f6602dc85e80c902d60bc45e4875d12ea258c4d189ff135e284416982191e69133e2ac86f9027601342ac88a70cba092c267828b141205bc5a344cf8ab2229c32e80c1070a256c38687071392040460f80c72f7e1e34267495b829e04a402683f904960e14386943318061974b768a0914c62f249fd878d1e9a2ee46688b7d17de1e8c52b48a78ab21c8632e85ca8b571c4c74185aa8e272ea45b08c5f0f462f422d5cf291d011566060804d0ab20dc483590a7215a09e4145828902764ac406c90350dee16acb76936a8b57482c48784d50d421cac39087568ab316ac16385ab04f20a244398559005a09e41449035009a092ca8c8bc9171d15662d58279051221cc016903505160134125895b0e264b4486e80bf0ab248ec73385d68e2701342d5828b04f20a244ad89b710e640d4060858d13721c0c38986630e421cac3508bf511be229cbbe84848e271c4c2e549b98b560e0c026828b04f20a244ad887307f2092c53a8e45121e270a4add51910e516ae02683f90182092c1c683851162053c386870706e6307c4ad8b8f186e272449a81030202031ca4291e10f1a26e459d89a51cb216a42d58b75167e2f6a61bd16d1791300e38697a10b1d2e3e2c78e671387482c2b1495b870a0304458895b1392031c0b589c294c7092c4d28b4914c5270e49a870d0e0e307c06391e1009a040408183732bde0fe4a4280c9056e17644dc89a513621b7c7178d071ba21cbc3528391171d26e65f686de92b70e141b988b12fd20e34026916d12b626de1fc824b167639144db89b90bca270a4adc38d070a16341b9895b0596283c15b80c901ba15dc24288de941f0e14385870d009a267c327843b11be1d5ca08856e92b70134386858d0e16074c46f95ef090a255606e978a83a715bc6278a0f2289030602680c124a60a0c28a86930e1a1c1c1b8821106d6074c8d898150522006c028831b063a0b741af85c522da30441258bc90eba0fe44aa848311be158c637856e92ab193c60180a5061f0c3c70448a78a26252c46f436b8506192c1b041d38182494c1b8870d06e614540a7887329960a0c3838211009a0dd412581d302de5d9a108c9c9126a040406489c483a70304349804d0e561c943ab40c18182197445340c184220a240e98927070e256c0a9811b022e538401690570d2209e4026824b0b8a229c327836b249a51d406380db144621fc85e928d090227345e480c086d7193c1448153005a0134125836b18762edcbb348a792b60134108828903a6249c1c3905702a6046c08b94e104960b1c453492786e250ccaf48c3683a7074c32e81d312b60844145828904f23084026856f124e193c60489cd12aa50cc0188483070e045c61d924d018e4a346cd4c3b939a0a2c1448279184201341fc8c1518472cec7f24c15858e2d4a4aac0bf049600b40a98387214e5a4c38682bb29961562493c95b0b890dae24089271296037413541d384220a2405f828b04f2256c610804d04961734052836b1812308ca198031070e045c60a8e7d1e8e3c940e98954982b02942e6824b182a493406380db27da4a346204c1587f23052611c24b005a186c0a990a72d26285c15d84e10ac530561638bc9058a0af44c6436b92b6305c026824b04220a2c4ad8289017e09e4610856f18120dac2e686630c2a5e14163863f16a50dae05285cd214e5a4c15d875d06d50aee1c387070e1a429c86e89c905860aec0648c7d297254547388a76981339ac0b74b4ba97231f45a54c07888e367c3954b8b9baa36b2536c72f0ffd285e34693eb0d05256e1088279051221cc30d802d206a013450b83710e1e256c4e480c72e0a1bda4adc02d2e0a256a4c6cc7d297226324adc02d02de092c4ad8a6b805a05bc4534a1785120a2c02682c7299600b40b7824b142e4b4486e80bf0ab1285e016816f0c36092c1c18c590e1e229c4adc5630e462f22453c5cb2ecd21fe06c80c706d91bde0e3924c8d734fec8bd83c08ab31d741fc824b039611e6714895a84230844c0a95ad071a46c4025804d20d60fe4125916d0b8a27345e4875d13ee3d3a1b5c56f187a17340528411202d0c061b6954884230e141c682112f4256b2108c385071a04648358373256231640e5814f0e161c1c386804d06021a34b5d84dd09ae45b4108836b08f2032435c84a50d0a3a541654479817e0bb432e85cb099d0c061c2838d023241ac1b992b118b2053c38587070602) (q (ReplayFast.packedGroup 6 0xc163a687270e0a0dc4a3a90a70d722154958858f2dda10a426789bb114e0b549a590d30db20c12267cbc905aa434c30143059342330418290031bfa3ffc5e28ff6865301bc1b890a720d60a2400e80d30b62054c08b9253078a420c3a687232842074e33b872a81a701bc1b890a70d7241ac144828b009a034c0e981531b963c0c08b924d0782036c1048bc908fe503c20989c083a7034c037837124a6007402681d30ea2491c856934b276d074e037906b05162824037906b0512215413c903501a6429c95896ed05160dc4929804d027600742c78e2708e61ae45e482d5269642b486986630c7247bc394860281a71724037906b05162824037801d06e241ac144827924a601340698751248e420c33a86f90c11034e0268329280a471c0378371214e1ae402680d3179a309c52087c116b9034e194806f003a0134a0290a70b1a04ec1b880d303a6237c1e2919d041a0ffc37b80dd25fe482a194c06f06e2429c35c906b051209e4929804d078219d47228329099d19d6853813b10aa4d2ca7a97052159133e5e68b5d079e3142194c06f06e20efc00e81d3a14e163409d885520d609e4958828906e2494c02680d311be17ec8ce81d30dee482c26d970509fe23942b941d381b2540c8b290ac81a7429c42a906b04f24ac41b8888322f901be00e804d07f201bc00a80250186033412381d302a6034c2d888a681a70074037804d019a030c12380d101a638fc394979281a7013403780c3019e009c069828b0c8e195418040d380de01341fc80cd0186091c26781d280df01341fc801d00de034c194828310f60ea2194c0d3003a19d41c3870706521d9e3a68726865319d41c380d300de01341fc95f3030e0ca2187cc3d07f205bca078187061d19d6069806f009a0fe433a86590516605432a86472b5a04b45cd8d05281e406a33ac06f1b96583402680d3003a3c0c33a874d0c9e197443d8727090644dc38187670a82229c16a934b05da1b64a968889108e588ca0c8c13168a3232423c75d1676104ca0c85a917a51d9e6e584831e06366a33ac04d00de034c1fc83a9a81e2e6c7f2436ba02a3ed4333901a86531d74a078fe481a701bc026801d01a6494c141851505221c3438391b1302a006c028832905aa4d2c2fe85ff23b6271439590410bb20d7c3b384eb191e193c241847907f229d402343298a2a0a0c8d8801b302a494c386829106d601341fc801d0b921d34327916d0906410460888df233a540c34997bf0bb229d47228a051405034e037804d07f2007406982d5269617f4194838d04f20a2c14483a90b92193c32e84850db22354610867507f229d44de884691ab41641c64675967620e44da8e2b1df90ea610383a88653034c03783290cb2297cb06804d269600742ff864f056e19642fe90e30cea1ff48b2851320a64cec16582890e465e1233ac01d0bfe193c2fe872b0cba013432c82d5090a237cb06934b056e438c82986a105960a2439181532f0a54b433a8479861a2da2069c04d07f2007446a838d070e09e4145828906ea00c4194816f0c9e43743ae88fd12ae034c011850f08f1255e0b790dd0eba1d34385870d07f223f40118bf50c1123f64a0889691ab0ca432e832922da196402683f911aa2cec72289ba91ab0074194874d11aa4594327916d0cb201bc02683f911e63914423c9d513c2211c50348f38cb2013453a48d5865219648b6804d07f229d472288d500a2225a46ac0bf112f271c6914721973612966828fe686531724037c04d003a0ca492982830a2a0c24386870706e6053c95884a51806163cb76806f10f630f43318721212e0b548a589c523720fe453a88f290f71d3454947218652129428a92532fb22f246018a08894b0ca428a812924a60dd4386804d003a16c4528858d094a0b542fe94c70bfe1764820872b2a9a1a4c2738a09061a1c4e3898a44894b01342d8851522da2944252432986525afc194801d009a04ec0a7887b0b1e1c8444b846326d64654217842b11aa0b549a582ed11fa4e341fc8c3d14122e6c7f285a9195a3f8247ed0310d121ca4ac148f3934223c680b8e090926404246ac01d065204ec43d858f112e5f645e48a09114f1d343034897af4242da43dc70d2fc51c8622389d68653007402685b106520e341c3828b06ea05bc1fc8b9b137a2822194c01d0b6201341fc813b029e16242c6916d0e424d2c2fe94c721c617fc2ec889705e22e6c19492df0516191c829838510f60b2a194cc3d008e419c194851314122a746334897809a0fe4395934b22de491c3479053187a225c13c83830e1e1c7460e8b9b008d225e61e82cb0cc6190446f4721803a16c4390875125be133e02684ce8e4300742c68589029e04ec390828b2b5a2cc4323920d0c5a0e14394943311221824a8197bf0f192246304888faa3e3112441c63f0e391c86026801d0b62133e8b684a5894a282218dc48f1e810306a81857301ba0bb43df401d809a092c06080c310aa5ab44e481d3003a0aee95d824b0576391446a88f311e223f215dc891112e178444741d3a576024404990dd0eba38a444140c1809a030415d925305061454383837306e2074c8d880510636229c39398110e52602a187c75d061d0c6e2e281d38576494c141870d06e21c1c10883730a2a0304026824b029e4ac40e98c032dda4dac535864f0e4e) (ReplayFast.packedGroup 6 0x23f4026866120d64f9442a96f906e20b1c4f5917d0e46121406580db2cf527ae850856f13ab117c7d8499982120db24afc4e1087523f600e80d527ca428464748858c9e221246dcc871942152462a48858ca2035442a801d2df24f94952802d005e41ac850837108be15bc2e18c17058e30745a945ab858e11164cc82092fa1035600e92a5009a16ac92982830a2a1c3438594dd01aa195432384450d3a221471c86590716275cbd5842b085240bc46a8c0f12be032c06d930b2bea0c748d382c911fa01345cd83f9182e236c78e8ef72192174463f847118d9236e46d8b650bd22dba47ec5c32cf52356952828307161a744eb925306e61c1c386965f1425035600e85ab050653749298373254a275450280d511aa23f20edc1af03b5035600e85ab0506275450292530cc20dcc28a92a513d6283c549872913ae0bd406480d901ba57d406a4a0f809a00742d5828329ba14544ea865d140a19844f5864f0336304453a812d0ade117c1fc8a0719162a946464a079c16402c24c9018940b16fc43d49eb803a4a942d582830d26275c929870b29ba275471f97ab0c9e0b7432e845f0ade27744f5868309c210c4617878f219927ae385870d0cfe474436c49dd8d264c6a4ebd565062d275600e85ab050626e6a6e8c8e936f1e3cafe49b58eae1caa4afcc0f01b65efc2ee45ab8b56197432a895e8b5700742d5804d07f226d44dc89d50cb226da4eac01d0b5626d44dc895b009a323c2df887b289e271e1fc89c394ea23ca4dcc95b254a302c96b86392f5609e430d87c0936b007402683f9254a26d432c828b071a0e14099870d0e0e1c2c1b98675136f2e6c3238304936b00742d5895b009a0fe453a895f0b7e21ec33082c708be357c6088d15093635724afc01d0b56323c4adc5b32d811e965d98b4d079a0f3c59e46b3835e292a2d5c5ab0f4a1964359804d14ea0fe44ad944f11e5256e2d587a50cb21acc0268a7507f20e143868707183e23ce6a38a491915225e0968839105a3dec7db82fd1d0d1ace3d2801d112e1acc31c865d108d23963818a168c730e341c281430e1a1c1c3858638912f19843d2474b982a3042359c8f30f4a19642d5845f003a013435988e504f20a24a6c80d108fe4b3432e88968d671e9447986590b56117c026802f0c361d2c359864f0572225c4abc4e10b0210ea44bc56f07f2225c4bb46b380361e9432c85ab003a0e1438686b311fb27ac64848f391e61e92472c38d070a04cc0a1870b06e600c43278dd28e971d2c92347a58b5629f43d248d596b257dc01294d89107220c7da4897858e011a441ca491939211e144827918161a443e0861b258253623e0c691237e3e4c34147a58b562d0c2d58df1070a0dcc38587070e1a00741c68143026616ac02683f91736323c33a8ca105e6305c3d28647196e3274682812d29b23edc45d82d311f51e962b780bf205a3de47428fb305fa2a9a359c5d7012e1384bd54677a05a192233ad5ad0d1e399cb5d463998161a44b5d45ab809a0fe400e814729ba0e1c13c870d06ea1e945cd85ab2fd227c496894cb0bae136c68b45abab0e390a2c9d2c729965fa22baca7d20d51296be38fe480df085c10a8bee803b01bc5d5801c888703640638300857740d4bfd406f857600742d796bf00de0a24145828304f2013432886610cbe0b1c2d783832fb21c742218bc9094a225481a44a58b5e163c257860488a71c246e9903488870b5422184530186033412344438b5e163c384903527e6374c0668c1b09810aee00e865f05750ca68b786b3172d0aee03782c7065201bc144828b050609e400e804d094a0e1c09d82bb10aa4ac481a96ed0886492c37b80d9018e036c856857522de2794387847b0cc21c7215dc13b04960fe415d92b1206a5bb44a0816f17921d7444b44a586e20e0c15d97bb0b250ca619483870b1a162409d804d003a16d43ab806f04f2129442a872b25622154144828b0506013432884b90e3a1c3c487916f0d4242b428980c9016d129600e85b500de01341fc828b1736034a194c06f009a00741ba816f070616d4125828b097e4374504406f803a01341c2870d06e601bc25283292ff60334abb8fc08a5f12dc2c744cf93fe08644d744a5870a0dcc386801d009a0ca496997fb018603340678247244e194425b8300865300741c2806f071a0ca433084b7249627c2194c04d049641ac15d97bb249630dc2b142bb87f24b1c15d406f803a16bc2da865b00de197c026906b07f21d5c395869317361944182c12d094901be00e84bf00dd034e12589f71a7901be00e85b5070a034c063806e81a7007432f8385003a16d402683730ca20c0406c806fa3c2277200ec01d00de02ac4e481030c0a01bc4e4807901a60b1c6e240d380de14bc03789c9126a032408080d324a60a0c38687071389034e03780d3058e0e12069c06f1392007408180ab231e01bcb41806f139203243868103009a501449a87072a2a030c03c943306ea0dcc06397bf003a53942d8810101560e0c0698de70c8e521439040d38192545406985b11411034e065858d060a04a4a0285b10192034c21885d70c121ca48d78b9b1fc62fb42d58a60860b22cc30440d38b1a16c4a028b9b1ed65d42037c01d009a01bc1b8906b214e09e4145828901a61d3432783290cba0b141828153022e49341e082090c0d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfe42b786431a0a404c80c900b0916192251cc01b005a00a40178081003a013430d8a3914a31a0c594869305da032406c80bb2e0a09f61fd827c948b190c32286d30e0e49542e54a398c36221c327842b0ab210dc017801d0cc228e452282c7070a50a454987071392084439480c909e129162b7801d27b6366a51cc8870cc210ac00e93db147200741639732947310ac2ac88870cc215bc00e93db009a0fe453a8a17808e3042443c4e113e1190e2b793db0c8e30f432193230c8a50a416085cd16a5190e38383850b86190a040c01d009a02043e0d7b90cfb55fc9d54361850655bc1b04081810219f4330853d0c9e121233ec01d010210cc21885d713e1156614595ac8863025c21897b881030204443867d010200742ac87c10c9e04b23e0c659142e5fc412b842f0cc21192217c02f005a10bc22087c10506606c1a896a6942f1a44a3f91e3140b5ee430d89dbabd22d8a2acc04d07f219f400e8081039e1d5c82091650e5645cc822812d290a520c5cd8a0f0ab2095c28785091942276c0ba9255027e50a41ba92cb29ae5ee4a138c3d058e338c2a58fb31fa23a1470382fb0a55276e00e867d009a4eac12797b903d200b421689b58bae0fea2acc01d0ab2495409f870d0e164b2c21d97b88ab300749ed85c70ab119f6040867d110f1a5c375872a8cfb007402680972f72135c26a802d025a5214a41867d0c9e01344da467d87f6141c13ec1e928b2535a040c27d0cba09f432c8081003a19f49529255027e1c3438588630cc2117c21d92cb294919f613e86610cf920265dd8bf107962dfa33ec27d0cb2020400e864f025a19f49298283065250c422f467d84fa193c35e86590102007440497f108be53cc959814d1b024f4c33e81ec901309f432c864f0d7a27242b7801d27b612dc6cd46bd8192032c36c467d8bae518225bd3db0b891116096916f0cfa19bc067888686531c34385844484fb202400e827d065212da321c56f03831b4c0e044b7a4aa50a41ba813f058e5d4a194c01d04fa4954385870d01020ca432884b3025a111621d8dd32f710ca600e827d28520b1c0268757027e55bcbd186630c86117ca8d90a50e5649c4350819f0d8a1b1c96e427d8652494c141837304fa2a3c35e83618cbe0d8213ec32924a61c2c383870d0506276c040801d088a084425b82c90ca210ec096957904f9111602687571a3e029422283f90ade23c41e84329809a00744ed83f906522812509c61b142d0ca668f865f0dda1954052845f187a2d4c0e089c9071a0e1406480c7026e1c34383951502d60ca2507c33906d92816502865b13b6007468f8c8e940b013400e89db1a3e0204052856f07a2281416389c9071a0e1406180c900f2521409b870d0e0e1c2c1b997b905da19d470a843a940b01341fc88f1973623c24edc01d0b965ea42e3408193b6020400e956f0cba04fc04b97b9003600b429d864f0db204b406484e11785276e00e80812f46025cbdc842b0def4f6c64746438ade30f431fc2c711bd020631f86610102007404b97b9005e4dec54782830a76190c096904f0d262fa2321c64f0c7f020400e80972f7200bc9bd8a8f24a61c1c2158e3905064f6c21b863f0b9a08441348c3c8c7f01343ab84458e561a4c328812c81ab03545ba41c193ca305461e4081803a025cbdc802f088a14ec0e0863f0cc20204376976d0ca21b62040c01d012e5ee400d842b27b6279426080810592276a31fc01d012e5ee400d81c10fca00bc222842b27b601341fc89cd07a20ca619486ed0add111633f82f287a30fe46114329809a2d4c49a80ab05920b041638c7d2972396453b41c1803a025cbdc842b27b65a1c2e240d596060f4459f8b98803b035442a801d2df218fc2229741009a070420690ad01b2283a0e0c0d510aa0074b7c81c1086618fc2eb804d003a0354ba088552df207049528371005a45f4321853d08661bdc06c90ad0db2197419441c18c7e035442a801d2df200b41b8804d03822812442c8851946326464f4885992a324a2d5c5ab0922127470d45ab9c46125481441c1809a007406a837110aa5be431f81c1088a1ff4853974101b2036c85e90ad0d22103430d8519181e10b431b41c18c7e035442a801d2df200bc8359741254a013450780d9038222142d590ac941f00b41b88a05aada1bda442c0d5003a18fc22288552df24284ba0804d01b242b430d88850e0a10ec22087230b8523f653d8a78910b035442a801d2df25d04222863f21424a9401783710382429c85e912f0a2623f4330888491fb170c32e8a22910b4f84643463f888a035442a801d2df200b4ba08371254a013460584d5215a036437b444581aa215400e96f906e218fc3308a0f003a221431f85bd0cc2020c06a906b27ca2154b7c974106e223f432f871d225e130422290830d4249c49874445803a4a9406a906b110a18fc33088fd0e3a16f404188552df200b4ba08371009a5bdc22286f691fb194431fc88511fa03541b88855003a5be48be8433005a013431f8a050e3a1d34a8f84852b164cf437b4a058b7e1c7247ec01d11fa197406a93e5214241ac16386f9140923f600e80d527ca428422f888520d62154b7c82c711fa1d342df87270e0a1c0c21d8c1116a6540c29990d322c12216442865d11f9283e2198a38940b117c4f5c8df182d221600e80d5110a) (ReplayFast.packedGroup 6 0xca2055c0ab176e1822194c61b0cc21a4422f874d058a0b1c15e832908761c1439383d11376011ca8183fb0c810f4672281e30bfa011c23c432980521d3448784dd0ce219e439183472406181a0e0c01d02f60e1c0a68a7d070905ee040801d03820074060870b1ba65ee400d83730e1a02041e8828305160e0c220892709c205ec330964b0572117c194417b803a03043858dd32f72006c1e8844109c20dd4145838302de01341fc86c514ea3ac42568a0902f63ba2256c0c1003a0e0c14582c7057a12b40c394b9132512b625684b306511b5e40887a88d8b030466683d1803a03043858dd32f72006c1ba837301020134a1883d114a619643a6887b0cc2249c15c845f0652138453a86c50da202ac30446c58cc2117c529801b07f2110c1fd8a170c8317f4bc443d1803a50c41ba80c10e16374cbdc801b06e61c1c386804d07f2190432d95ad0d1e19d4a0785c904b610ac3418c0f04220f4429b88f08c830074300d431191d1186507830106860b2a220c38305060ffe1ba94d7124e4f4c1d4c0bb018e0fea060c04d003a02040608371214e08ac9e0864f0c8e49548b6906b0ca20b1c2e48460861f110434884d70ac2144212bc1cf078207846f98f3d1dd2544473940c1803a03041c3814d24a60e143239255181201341fc864f0ca20b1c15e940f0b9252e41fc8b9b094a2652060c70d003a020402686470c9e194461e81c101825ee400a80c3019e0344ac0947d139211fc2e4846516a615cc96b96770dae095a0e0c13f285208dca0640c180361944327864706ea0dcc3858707009a0fe400e816f038210c421486410c764f6ca0785c929720ffc616840d16520ea4349929307060b1c06480c1061d0ffe1fc8b9b171a2e44b518b9287530dcc3858707185a2ca434982ed28aa03244e4899e83830dd40b7801b0052194432786470e161c1c02683f9010200741d48515071a0b1c15e932307fe52140e09107281e1724a5c8bce83831a8405d872b03da17fc30081c087ff0dd400d8029187a1c3436286c7124e480cc0181ed248602ec46f80c7085626d21d4c01d0ca2193c026814d07f217241d442698f7e237a040c01d010221541b897b924a6002430d826907fe1a34341890f0c96197438e46d3837e160427085dc8c932ca493781e887ff020400e837124a6002442a97b904d21034853925520d60a2c9e0804d058a0b1c15e83ff0cc2193c22f856f0b8a273432484b7090a1f2461744b781ba4c521ffc08120d60af416382c5003a0dc4929800910aa5ee4134840d214e04dc144828b04f249549e0804d096e198c2e380a50e3a44bc8be84c12eda1924a0293e707fd192635c83c103ba2f244c644b78ca2307422f856f086b17345a98c1684d309a43308269010200741b8925300120dc4026865f0ca21d5c1b5827dae160efa134c01d010209a432e837124a600248538855009a193c35e836b078232c413e81e10a6e22d4afc436ba3260d1498a427d803a02049e082690cba15bc835828b08be193c35e82bd058e0b1442a8371214e495435c804d078232c40ee853d11be12dc4e68b4a84d30074040837124aa4f042e6925320d60a2c42a97b9009a0b1c13486eb2da109a633187570c7618dcafc842d04d2305a040c01d009a02043e04257812a0fe44a688bb11f6254c4a88b9b24c902061b5801d0cba1954040827d04ae323a13ec36b003a195432e86f6810300741b58361009a020432f827d086a195432e8c3d0c960fe437b842908be50c437c82c70956340c67a86ab19f512ae80990190926382a13ec01b005a00bc206868d14263e0c270827c86c3192c1b0427d85da032406c80bb04f910d6026865d17350dae21a801d005e0204206847b2bd201341fc84ab06d6095c22488f286d700749ed8bab06d5133664e908117610dae00e93db095610d40178081081a11ecaf4836b009a0fe4324865911e512ae0268b9b0cb229d223dc28330110dae323801d0c9e0dac21486f686d7013400e8081086a10343278b9b0c8e194461e875707f211ec12b842b0e56410428495e919424f1c2e1836b202e152c674447b8c9e185c00d8029005e11ec21d8f0113e111ee327843989aa27c221ac01d087210a49ed84350862020402683f908f6133433084ab0da62e6c68288db2031133600e8081087210c421493db08f601341fc8433005e271c3248a390f4a10c4ab7828324a61c1c10885150cb215bc9ed85c515261ca4c0681e10bba13345038c8919221aa46464a39803a020421c843108524f6c23d89c7005e0bcc02683f9003a0204324865927b6270a4e3c435005e1a0c34982b888f701341fc847b0c9e191c2b793c70b8630f45cd8fa5202d1b4e00d802d005200bc52846438e0a1c0c21d4439809a28e404083f9087219843288720887328e4040801d0c86192432c843908be1b4c0a687250a2a2d9a21cc43913a6494c4e349d38e1a274a4e3c01d010228e4321864927b61964026802f05e6271a324c04d07f22e6c3318d05052a5e8c2e68a5e8c87193c30b86430c8e117c52282bd286110e621c86610ade020421c864f003a10ac9ed8437147201341fc864924a60a0cab78707042227342e28b53167620e480d46498872196451c802f05e6007421593db009a271a21cc42b087200740408a390c92196c37b4a5f814a406a324c04d1736)) (q (ReplayFast.packedGroup 6 0x20cbd780c71bd122762268662913715ec00e87170c2a5b8c1b983750b25225e46b97030af660bc2d786629127056c8ed95032945221634887170d862214adb488f8e8a1ad439c488dae06486ca89981c910b5574a404883a66e5c1243dc69122e9215e30d87170d8645f415e9298904321540a792b10d22301a404c21b042a295a3e4c80916822d423e0cce30f822fda3e2ca8712ea0e4c55647c194122e0c5df839319751efe22693da8f5333ec6328cf51a063e8c66a478b956a49ca390cc490d56310a37bc94b24151bae9b986192bf51b4e8b796e280df26bc0378a368d8b1e2c7a884991ea9186606c82ef2b1917e610d85f884db183c1368de6855b18641564679a88e037a23dc58d08f5199e4a591830d050c1e51a83068c93037415b45e39c5e05e46b543298652031428b80f90c1115a68ce84ff0bad147ea818fc08a0f284450a86a71431133e267896289bb0ffc02a94d6895b02ac2eb41b3836635f2255c78d12351296ac8851688f7372c7814479809e0212222c2072c8d11060a782ba82f718740bd4431a8ae0db21e8c14f29a10ea6a8f976b09090dae4f0847114050d1e22e9822865310ac111976b09d50c6e4a28388861f1854b3492930d110c266328a5d19fe2afc5fb8a09042a0d2caf54305977e0b4c55f4301aeba496a13ed3210a31095e3d98bb70a3508ae5108b3b01aa35bc4d8417ba2de111404a8f8281574d54c008d16810305cc0cf4047acc619d403d82ca803b00740408047206202ac1848ce502f615a48c7417ba0620c243a88ce51b164f0432e86f92e3902ae04080470ffa011c32f80aa818345f483493f28157020400e80472062030414582831b163024a278289009a05ec32e83f9173602ac0a693db11c64f4cba781ab137a268c5088a1912ea23a4506417b8c96011a089c3a929ad030602683f9003a020402390311b161d441c294310e1a1c1c18492df0cba307c5cd865f01571724a078882808f020400e80c1008e21541b8906b214e5ee492980ab0cc21c74487912f0226420c0f0817b0ac2144a0bdc01d008e429c1b8925320d6044c84181e1009a030492a828b010202ac3308a0910aa5ee438e912f121e1ae411586a1058e2f248ce89f48227011c1b8801d10aa5ee404080ab0cc2030438e912f121e45f4026906b214e08ac144828b24aa494c369830f02f60f041df81b705d2157450489e5097e1ae40898e4482f750141b580bb0c91044e1e483c103c20c34681940716ed02ae060804706e241ac13c90a7003a495435c804d010208ac1459253278202ac85696250192272408989e113da17a45054113825a22143ff40ab808e0dc4853801d24aa1ae40268081045617c40bd81130e9a45940558257280a12dc2b9860882f7007402390a720d603041b8827928ea495435c804d010208ac14593c107920f040f081130e9a459413e80ab058a0c040bd951f0c1105ee22f89bb1352309444d840502f636b47a0829d1c910c06040801d008e0dc492a90a70e9a02ac35c804d04562f249e0906b0516117c13c813705120b143918c19060229b45d743018ffe1cbc5fc81c1080a30920e0cdad06363cfa0bdc9431d9d044e023906b051603043314047818201341fc817b025a011c3308720808f007404081132f72009c00a80911ed24aec95e958101a2030c0bd804d07f2030424089c90382196401184650f4a0c0423d9185008e0a3a180c6a10bc6224c2fe84a483832e6c1fc8304822701340bd81130cc22e6c1fc80c10609044e0bd8081038219643a681130b021cac180851511390c060bd81c10cb2044c00e813f029a16041a39447005e0c04929828308f61c1c22f821106510d1e21885d68653160401489d309b6140c1658a2f03c21762180c04d018205ec0e0865901021d34089872b003a04fc0a687a5005a1604a2381730b9e108400d802f025a0fe42f882f30d4213b426a956b0bba12140f081dd06020b2436889c901c23f8c28f8fe1098e1fdc4108bed20c50c0624286590d4200a409685f1039e39141808385058a0af41a38cab0216037a180c4ed025a1c2c1c18301112e0ca47bc8f77092636fa194c4ab065237647028daf1c0e35cc196866701e61f12194c32901d6038c7254329807201cc3b4876b0fee1ddc42b80a3172a25aa089c1c101020074089813f0b7e2e9a089c08103821964017817b009a0fe40898515070e0bcc386964b13850c062848bf4822700740e08113009a0fe40bd865924a605343d2802f05e623ca089c081003a07043a680ab029a00b401780c102f604b402683f90706008c089847b2bd2110c1fd908b0602037424287a50652143c2848897110a12aa194c70b0e1a2fd44e980470a0e225a089c08103821d3400e80230e161c340a6802d02de19640bd804d0182117c4488a750d42223c0f181dd05ee117c02683f9039e5d442188ec51dd23c740898a82838303040bd812d009a0fe4390417b809a0fe40608081003a05ec1c29255070e09e41458289026e05340e080230e9a1984348816f08be1e9419497b920d2120404980970186374c446889313925a3c1e88726865300740bd8387029a02040e08661070a0a2c011869108be09e492980c10c360ae44ab804d07f200740bd8387029a02040e08661070a0a2c01180c104f2494c30d82b924aa1e94144813702de) (q (ReplayFast.packedGroup 6 0x13413487e3151a054c4e581a114121d1c1d78941070e1c1cb2d896f12a24374161928d0192031c1fb8a3d2b3a38ec51243af809a09a43a383890e0e25445594269951a068413492530e1a0dcc4a397fb0cc509a60a983af034306841488153034248bcb06953905e607441b787191c8e43941d3865b04d10dae64e8c8318aa2ec452584cd076909a614586590b92503c15f884a83a3372c274865922da263a0d0c747235a1954bbd86590e8e054c02681a1025204ec0a788e7241a196c85b870d0e0e5e84a1989511121068614586590e8e01341c48f9d06361c3438384e9068e307c4a8889482a709a41ba81d106d6054c220869300960dbc0b7804d08c2092c0d0844288c309a41b7836b07060dd40e881530096014422095a706be4b846e58a790e161c1c7a4804d0e8e45fc06d8487191e1984522803a8887171c5e489d8888309a41b5804d06de0e0c1b9837503a2054c025971f0886372c53c8707191e1d0c8bf436b83a20dac1c693cd14f910462ac9787085646821b5c2690a2a5c7c0e8836f0e0e01343a3838d14fa0a66330843e83a309a41ba83730e1a164c134836f06e61c1c02682990cba19843a18a7f03a20e0c0a7872b0d260c2404284610596472c7644309818e45fa0e8c04d053241542d8824b04d20dcc1b787070b461964330803b0cba58644b6965b06ea05bc28a8741071a0a244a082c721ba104446f843d08e6118c59486a306121b8412589ad03a22582184c85d10160dac24f429984d20dbc1b9804d053204a44738a3906121a4c8ba804d06de0dd40b78a7686130a64026826906de04a4473837314725c7ca9c8a1b0882198a14cc26906ea0dbc0b783730e0e1c3402685152e3e1d0414c8a772af60c2214cca6b2f0d09a61c3829904d20e14144968b1c1e176214cc26924a6013496382990c4254e409d814f0da626343888701112e092c53187c512c60e4c51b89fe8c4309a42bd94cb0712410c91d429984d2013432c828b0cb6195412d85592ef60e242c6916d11e6092c50b89e30ade087c81690271eae2a54037847112b909a6929838704d258346e586b514f22c7438c8c8f0cc241543a185c51c8e43941d382990076323438c8c530e721a8c310885d108218d46444b1d870e09a46e58a792c1a494c35a804d191e198482a87430e22171421fc951087d09a61c3813b029e42dc58e871913522634aa1888f004e025406180cd0182251c33082c10076546c1344b1d870e053c09d9253163a415438885890e1e45bc96d8908963b42dc1c39253070a09e44f2804d0252239c50d9539061211062208b1c86130c2401d4b1d8496298c3898962951b16c482a48958186033c1b68894931f27646418c9d131e31542628d2e94f743ec386870714f529fe15b961f3051295e1df93ff0c11293e4b189ae8f8b29fc3e28aba8e271c4c1258393146f202458e4a2b85aa54aca0b85d72faa531a1c9ca25149e28ac1c98a5693ff31845d48b610726316a4e5ca8d146e2f445d08be518562ff20e8c1d11e2d258e4ba89cb12c62f2c4ff4a638496298a4cec99d19751e8e52e8bf7170633543d18bbe815748ec13380aa94c334346348ac514c2336c6158bc6967f00c496d8ae2967b2f7c5f785df17c92c0e8168d66956b48ec055c0ab24152ace3a29329231d2ab682290cb0e7525468bf82090e79225606780d11152225447f88bb129a254436a8f32953b48eca58923e95271c0c3998682951f1a4c8ba4a398ab2196c51c94a095071a3c6474a6394c62a3253dc7472f36176253cc5590cb6525a53bc24b197627dc50492a3170529ae2258558942f2f1c50a8bff1722331c1c98cea8e830bb484486cb0e810ffe96583fe84db156432d826d292e4f442158a1691cf22a444a88fb11ce23fc3d1893a94c728dc5e8806f1639286e5468a8712ea29fc50d87a31565297e0e4820d0e7910be1aa82e114be0524a1a840d09ae10bc8f14a5fafc207b2529c2832cca5b7a31ec4110c79294604288de948b15cc46f49958d921b2c32a865b0d1e55a48d0902f148a031c03f81731329291606280df2e4215da4cac995034d0b5e7398e5b1c6a0b5c6b84a3988964ac2510c7470e1a1c1cb5d842b2f4e138c06d917e80fb01f42714a199cce285e17686cb1e551e2e05b80fb0f15284e38c9543211a54fa506c53b2e59282e30f91a4940f271c4ed428185020f024afcf0112bd28161f5958e94070abc4fa49dba2de276c01849f5a5fa1762472c14f02762632380c04d2e691ad634687450d6a239444787010e065154a5e49ed803a09e44f2c6b5111e1c0ca5e908922b52396447960511c92726b3880de8aab1bfc4e4802b0aa92726835868d0d6a27241c48143033604cc7c18e9527020bb24e4c7070e16423a4e3c0cd2d5a374c0b6947287a304ec0a78031225e0f424e1c2bd239d26a638c83f3055e0e8a4cfc2791e02532c89b461986de41ac13c86192f5a0abc9e24995a0a60b2a4c9d33b0bad263638c916f0e1e54fc15590348da74b1c369496b8e323c1a474c87b11d1255e966978e903b41ac42a836f1039252e32895c4928b59cc723983507e647ccb9649438b1a0ea421d4927a59a43ecbdc802f00365c12479d7a72dea5bec1c4870511e3476c2ec48eb8d864a9a474c04d0cfa2812471ce9511d5236e0a390f30cc5235e2db8147009a) (ReplayFast.packedGroup 6 0x11c00e977b018210442c98c8e8727011c00e85550e2a1964060836f08c20e4c13c8289259a3c044c98f0c88c3011c00e85550182576402684110b260b3413c828908c1164e00e857b258e532c97145558aaa114a2accc79192e11c460b45558182011c00e95d90dee1044a9c813b029e15542ac9807005e0bcc6328a5d157e32ec67a8305187a027c2388e608ab34b1c00e899f23851556023843faef600721d8c01d06de415c1d3426da2de0ec2060c26d0cc210fc023801d04da196438a865d08220dbc22f98432c6204cc947856f072609e42aa82c70182366a2aac393008e00741368411087e610c1b78715090f063c56b443f808e0074136871508220dbc09d8147239e0af41c9426d84da011c026839305160dac3d4426d882209b4023801d2bb201341c98279051210fc230d841057a04cc38a836f074e0e8c0c796ad211249acb19916f0e52243c3444453808e110e1a3801c887f011c00e977b191e09b6023801d06de10440a3814f027601344e3916f07621c5413682cd04f210c615d89f08823011c034426d808e09b4346865d245627c21d8d53f0e1e0aac2294393808e0b321b5ca891a0509b60238069029e013400e81470276271c8b7977b06de0b3413c845304da1c3a166d1c3003909b638a866281570aac15784f080d342ac00e40478156011c1369055033619844b686590076051c22f90390cba01a2136c26d0156011c0a382cd11aa323a166c0ab008e051c6f882cc868f5dec64742cd8156011c0a38b43059a02ac0238147278e170c650856f1606305a18dcb6d193a325c5eb8bb1099a328435283cb07610b36023826d0156051c0a182cd06de1c644d498371c8e121c18d865b010616f42ae8467098245f4bd5431baef6198a166c0ab008e051c5a1826d009a02ac0238147068e0daa136c26d24a61c1c44782cd13ba4152166c04d0156011c0a3826d0d26494c1b981330286576414189d7205e0b34647855914a6399c1a48f2b0d462f5c18d885b16da1f7ca12431b8dc63282136c26d0cb2198401d90550cba02ac81c961912da011c0a3845f0336237a136c0ab008e0c6c136871906de04cc0a3814312465bdc8e1426d8156011c0a38b430156011c09981470286323c145860f0ab229e49e8842d2cc619d4383826c868f1d1c44985d90e0a10fa18dc0ab008e051c0998143191e196c2ac841127a22862023d0ab008d0c262de88f883b7586446f4047808e145405581db245e0c2418d865d0cc240e43a1871112da00ec22f856f155a0e341638c8b191a32142a58a491b690c161828cfa863702ac02381db245e323c184d4ad15690b0e29d873883b7013428a81db245e323c33087430e2225b401d89510612297c05e843083b7011c0268515015652ec4e584870656076c1459233068e0c6a023d0ab008d054e4af8030808f0e4c82a80470cc200ec0a9845f0cba0b0cb0c84608863291c6448d6f18e10e4e0a98047191d0e262de8662858702ac81c8389008e0b0c3318083245208bc4f743898a2a5c7c4f68388858702ac81c80470a2a16f433189ed0aa9011e0a985150156013432c828b0cb6183c32a868f0ab248cc51093d1210a1c3438385c3008e10c416481050351054e055895b11ae14541c3971f015652ec0a9866283b731945df8a5d1706338c66a8abf013e076a0d0c7090c36118c2ca41538ab255a41a392328157054c0d080ab06de1c64c1b82c307064f340d08153015660dc1b7871905860e0c2e380a5009a5764a9c86350496298c4048d4087072a84c0342c382a602ac1b782c2815706840a9804d01560e4c32c865d0cc241543a18711087e17142bd9807241600bc9dc890f14fe0e0c39586a10422164c16543938156110c31085c7014a01341c982910f810e4e12595390c6a298c3e2839313fe202472846358496293a310c1530156068402684430af6601c017813b029e482c733858f0b96196c2d1d16d14ed164e7738738888702ac0d081532f4e4b34a9684431b964f5a221c04d1456528c3a382670f1a224c0ad81d1841a1bb48ad40ab8342013405586590cba198482a87430e2210fc2e2923b13f653ea055c04d015648bc3e040ab8342054c3a397a707120a2c0558c8e8343054c0d081d106de110c2c986590cba198482a896d14265864160803b101e17122c9c1d10e32054caec836f185206842c985c7014a13346a5459382a60744aec848708861c641b781a10276053caa182ab01824ac481a890f225e10ec3088ca8890f253445488fb1176246447b893a888707441b7815305874894134c28b075d07460d0815304d20b0c9e6804d03a21f02161c269009a06840a782c30cb2197433090550e861c444b69619007616341848a50858701343e0804d0252239c32d85cb180627cc9298b3d2a721c4c50d42698a2a06840a98269053319649fa42698a2a013412589cb0f8a48bc5048393101227fc04f838d128239220d0c153034209a4161871105320dbc50982ab057a110c1c4446192da18fc1c642998e8e0b0c388804d0cba0a62221cdcb14150b0e0d08c8f04d306840a98a8d04d2197c01d82c308860dbc38c8a131352391c49095f105560dbc1608461128e037a230c0c30ada4ac489788de88870b0c09481a1009a2a34220c7a314110b0e0d082690cbe054c161836f244a0ebe15e8a128587)))) (q (q (ReplayFast.packedGroup 6 0xc6c099814712463a621a3c1430e32052418d930b028e323c1b7865b2be20d5218dd0ab0285076618486628287050c64781430292236c023414382920134023828b208e196c917813302860c6c307888d09b24ba42e18994828705249178129009a196c023904702864f1c6508bb117ae292c6418c87182e06bc2a581d88287052402390470d36196c1458747068e050c09983610c5a51fc9064361a61650041aacbb1192e31e46418c1708e21acc69b4347808e1a6c145923324821c34383870b06e60dd4224845b0cea2cfa0a4c3470516323c1a3814906de1c64855813b13850d1e8e18149868e01340a487c0868f05246478149008e0a6633185af30490526023828b1662196c2e480d3a81e3562060d1cb0e7d011e02380c106e241ac8539255026e034c0a481d30039084630d80088293034c02380c1214e04dc835828b06e2495492993c1009a40f44b5865d02d60b146468bd5154627449ba40d3808e0304835828b2782323a060c047018200741b78f192156470c09b81d301a504fe1a289f481a70304023813f003903060608047009a034caec828324a655bc1b0870d0e0e0dcc0a486610e86084453f82cb0e560c441aa8ae307ee4a44a334149808e034c14194311686011c06985150292494c1ba83730e0e1c34141943106c255bcaec80c10422198c71c869d1cce45d4c0685cd2a9a07848b68bc90bba27ca069c0c10532034a15cc09d0da9087e061808483b72c4464740d3808e034c09fcb11068d034e0ed828b191e076c145804701a6087c92a8375027e0a2413c93db27ba11cc9058112843f01343e041db81a6011ca14804d0f82195432d8047285250c42e3838d02921f94052856f043e3e946b340d38182011c069836f2ef63c640d9c3af2385034e023804d01a60a2c14481b3029a323a0d9c38727a61c1c1ba8a7b26b9034e0238747009a0e341c28149026e1c1c1b98a7f2f36254439581db03d10306023804d018206cc1b5801d2bb20dbcbbd8f192156470c0a4813704f2271c8b780d30d62117c2b785c5057230540e98c1686d7011c1b586ff2f7200bc4f28361abb20d821b5c1b30182011c026836b07265764ab7838287270dac0d980c1008e0ea478c86b107250ea61b580c10d62011c1d4925506e61c2c952836b03660304026845f05720dcc385813f0cfa0ffc4af94a487530dac0d980c1009a0e0e1c18393a74a323a1c1c6610f810dae0d980c1008e013432c828b2ef6196cbd180a50b96285c1c6856f22da2c0c10f41b38182011c0d9801d06de5dec78c90ab238604dc64781d38e2a270a0d9c047124e45d434981b3026e074c09f836f2a860aee15e91c283a7011c49391750d2606cc09b81490d1e1d1c81880c1009a074c1c2870706e64d7453f81db12a207a20edc04924d20b2a0e9c0470d62117c01d866320aa1c444b682c726ba190446f41b3870e0e3414483fe8183011ca18814d27b65ea4ac0829504f20a0c1c3847329e6482c26e4047808e41ac14581b30182034e32e8c8e818306cc0ed804720d60dc492980d321060a248538e0f10aa03040e1913703a600741458c8f0e2a1984233917d090e15bc3a541db83a6011c83581b306d600720d9c04720d60304069828b214206cc0ed865d0cbe52bc90541db809a011c835885506e2494c0e9801d051609e485386a10e561d5c38a872507a106ce069804720d60dc492980c12106070c0e9801d214218641f48a05214e215489b828b051209e4780894105761bdc0ed865d27fe1d441c1933d0c163f5c8378d03157e319467d8a5d19ea30f404f86ab0b5606ca1c1c3e927fe197437b90e5038616344e1864309b63f5c9c5906f1a060e0c6998edf1ac90e0e46f872083b71a84011866281a7076c0e9801d008e41ac14488550182429c1b880d30e2a5bdc099984081a7076c069436b85160e0c64741db8182011c835828910aa09e4853813b2e09074e0e980c1008e41ac144828b04f20dac32e866120aa1c444b682c708be00ec640966103b50dae06981d3808e41ac144828b04f20dc492990a703a60dac9fa41d383a6011c85390a106e2494c835828902762074026906b06e2429c35c828b14ed074e023837124a641ac14590a721420a2413c885510e60304780804d0e8e220c51f91752cc20aec4a19351075216343508c3d09b6074c1f7938b27fe49e446f41d3af5a1b0439f40c1808e0dc485380c103a6007438a839320d609e492986eb10aa5be432e828906d60e0c330856f22fa0a2c23384870e950e4e0e9804720d60304853827905120dc492986eb06d6007438a82bd07610e0e947984083a7011c853906b04f20a241b892530dd603041b5982b05161974330905512da0b1c22f803b03b61c443a1903903a65e121b5c37110aa04ec81a916f0e1e4d84388801c81a715d402340c1808e41ac53e80c1008e0dc4929906b0516013413c828910aa428415d89f12512302453b40c1808e41ac1458c8f018227c4023837120d609e492990a70dd60a2c81886628183011c1b8906b0512215413c903524a6429c375813b22de1c3c145973b20a1011e1c986610822011c060801d06de1184069838308a5034e1c9865b191e0e4c20880c10e0a11842c9865b003600bca3e8047009a52b415d855506d6034a2c9c5d709ca036c0ad85d88aab27d406c980488c3) (q (ReplayFast.packedGroup 6 0x429c017861710ae3204375404d808e044c026814d17490136023801d0e2e044c02681370276171c8b681d28277011c03486512fdd04de034837110aa011ca62813b2fb50136034837102260134023801d0e2e372c2c2870f0c1a323a026c04700d221541b8801d0226053c09d97f7005e09e4156982b05d60b949bc85890b16191c09b804d0b4504de32595e50e8e45d427583f10d4232acc1885128227429c034c0470c9e011c0268069003a0dbc38d82b3269a0e8c10796ad07fa03741a2811312964752089c36f269a1c6c144406980d20dbc09b8113028e011c1598717223e58c48e1827912463b520a3c0470af64b1c8ea406983b6044c2bd806904d2051ca56923b03665faca18919529e64ebc2eb41b384d2051c026851500d206cc02382570c96297467f8abf060a338c5fb8bbf17060864205426982264b1c03481b3008e09a4141925311620dcc905828b2fd109a608981b3153a044c2bd80470e2e095c60f92c700d206cc09d814f241609a4a19828babee1944a5742578226226c0234113808e01341458113003a0dbc38d82b3269a31cc0b496ad07fa475406e83451295044e0238647191e0a2cbfa81db0516051c28a82572fd649549ed92a506ea044c85242578516051c28a804d008e06cc35d82910126024406180cf25b622a447f958704ad0a4614581b311ae051c1488069187a145402386bb052a5fb4530856f205a355a14ad09f05150a4628a80470c2a1b0c49288e3070e4a64bfe87e90b290a2e023813705160072144c289074504de0238ba5008e04dc1b782b32a8604ec85541378366011c0268136836706cc0ed426d897217220d9c0470c8e09b40d9804705171c6c1b7941a8513083c61a41b3808e191c64780470c8e06cc136c9470655095e1b6959c8367011c00e871712de06cc323874720822214556825684d3011c37d87172fee1c3c13c975684af0c14504899d1a5506ce02381b30506191c3008047174a06cc929801d2f4e013402386470a2a04a40a38440836706cc02341db80d2323a0e9c0a5133506ce00e864b22ea23ac32386a0826f191c3e040698c8e011e03481b306e241ac85381db008e42a409b81d2808f01a40d981db0e2a41ac144827906e2494c8538855008e095c375814904d1095e12b80690366076c38a906b05120dc492990a710aa011c348826d2df2302c433929a84db095c03481db03666104835425783b606cc13690a683b701a40d990a720d60a2413c837124a62154023801d27fa19743a187112e8a0a2c84191f7022e4f5c713890f03b657e4ab6982a83b732ac4ab879f0a2506ce03481b303b60dbc38a8f192156470c09b89c283b7011c034804d003a19743a19165253906ce12b81b303b609b414882bb00d21c54330963106de576432c8047009a470c1d383a304f2063cb569633194e49ac48793848523095c0ed826d03660a44034426d80d21c541b7813b028e0aec8e741dba156095a0d9c26d03b601a412b871506de198482a90ab036617140c782bb074d06ce034836f0cb252ec0d9426d80d2095c3a6926b0b624a3cc21426980d2196413c82891e02187ca19870e84af013403481db003a197494e41db80d21984136826904ae011c14595d900d219740ed82918e2a0aec1d8426d80d21984023826904ae01a414587150cba0dbc34892c1052204ec0a7814704d90a46855828a84d3011c034874d22c9095e023828b2bb201a432e866120aa095c134825700d24154330828b0cba0dbc02386910b724b0447280690516197402386910cc2095c96090550b72196401d896d06de57640268715244a5ff416282bd074e4794a70824b13ee0a5479b829917c628c45ce8bdd17e606bc148429986962ac455585df156d0a565de8cf314b632e4148c4711e29095e023806905160dbc4d48a8d25ae391c65590390cb2198401d896d0e2a57643488291244a582c12b88de852301a432c827905120b1c61088de834737b40d1885e851701a400e874322ca011a134c5c503b7211c31c41439956145a034c1432ef6076c02380690286470c13c90ab2bb20dc413486eb051221547809083022e1eac9eb426980d2050cbbd95d9238609e485580471042323a0a1c047003a21bc1348143191e4f0403442698286323c0268143051601a48508371008e227413486b914ed0a2e00e804702860a62134c855246e4b442ca857f226d050e9f28069828601a422141499e021eaa034c14300d2011c0a482692ade603a134c06905160dbc8e18f19029209a2145c149008e21bc0a1804d17622db45eb8aa7194213343ee414980d2011c43d88e9009a19f4141956f015a02d4b53842f2e29050e02380691622007443782950f7e198a034c069028504ce23889c080d3011c1458279051201a409d8b5900d2051c1458289052204cc00e95d90292011c34b804d13e215943a8878b0652146a148c133003a5764023836f009a01a409d814f028e271c503802f27ad05260a18069008e053c1458279029257dc9638872829301a41458279008e053c099814905221ca44f882cd8ac2231a148c44d28fe10c2145c13305990526023866305162cc20a1cc8f026610fa034c0690267011c437804702661a7c8ba80470506050c1c589b882871454141804702860134aec85a282872cc414841338292050c02383472bee) (ReplayFast.packedGroup 6 0x276a49fc7150f4622ec14b94db127d253638a90770f460a5c6d883f09297137c1354943a7a213c24a0d0e503cd0ec63a783b1083523e63548cfc903340fca3444ad8e9a206213ec27d0add06f639581bd0d410cae256832a91ab235420f841904720f7c47c43b1876223c249ec61516be037c6188644924f43940f6445ba68e54021afd4730742249c34440a986ee47e4442922107d224f422d835f015124f630d81bb22de289c05795e292771a4448180ab25260b2a492d021211a05b2471ca550f19168e00e88fd07c20f7c838925b23e213ac28988e308b2161c76c91390b45238e83d908d204103163a788ff11c61c543d1864f003a23f430f80c5115e0cac1d084ad2b9d031647f965d0e9e1974330841b20e2496c2758925018e081c06283a1124f0afcaeb4925a2a21062491c37707ae4d4a490c32b0f1a056c0e280170341247686e856291d323a41954919a9e64accb1394d691eb1e8c20788f5057e04741d3945b0aca054c0a5970091ff1d3c46a955111e123f69a392d091f71c6c3d182b30b96183444b90350062217c2c848f98d1a037c8d4933904d523ce45788f30741220e1bc888291ef052c27d859491eb0d741b3840f117923cea3980aa91e3508c9e248e98e1252ac473c11d0bb12396159871b0eaa58fca0e8e3102d9238e1eb91f5050102c62bf85870b1202c246dc8fd2c7a1b7a0dec57b241e05242ec8447037902c600080b129ad19060a5864091af197438480ab117523561f097428d8f1d54881921d16660d641f086c7072522ee38a88b18e121c34a9f48af823a1e320a4d23b0af6483c09c81490061054e91d814b027245bc0a948a9a876470443e89f4913f135c8f1489da41e511244dc60d285e11640a5859690bf0dec08a885e912f005c720870d239d20964128fbc912b014c7534893a0ce465c28c4825904a45523d5c7190f5522462be87c08cef19dc6758c751899223e09a81452c72289c89c946e910b0ddc1f691f8910709dca37487b944e24f2439c4592ff121be0b38a6e90cf0474a70485f85664d3242bc057052d215638c83771e0d03ee07d960123961eea059c0b30001212e16f802083b7391c38c81da908f08c4a66482fa89a0cec1d148219df251343f4481d85920b1cb53480f996a289a3f4c2b30e36105cb1f941d2b311f96349889f16be06ca3f1cc47069d1f1600a802908ca51fa3e0c447081a135c5d647bfa06a00c4b7f8447081a135c94b89d28f5f0ff4ae847ab87da22ba3d4c1e303ba4d1426e47a380560de415591ce8f3f013c23246f7816a498437b81e88f170b84b8a4779852e09748c6475183760f122b2d0fb0ac91d2e382910c8dff097416540d7a0e6050411a80d727621bfa3a0c1bb0262079a390c69109a614dc2884713a1ae106a380d0352dfd1bfe0a0939103ce143ca34859483fb07f41008ec28df703d40768dfa8def045ca2f46e3a5ea517c98c44b389664c92369c4d90372176a35cc6b925e51b1e2bd835487270f441c983fa8d870b8c9af46b985d64f2235ac4d92a624dba1ecc2e323f25a5c93a83d88d670b8ca5b86c726bd1ac602b919102a119f68ca94da8c6b0df431a46798d1a3a6a1f9c5b307e519d62bd96613059190e30a8b568c83013c91d40838106040c2b9463fa68e120c274853e8c731644720858f29e6054231ac61d2c511456347851480170e4400546218e522a4a30cc7552f65185e30d8b628c1b15f4b76460b8eaa5da2300c093271516ae38696f08b474b443d7459380c647622c2c139273515e600e9186896b12d4ba741b1808606c2001c201000515d6201895c87571c641d545718e525b522b2d2cd2e0915563a395248a2b0374b4e44dd857a28ba005c32f00151336417923e895f165402e9754895b08143c64487b0724cca239c6d52a4614ec9044467a6824a7a230c2e311990ebe426866a86ab3d94886867884cf15ec1338355095a0eba200c0c90802107222dc69305c61fccac68b5f1f2d114e3ac960929f911366de848f1edd0a3e46f828e8887399cbbf44418e8e1ce48f38608887f04f4b80443182f23b42217c0dd2169104611a841e881715ec478923a87ff1c24c0f859487e7482c91f924b0856601a195c57b06565b8a1f8c0170296535a1c9d74d07250f4611e88bc85030ddc1eb92630d5e0a021d8c20707410ebe1aa923a87530e2c1654393847a5f3c47a438d859653dc0cf438b882e06441d043858c7a3ffa1c1d14b083d0dd6347904a86e712cca8b4371aa0607121b7c69d20e64cbc1ae976f046a56bc851436b895e12cc3014361ab86607c8fd4355a68e601a1a3c54b1872151c631432b97b21762194c22d047e09a218dd2b721e90c1626c95b1181e036cb9642bb85c62472156cf3b05c23c0490d42998ef246f214ac0d5167611c44d84291aa5e0154af1428b89b24ba460786bd0a6e0312144c4b30b850a0e0b692451791053e897814e84f31c641fa8ae284d355a40a6425787ea5a620edccab07e621da0e9c5370e7d06ce30a8c2c829f09848e6414d8d961b2406f41478ade3ffa09dc74907ca526a09bd2390af1044e1a58d4e80d304242b8404d87ce0712023c74901b2036c1f39588803b011c0348371003a1c6c159934d21565dec08a91cf2142301200ec0470c9e007402680470e2e01a41b888552e825be492a92a520d6))) (q (ReplayFast.packedGroup 6 0x147c740ed87ae0f843aa811d031605b4090933d0b22503c79280ed15a206bc57c400381ce103c062871b0f460acc1f0808d048a02bc31782cb00a61f94410828505ee0f7c06f851d047a0f5c3aa8403071e17242fe9041206a4664b5982670392082c0fd934d03fa0dec4078d1304e20d347d68fa91bae3eac0018ee2869b21ac8638f8483f7062c83d94f32895014e11e83d707c2014c14b950b002e015c0b694c710fa16542e4940f256e03b2062c08d015e03140fd82598eaa107a062c0e707c202340578245018a09648378085009e005c0b6887d0b2a323a12cc08d01ce0f841ef824501be02bc20780c507ae0b2c1a683e107be091412c434d8cc6157c11e87550b9248ac8db92472c6a1ba4133867d069a21f431f8594869b39ac83d40c58582039c1f083df011a091405780c504b3198c06f855f2459031607383d7073a0e54207808d048a08f41f08755015e17242fe95f10cc61b743fe92472c6a582413390cb2d66072406242498056005c14b40e7811a02bc07388e503f6105a073c08d0462039c38d82b32f1a58fa073c0af01ce07ee1b4866281cf5a2404640c588060abc15e80df0a3a039c0d980c51ec639a417e8efa83670e7c49240c584e207f406240e7835a3bea062d4ef218a394a046c0af0806172c4f180e7039e03141f083d7011a198c317871b05661e8c07681b3126a249c9a6837b03da53a40a5808506ce0b1c87a41b39e8e07c47c78dfd036603ac1ae945522a23ebc28e886a83e307cc0f88ef3023a3c920d9c38f12822122076cf8f07ae0f7c201838f081e3f2c19182a50f6e1f3c07689352ab243d2076cf8f1f960c8c6fe82cb01da0d3c17b92931b6239c2046c3e107be073c201875306d2485c5998fcb01be02346fe89352ab239f47b98365145206cc1908fae811b14747e587530dba0f5c201808d1f5e4c140d9c75307ae2354865408d81da01840e7838f011a218419094ed1f1e1f343e5891f0eee20ec77991c903f239f40ef8f24818b0314ae440e7815e278c2e58403071e06cc49a8e7d01ce0f7c1f083d72a6a3d1c07281fb0c5e1c6c15987a31f1e092417b835d1f960c8c3f1424988060e3c1768faf04b21edc3e7950d20c107eea9a92170cc506f6191887081cf278c2e589351cfa031433186dd06d23f2c20b80e720be06f40318ef2836702bc4f185cb1bfa01840d986630dba0da47e580ed037a0f8490b85cb13c641c41248485020e1bd42668afe837b3f2c201838f1fca105c1928cd320e20d4c24287cb0fa63fdc10187e7255214b41ea8ffd255a400c7d7867f0db506ce1c7871b05663be43d180c507be0f840de8faf211248f417a835d0d2654fc81081b30e1a29a4424867f0c7658dc2ee86f4837b03141f082b31f1e37f4201838f228e1edc86f87cf0ed206f47a396851d76217c87295a12ecd06f68a0824901f23f2ca868e7c818b0acc7c7871b0f463be43178403071e3f94b1f87e92a5204741ae94550f723c940fd8fae815f02bc4b78afc815f1c543d1864f12461d3c3f785c5018a0f8405788bb069a1cac599832b076224941d3837b037a0d7492b82cb050a2c04221840a837b1c5432e87ef0b8a1d3c3d181bd16010ec61f087ef0b8a1c543d1864f12465354349894d21120b2c18388f4869b02bc38a80c507c2248c3f785c511d22c02195c08500be5af2058c56f1b9d02be06283e107be1fbc2e287150f46197432789230e9e0e5448f82c1057a0afcaf8832b0e562ccc20f80df076220bc0589723062a1ea405793f6816320bc096851d0e56107caf882710792100c0de86a101621c3c30f933b211a4b44897853f1dae438c2a081fd12ee1b7c46d8c25155e0d346e081ad29de394a1d8c74f07c20f7c59980df0fde171432e892329aa1a4c2b783b109be482a1d8c9191b9d0cae15f832b0e9e25ca195c7150c9e03141ca82bf057a248c1f083df0fde17143d1874f065620bc2d1841f23e20c541d845a38af6238a1d8c65d018a248c38a864f06561e8c1f087ef0b8a1d3c0e485a316cd0cae1f087ef0e2a248c2e294d512422c02062c0c50fde17149058b00818b0ec447f87ef0b8a1c543d1864f12460afc20b907111e64cec062832b09cd23ce32e864f057e575c491965d0fde17144798b009363184c4d492d28a9f1b7c2a3854e928304744a042b985724d224d6c69d2b5a6032309c69d0c2609fc31649a98e1244f481a4813a68e204a3d7d6670f5d267e5138314933b183c89f82ac86c3115c1b0499b850e1a74470932f166a315c4f880af05560abcaab856505e926562d9948d206a112c2c749938282115ca3c496988a24b4a4b3c96912cd250e30789432b59263e163862c8867296424184330bad263652c951f280214420edc1db294525be38a84ac8d8f1d5411e93f90d8d25ae0a890e50056258a363d1730d8d0bce14086470cb2238434d845712d64f0c682812d05e650e46a64281a0961a3c140496b8d36115c9e1896b11c2183cad684f112c60a3406c90e5289525ae82586910501258e055977309e125863078f96856b0ad4780405380a64d5a4afc6470f83183c22b95df27860a3481a80010f8258e24aec60d249e5e04a99495b85fa3e8246cc53911b1255ebb183fe92a31c244579473140652aa46bce95055e1c5439387290cc21e8c7cb88d728e618e47208591022a) (q (ReplayFast.packedGroup 6 0x5a9c47e86630e2a0aac22c9035006216440c58280817f43744dd405d817e0acc331905500ba17120bec1ed03d60814a7340bf817e2bf2002d45116023bcc00281f903de07cc0ff8f251e8e3f940df8f5c80bb0acc15782ab00020b0415f82bd0cc602fc01d905512da01742b788df29e63b6413a810b028e507c12581cf10aa0bb40be89fb23e20844ae985e304b215142a38ab884b35ca454d42118ade18f46fd8fc91cf63704295417d90aa51849ee41478ade09d41c78f5321ba18f46fd8fc91ee23bc408781f321a1042e1cd890880bb25b401d871500ba051c42a90350216165446f813913b605f20e5c44d1ed905f63a193272d95042e0a390350e861c54223810a80bb41543a1817d206a16242c388df00ba06ce286872a82fb23f43a1871502174594571861f2a8902fe15986630e2a0af416082af0556000405f87090e1a15f42bd90352be2042c0a581470ac605f400493b3271e51441dd90dd283e1b64444417d8af615bc40c93dd1b9d051e0a58872821715ec15986630e2a1c34af8857d05820004085829b0395042e15590350af615fc15986630582116408581470b120144445851b14460a0c2b1414788b215ec2cb8725028e459435741478496084448e410b8566198c38a870d2be21c2415f82c1055e24ec4bb88df144606cc3d740bf8566198c38a82bd057e0b0415782ab0002051c1bb93612be205f405f80092432186c9c78563288a0e6c0a588f70b2a43741dd8055283e1b641798976817f05f415986630e2a0ddcaf89361057a0afc16082ab0002092c08586af025a187cb0b82110036437405f825882170004125817d0ade0acc33193610e2a0ddcaf882bd057e0b04157861b053622bc1d297090c720fac08587250bb2037c1dd84df0e5619bc12c90dd26d2237c279429b8ade373c2b1824b06ee4da486e811d07360f02108c377023a0f1a0bec2b30cc64d84155800102fa084444e417d8566198c38a936105820aac000824b11fa187cb0a869105364cb4340831b02fa014494d431b88f611643df81152ecd0a6e331869106350a1629b86d8828f0acc33182bd057e0b0415782ab00020bb40a3828505361a84580834f06a64c6c9254353886622bc096878d1db2476c0f08bc904b10d3e98d923e869b500476c89a10de90c6e98d859085370abc15582ed0566198c38a82bd057e0b043328307053622bc0a9895113ea53cc05587290e4e3b649ee831b03da56ec905431b839e507c88081df0db2038412c89bd05e60c6c2f18a8b150a2a5a18dcebd1d523474aea8eaa85e715bc13a85e314c90a6e15782ab05da0acc183856f0cc61c54160829b029604e48b780ab0e521c9c76c8dce85370abc15582ed05661654a7994d7256656ec02a86bd03421a2a142c2b30cc60b0400082850d420a6c98d936a8537092c0e5848323be4d1c48e42858002092c2b782af05560bb415986630e2a0af415f82c1060e072c9b588af18b22484392970912a227d406d81ef0e565acc38786d9227200cc12c87ff1c8a4374199847b11be20b46b584f90f022ba43568af084b315bc31e89671f92370473d41cb8ade072c9a393691b9d072e2b78dcf049653cc45081cb0fa227dc7a98a3a828f0aac15986630e2a051c9078259050200c4223814916010a061bd909084b30acc33182ab1136062e3929164828f0abc15582ed0566198c38a82bf0582000447e8483028e187c096870f22721164aee8051137e237c51185a31601051e159824b0cc60b04b0a91650e4a235c48f97668003000c32d80030cb22bfc00180af00a623840a3800107a60caa0a3c6590b96278c090c6470caa03b44f8921b0d31000600180af02421964bbb82b111c2191c32a86c705e6287c0a3827b051a0b1431286290c56211c000896b0315051e32386550d8e114c32c805305620b2c1ac81470316183c34784f1120a54720a3c0530b2a189c80e8415074204743e840af8582000c32d80af000619640a385c9281e055447095530caa266caa982b30cb227c434c95570c1e1a3c055414780060484bbb86c70006051c05741fb8d1e25820a3c1212eee0a0474a865911c20acc1578655057e0af442381fb08ba189c311896b2b72051a0fdd5ad031704b40a3cd051ab5048632c85cb13c6257432a80ed8cee051a057c0030cb6000c057865915fd03161ae82872d4d02be00180af2eee1b1c00180af2eee0aac15f80c5072a0e7415e85ef08a6039c311845d2e21039e02e8000818b000cb4480af8cb2172c91f88e113e1023625f852e80a71c1445840059de637f41c781871d760a6c08792b48007000c3308b248007238400282c9011a1d54001841e800b039c062871b0f460f5c04687550006495c844864b05660f841ef825906ce24f400294ab00a63294302884f0c89014e63d8608800b031404687550006495c32582b301ce0f841ef871b0f460f5c84480af04b20d9c49e816d21ca04840028591194a503c80197610a0d001607383e102da000c090811d21ca02bc2e48595203a079ca79850f0fa22972001c0c50566039c1eb83e1011a02bc201823d048a103c00189352ab241bc042805f002e05b4a63887d0b2a1724a07831a8007039c1f083df011a091406f840f047a031438d87a3056618bc05784030596014c17b800301da4d3443e907d0b22061ca078dfd1f96) (ReplayFast.packedGroup 6 0x1c6401d87a3000e18bc325864f0b96278c076805911f6017442f8ee125ea53a4209919b233d017601d812b00ba104c8cf8a090a6a496cbb0405d9bfa3e3c076805d016a536c054405d9d7600dc0e784ed071e39f40a38f7329b64d6c930869f0856507c92d851680b3092c073400780de1c643d1803b000a1eac000800700b201742e589e30cc63e3c36e874500ca042c7fb80b1126a2edc025906f010a040473e8fff1e8e3f2c33c852103e254848628fae8163198c3a294a7260a02fa02ec7190f4600143d5865d117641544b689090b8a3b641fa814b0272439401894ab08764ee402e893520de23740a9964e80bb00ec46f856f228a5c6442b82ca80b31c6402e813312da015c02580590596237c029c3512691001e0378719000a001c82a89e30cc61d14029810b1fee16442ac40078002172c48483f5000e02c449a94e703d902c600285cb11761714003859512120fd44b687430e321e8c01d87ab000202c4a79816d27423b5c0598055088502ce32e856f04ea1d7c0e7838f016624fc16282f70e560c2c07d8d711bca51b46eb40fb8ade09d407d81790d2a574a07dc56f0c7a14ac73d40b3859658b40f640b1921222ec32e87190f460004b8c92d12bba50b449f913905020b2c1d3869101f65a8408e81e4800f00142e5890907ea22ec2e287190f4602c4003923b0166013ca7990c12a85001e2e580b10002001445d865d0e321e8c09f856f0f56092c49a87190b961d0c52f85c50b2a0cac02794f3018e05b468989f70fa23a7c7668e491e8a3c447a1810f000d04fe49a85cb1176171438c88fd2bba44e436880312a7e0a049a486910cf6145a059c8fd2bba00c489c828110ce0e9a058c5c5000a172c000824b12da197401d80b10ade27dc7a940b18e321d0c45d87a311fa57740189165050101be00280b100de1c6c32787a313e2014c059885f2b4204fc64741478546038caa587b4827f39042218b16825724d40be40b38c9e02ca054c2cb10fe261cb16976080df02c4002800100de02a44f1866300ba27c4029843324323fdc2ac838f1c8222bc1d089f5287603641ad8085049e2122054c0b1000a000438a865d11761e8c0a48155015224d4a74906f15e902a6095865d0e2a1e8c0a489cd1fee3b847f784231f1e05541c7814708263834801812d015225dc09f88e70741052638a88970b1e04cc44d8139239e0ddc2218149126a41bc19581e9018e43aa0a4c56f069a25da099d34702a244e475b406f8266278c4f8806f08663fda099c8bb022b164457e40b18b96193c00285cb11761c542e28001016204cc0a4804b027202148e780c9018e0ddc08a41498b8a24d42ca905d03d904ce05885cb0e2a00140008133031a012c9a397588267172c2e288bb0e2a1e8c2ca804f010a1c9406388f128760ddc9b091cf225e187c8b294f28163000400285cb117604ac38a87a30cba1714099818b1db2051c0a581390062473c1bb89d3016222bc0a4815309b60e842b7812d115250ec46f80d90f1a20e412781e11f2237fc7fc8ef50ffe0a7473f418b8e2a1e8c45d859528a20e84a5583a727624d84a1b93a1224a516c90593af059504ce00285cb117617140998b0081631c9482080b0828f1c543d1865d10ae0b2c43f88f121ca52d489241338e2a22bc1d083a714d21762095ca35090a4d8406e80db022b0ff447840bf8b96278c38c874502163fdc01d86dd1bfa02fc0e7885505da3ebc209849329b61bf47ff8f7305f20c8455e80391c2239f2085d2970e7102fe4f185cb049601747a39761099d01764f185cb00ba4d1c2418ff6816727c491f8afe800b001432e8b2480df48fc2ac405d93c6172c1258f4700de2a5440481330ae9001615982af0002198c38a805d000a1d0c42a803b20aa25b42e282c1057e0af4059856f11be3b642c3810b028e507c3b289c504f247c2059c00505665c643314005816615bc15986630e2a0abc00082c1057e0af405f8005025617144e687271ffe1ca431e831d181a078c08a8bc88257000415782b30cc602cc16082bf057a02fc00287150556052c81a812b243227140f0878c82570aac00082af0566198c05982c1057e0af405f80050272052c01881cf0ade0bdc38a85630256062ca6887250eca04b44bb88df1716579c8be91df072a39143ff840503ea1cbc5f3418b8e2a3b648978399179104ae1558139029600c481a856f05660abca0f954d090a27141bb912f1b9d001609585c5139a00147e5412b8ade1c54a28812b0af648fc90c8725138a1d94219812d0f1a077c86e81470c7a20e4800412b8ade158cae989770dbe153c1a340bf857a0afc160856f05660aac05f8155268e120c9b488df137602c445781550af64d1c12582f7241654b42ec8d1300a20c54be18a73254225943ff872f1c8902fe125856f017e17144e69761070902fe12580bf14b2120c8ef920b123902fe1258b01115e051c05f40b38566198c38a82af0556000415f82bd2d4e02cc0aa93470316288c872948b00a240d40a89139050204ac1d2418b80020aac15982c1057e0af4b5380b303164d1c24181550d3e198c38a851b11be014481a8151050258544bb418b82aa092c331871508b25dc40a882812c2a0c6a059c001057e0af4b53824b016617144e680e793ee3d1a059c2bd05820aac0c580b301cd062e15982bf057a))))) (q (q (q (ReplayFast.packedGroup 6 0x5a9c1b08131279e4834ae18449059200c416f80d282635a9c19a80a51af6024c930811706c2049406280b5039e1a7417b81bf03720bd4acf86130baa113c1648143003a196415d8289278e05d4a154125814a35ec0498705050e5a9c09281b90bae134428141258caa07f40528d7b0126498408b8703227e0a1cae1844900620b7cb5382c906c20314069c3fb039a031c06d9295003a262c13982bb0bf6069a052c0d303c6029406281310272196432d905b13f90316062860f227e55a413f878b00610316224889e814b02d40f5820501a655a489881e30caa183c89f9165125e031432c8757055a535c87581cd0056049438787190e2e1cd439986212cc622dc26992dd02fa58b42e380a5102d078e069956922ca02d434e9175209a1bbc45a82dd2405034e34e80d3044e08cc0f190fd04fa0a1c05a81eb0a2e5c54b53914309a25bacc0681bb303509f6069819903c64b9c22b92ef046e196454841e38cb2207406982370caa36e413e822702ea02d427682f705ce5c54b538335109e0afc32381f92922078c6ff82991cfd078ea54829903c50b9e05a862b04fe5174b3b427d88921844b3a41e39cee18c472d40d383c61a7482681e325ce115cc1991732d0217fc06941e38caa03146dc941f05ce0c3cb8c801d04fa13ac0f1831b25de02942e68d588637031432d80ec84fb0314a0f82e7016a1a74017802d0036112421b981b215e09f412784b301b224e4b93430f8caa031432c875720810b9e4c5810704e50aee9308d7b022e02d434e86f70dc6184c0df89ac84e7262c8f1844f0aed09ae49782ba844b515c99f41fd850e5c520fcc01d165907c627e90490f5a15bc8ca845f29e6243492441c9acf2207a093c01d16410486384870b024d04362c6945e815f122405f94010906547c016816f04e502b6921926703d902ae2c38464803f0064a8e4007803a55a400080072b4a196c59a8055110654f432c95690302007c018842d0896170c9e38120803f001c1ae94cf02ea5694307868f0cb6191c333932f05ba2cd414386592ad20604057838f021a059c00f84ed018a26743e080ad0a0a07249e385c301be3ff40fe8ff71e4a3bcc28e85d1084e131c0af906d1029007e0b3837b005a001cad28b3500aa196c1ae8287110654f432c9569030242144d4888f13e2049c437801f0f1e0e32003c65b2ad2007400086590d1e183cab48181015e100c32a864711c202ac00389f9005609ec1bc947105ce09ac1128235038a27c426f81f90f1a07c2112c68f06f251c49e1825b02ea27c41738225129509ae8a889c8844b173c17390870db20a14905851d278e170c9e88ff71ffe3d1c7fe84ed01e617dc21381f7098e1b5c11240078302196432a864704b61a3c30780af12c602ac278816702d20f7c28a945729920ea45cf841715d60e2c0e293af0bb2001a0d0c0312272500a0c0c01d061e0004187831b003a02bc00a80251eca55a40a8834d2af2060432e8946830302bc18d8f652ad2005400e830f004a05441a6802707be0f8c14b826b0d2206040d08661128d068604b80950d16005401281512ad20684462418181a21b64328821f030109ae0688097012a46bc135434d8122024c1f190db0fa22292187c01d251e234412197cb06360f841ef83e30eaa02bc1a6834f27aa1824135853701be01fc2b686bd061e06021a7c31b07c20d3412197cb07be1d54057834f068e09aa0f8c1f112850d3e150928f15050d36121831b07c20f7c3aa83d306990c6eb70831a869b43bc3044347a22a182218dc01d000202540128097019a05b41af40af86ee0f5c7ad801d015e5b8400040af815e238400e892313e20ac69058afe815f02bc15f80af069a0ddc7ad934507ae0ac2057c34d268a0ddc7ad88e106361d5400e926305d20f5c4918417068e0e84057823f2202137c4f8434daaae238418d8755124627c21a3d26305d24d1493f85d509be239c11f910085630ac41d0976524fe137c8a8431b86360f5c20c92bf057e0ac218dc3d708364d1420c83771eb608148a884df24fe0afc1d042398472037a185c647265e2cd41ae828706de26da15dc60f227e1ad417187f32b6226cc9e493a7108a48841ec958d0d6640dc32142918d3a183c49782e32b5a0aec79d8290831b22140c64305abca391c81280de843f005410f42939ada39842498e6484ff0a4c13f803085e7043c69242f18e1e098409193ae811f019c04785270f090bb6191894e85471ca428d429d83da07a408b94e885370024178428b8122025c28b42839bf20a062e88da684f3197413ac01d26cd001e83d8597278e001a12cc01d1649084612e801d052d07e63488305051507d690496fa83e3468428a929283df1144ad641e59a72582469041e3816a11dc2bd91312ac243e20c6c6b50c1e59f4171913f0c2e4f249d383452442563436190372365062e06480c707ed06161dc838082ff129ca004153841224220a5d41f0d7a456436c41499b1e38cc0a48db7030a364a0a4ce3302fe360a0a3ca0113220f3c4d3413fa2fa50f2099d4c70bb104ae9a1860881f7243c999408b802e022a076d41f24b5039e06491ba817f121424180cb2b4502ce38a8766816339dc6b8848f1ce902a622d848280df39dc6b884931cf5017603080671bed016675a8d85091e3aca003c41312ed0016002800100de) (q (ReplayFast.packedGroup 6 0xeec33f85da807f08042e7803f0baa082c12381110a463a246da82fb14cd044610585ed10661d6c3ce878706423c6c14981111d59091e100852d0b3e17b42f588350642200c6da91ab0926376a01fce63204617b441a88330eb61db4408878706460c845c082931b6a04bc265803f1f761dc46ee41f5841202d402692cd0e8e07d43d083452c6e1cdc29d83f70c0624c4123830906ad07d610480b503b201343a3934924f61c1438185d70bb2296493781f501ba0d041338247059a350c0e782d70c065acc19c82f72d9e22ac68b81f90b920c3c13e848916d645ac3b58777014239dc3188e7e86734d2400e96b324f6350c38285d714b217c41878663091207e413e916b0ee61ec45388d070c623fd42ab8fc4861f1d1c301934924f61c1425a85952d290b5e93d87050bb21d1c00e92710bae17f4a0890d3097a061c1bd4267a4f61c142ec92710bae4d2405a874704ce067430194110105099e13385fd03490a5e5eb8b37080e29c2133c7470712180a0fad27b0e0a17649a4804d259a1d1c06f933d07120a5a0ecc04d259a1d1c08280c1252208247c581d9269249ec38294b3267a0e2412341d98412013496687370a7624c4123903903b10306082874710ee1cfc38283390bae14ec05d40b5809a1d1c32a80b5020a46b450780c0816b19540268747016a482c0fa85db0bae17f410287050b021cf48bf822124f650f493781bf23421cac36a82d50b7e16f40ce8360816b01349668747016a4d2493d873f14b21c1410485d924de52fc13388a304820b5c18780df21da4cf439585bd06c3189c4f5430f846e03741f794c7005a5e7427242d7846e08243a3819d0c0643b41f7979d06c1099e05a804d0e8e1cfc93d87050bb249bca5f829704ce03fc8b984e50036196c0424267809a1d1c05a873f24f61c142ec934924de52fc0fc92710caa099c2fe90ed030e0fbc8d68975135e268c508882b14290b360ef94e284cf02d43a3873f009a49ec38285d924de52fc14b8267054f4e5c91d429781ba0b540df842484cf02d49a4874704ce180a05ac6550a7602d41ce40bba59a44043d0981d0bb102d63a391ad0a76032411087050bb249c404e804d0d9629641a1834501b21d1cbce84e5272a345c016801b017602d43018297037e091c32d8175033a5acc46f82d729fe290214bd4c7046e099e32d85c8816b195432d90d2809b4b343a382a7009a099c05a823d0462523c09d82452e5a037c48488770e7e1b04365801d0e0a17648ed94c7002e00b405b84e5052e180c18782cd242a2bf2187c23d0486172409b8662852f099c05a823d054e08c4b968747259a523c39f824501be1b2c43b87050bb2531c01684e509fe412a05ac267009a0a9c3a396f529460a5c1879349254e49ec233873f0e0a0f9cb6685d7038a056c480856d0ad600ac1b0926d297e0d5c05a85c8861f0a5ca518267054e1d1c18780c712020e7c2378361282d0e7e14b82a7061e031cb9680c904ce528c2b6839d8daa0e36338917486af16fc331430f861e0a5ca5196f504ce013415392cd2d9a3a8c48487050bae17641ab80d90d96056c1b082230b2a15846ca85c886af099c9669725052e0c6c966826701be0134b66829729465bd4153835722ba07421abc4b92a050c6e446914f0da90c3e14b94a304ce013496687470de2042488a97252d9a00740238909111a15cca4e8afe852f528c3a38297186621dc39f833902120c3a14bd4a304ce0134b6681092205099e02688e1054e1d1c06e80cb01b6099ca5185330ab6074c29b831b2e59099e3a3944101b6013447082a7047a5cb4299853b0586180c39f801d0e0a04cca60840f0056005c14b927904cd0a5e25f802b04cf2b0400b802b0c520a5a026c2a70e8e46b41ce8357009a5c5c2eb838d0a66137c9dc94a3003a090c1338afe871b1d1c1ab92cd2e2e1d941cf4357a59a23041ce81b9071a0f9415388e107520d5c88143a98e965f221cfc747054e0e7402685d709ca00b40e294c7018e1864b928652809b1c142c1804d0e790e763a385d90bb6119c2c090410a761d94272438d8e8e30cc0e98356871714ec9054385ad6e2cda1c0c01d06f7260c32c898686df26241b789810bca25f21b7c98312f6261c1bd898506de26221bdc65d130d0dbe3a686570b620dbca99857b12fd0dbe36e897f2b0615ec99e4365917215ec91d811729c107462af941703a20d8624391d686bf39dc7f9805d1e823ea47e28fe90a5207dc8f6435b830610c21aac01d15dd0d4e2b6920486a31844316434f805630fa09dc245046204ecaf280de869b4fa42ca41b5a2da4fa40da4335803a2b3218dd6af07260c3e3828354853b24d414e42e78baa40da16ec74908dd0a46143829085774c6405b931d2535045e028811703c20542156c05b08c616d4aca4289804e025400a8097052e1a4c344427f805e006c14b427da95237fa139c2092a6908ce00e8afa844f480c110d27b068a21da0fec67f2089078e2e784ea8097012c0cb801d02a107360748550834f00740008170823705540a8811b0b1d05f600e8afc828713b422f4131803a0552092c5cf1235034e3a195f8818b088486c82a4816b00b4a79923b09c5029682081fd024a02949308d7b022e031404980b501a609fc224847723c6243c1de929521d5034e32a80a524c235ec08b80c50126) (ReplayFast.packedGroup 6 0x1bc03b871112120274022856d16aa0834025404580ee00fcb7a85bb013a528c966890900de0ae40418045016a037c08185bf0e22408486e838081070834b98950280ef01dc01f94a300de5bd405385bd0106036405095030daa1b4c18d40a18e8e020c9a8803f294601bc0269737229e012c0dc81d0810701dc01f94a3259a0d4c01f94a32dea029c2de804500de02d405087050e32175c2ec92710cc6067c1638103010656cc27f862c814300fca51806f0e8e028405d868f0e5502ee053803f07125bd205ac03f294601bc38197030141029e03b803f294601bc02296f5259a029c72387192ce6076c88a82212cc2157406f81030b9215ec3c6920b24765b8c1788252814f029c03b8343025e40bc026803f294601bc02285412dea1bb425c82bf0582198c36a85c9234256b4b79955503f2437418a89af13ce28544e0897508e20d2c37940a780ee011401f94a32dea4b3437684b90cc617240538f9d0af6482c91d911509fa12c482182ca814f031c2e4878d241648ec106822322ba1eb203bc0a700ee49ec38285d7269200fca51806f008a5bd402684b90cc61724b9b914f1a2d029e9a49835009a01dc3a3873f24f61c142ec926f0bae00fca51806f008a5bd4a5f82a704d901de022803f014e3b4c0f6927b0e0a5bd42de85d7294601bc2808076814f00fc3a3873f009a49ec38285d9041a029c23a81c5005a1c142eb94a300de5bd43a385690e564b6451640a7a692007402288a3007e5bd42de87470e7e60d4026927b0e0a1764937820d07921c1ca51854107de295c05391ad052d02b656186a51589029e9a4866280df14cc29b9738808b00fcb7a94a32a5a0114026806f2e6a223405380b5026200fcb7a85bf015902d62d783710f1902b600e8045007e01bc446804d2e6a54b4b7a85b30b7a4b144298da8814f01bc05386cb008a00fca51888d009a5cd4b8197a72dea4b343a393510aba02b4382857b2ffe04c400e85bf2d3e36a2056c747014e01bc8fe85d6814f01340379735008a00fca5192cd0e8e4d24c1a927b0e7e1c142ec926f041a52fc0ad83ef0aba198a037c03f29465bd4037914f0ab6028438285688143088436a927a80df011401f94a3014249ec29b806f282d0286a5196f50e0a175c00e806d80da4cca037c03f0e8e1cf4110927b041a180436a406da68e16cc0ac4045807e5bd4a51874700da1c14a5985d7003a14cc2b4872b008a13940378077007e528c38285d70a66511c96687470e6e481cba5847280ef01342aa92fa80df52742de92f4808b528c29996f5009a5cd43388555008901b601f94a3044249ec29b806d0bae1764a23860100dd01b601f94a324f614dc11087470e7a073cb7a84bb2a5a013496687090e1a15ec2c0813f00ee08340f081bf0e5618042ae8cab222a037c8bf84412ffe0384332868f0ce6457c01d806d003a02b49438033184a02c40e58dc101421dd488982d9289101de01f94a324f614dc11085db009601be1c6844080db04f40c781a080970134b9b914f282d011625c8572807f4b343a3803f008a07742ec85db0e0a0b0c1134045807e54b40268747008a012cb3687050265012e01f801d2a5a012c966874726a201dc38285d70bb201bc3018e9d21da0fbc39f80c1029a01b4b1d8853059501be03b87050bae296401f806f003a54b402585fd0332055408685af11be2bba03bc03f003a54b402696fb044249ec0cc82d502aa04349bf867506ca1b52037d2cd17465bf42df8130808b00fc3a38e47266202ec0ad878d026100fe9668747007e60fc38c933100de02ec02282272f4e01dc2e4857b0cea5b8c099888d026e423203bc03f259a1c6402282270e8e4cc4723972d306a197c8fe8944808b00fc05d806f306a60fc2fe8747071e01342f8851d0a760e2c364853d0d7e0b542ed811d039e17240ef836b097e1cac2898489008a0bdc32d86a0808b011408880a7016a05940bc80770ede41b41794165859e24dc71e40b59af235dc0b28d68814f044402280b50626029c3bf87b1039a38746d081651c2d04460228d1d016a0442022cb6b008a3474088cd871afe36344008d88808b00f40228d74817759ccc1a87472662391c9668237141a4bc205ac0e3250a45aa037c03f0e3260d43a393311c8e4b3403786c9044e5cb4338802280df00fcc1f85bf0e3208842fe9673306a1d1c998865d128a1b5487d853b0bb6175c0ef870d00de5a8426e91ce80df008cc1a871904421b5429d85d70e1a391cc1f85bf0e8e4cc44a290fb02da14742dd896d239e5acc19d82bd062a534c2eb870d039e16ec2df96fd0e5a17c42e784ed2f3a144c01d84b5234601bc01980a30eea1fdc41885ed04023bbc9728eec807f00749bf80b5007e242443b87050bb249c408880bb0bfa198c25e81a5030e282205dc90910ee1c142eb8a5903b2198c3a386030e7e21dc38285d70a7602ec18f804d0bb2081403692711212173c2de82cd1a860194b59872d0be205ac7788e351dd2148c0448203224505ae6a180652d6617c40b594eb170505ae100852d0b3e24cc2f54111807e1d1c484801d016a041c33188c715fd00fe05a81d9009a1d1c39685f1041207d406580e1048208ec74e810701fe03e40c597a7266e05ac12c87112dfa16ec9a4896d057200ec1388665111a5c0c84e845f0e1e068c3ea90a7007e))) (q (ReplayFast.packedGroup 6 0x743888afe80bf4e8c01dc03b07ba017c00e92af16120ac202fc3dd00be08d4aa380030e924e64383897120fe1ef40e3802b23ea0bba02fd39900be08f401d800307ba551c3a4801d0e0a1c1c4b8907f15fe00f40e3802b2bf645d4abd85d30e7e1a749f8405f8076000c3a4801d00be00248d68b2480bf017c01d807d273200743828655262e197c31c407da0e2000c1ee874903ea1cf202fc04b00771c449cc9349015e24248b188e12522193c001865d057214f401d864f0006197415c80cb01a21c4432c89090cc202bc47092910e92067451980850032005c00d9521133e1a84928403b8e221964330803b015e1d2400e88df232a53c41568ac080070b7403e80030e224e6412281812bfe021cb878ea280071c443a486610216017c01d939902a602bc32e8231003a58642e2824311be4654a8d800306c61d9453f867d0595090e51980ff010a54d432083f08463017c121807d0cba02bc33082d12c32067401d896d1c4901f612c805f8caa001c32c865b03f2017c12183290ade19dca5f8f2b200240bc52c8d430c623fd202fc65b0cb2195402f824503a1017e32c865b000e19543a4805f03a200f41188269297e0c14795902f0c5610ac165840f00f90c16a5f860f0d1e1d24ad282e3278654ec844873e83a3172c2b7867713c63ffa02fc60f00be0bc20d6c1ad03a25ac473442a984f60aa416542f18d1e263a171c68f2725073611e8f650e92073461942d9abca1c5c2b38ea284db05d4086982084a30804136406b84a201aa16bc5c32bbe172a167c9350d890b36330896f00090b0e2258350857715f48b841b98d363e7a097c1b9025d0ad60dc9596807306e401c42b383721e9a153c1b90b250a960dc877a836306e40d84297837243da149c1b921cd0a260dc8fce84db06e43e1401183720042135c1b90f05099e0dc878484a706e43c44247837221a2120c1b9221d067e86e819f070108ee22c9034844f1af409682850a6e1eb4b4d4225a77e2bb2111c5b9015d08862f085e916e1082e2d880ae84071d1c8d641f58e0e25c43de871707ba1d24ac441db803a2c520ecc2fb05fe3d7a0e8c1ad1b820bf47b141cd868e1cfa0e5c64703f1070657b8a1f013e29c2060c69109a61c84341404585c6011406041b9838206e20e2c01d2221070600e8659119106e600e88ce83470054b35418da43a00f41f38392819f025404b80cf01a255ca0c5cbc90701061682e95d282f7449c18e416baad20a220b2cfc51fbe10147a0415b9096002209ec2290839013e2cb804f121504ce0648864825f0194a8240af803a1fbc09780af0263196458240af826202bc1bd85e5026600fa098c65920aa2c9a057c66102ea04f409895e10fde1964582805902ba11c42d480af1e1645b475f414d8a1215ba05dc0bb29e504fe2418485005e192209ec01d2bc2196458f4139803a2c1a099c2430e9e181a098c1290cb21d3c3938707070e1c1482a8afd2c9648fc580412f8cb22b2a095c45b08fd048e9dd89930c1a04dc22b869b028a492c15d411b803a2cda08cc01d007d0446015813902321baa07dc153221503860a994e6818b016c2bc40c18c1e5b3c4b086bd044902ee01580252796022a05ac6610cb20012026c11b0b2d011613580450e920132055c42d015502c60918184814f14d483a40a188a226c203bc0db00ed027601e935c81133a844ae40838116385201cc03921ed01f603e84e880ef0374be4406f8c2a05ea036c4090fae594a02cc01d15cd01361ee8460808b02940c6403f9632196458d403d807e4a9c01e97a700da0114025c01d15fd00f60258045007e4a9c367874708de581cbe695e50e2e013496690fb11de089c769803d0e1a175c2ec94470446115406f855d24760e5c0819798807b012c01f8717259a579411388ef007a016428081ec80b300fc02592a70d9e1d1c23796072bca4b34a0b820d229900f6025803f0e2e4b34af282271da623bc87d81cf254e1b3c3a3846f2c0e013490585db041a115406f9115195615741c78bc101fa040c09590cb00de117c01d82b31a8630940588059064600f41af877d1f4e123c6eb406f8c8e00fa025c03f0c8e007401f92a700de012cbd3815500db15ec31b404b80ee01bc02580450e8e00fc23797cd0e2e23bc036870d0af63c4c07d407780de012ca96801d007e1c5c026920b0bb605540df845480df012ca96801d007e4a9c367874708de581cbe695e50e2e1aec02692cd033216cca51806f0bb6083493780df22fe445407e81bf10a60c5463d406f807e5f340cc94a30e8e11bc025871700da1c34a0880fa80db007401f92a70d9e1d1c23796072f9a1c5c02692cd0bb208348bf8cab243201b2025c03f254e1b3c3a3846f2f9a579435d862f259a17c41c78e4726620c14070804b00de17f465581030aba60dc01d81cf00ee117c0418175031e04f404485d720ce070461296431a860c8c0fb80c481130ad443e4083808a00fc2e497cc80ef1d1c01f846f254e1b3c72392cd266201bc6559837039e157401d9661060a03f408197cd0bfa012c070838f2c0e1c5c317857b24161634b71959f20ce0e540e08d43184a02c4191808903ee0a9443487b50a5a1ddc6fb91c91f5101be00e8747007e581caf292a7259a528c47792f123b61e340aa404b820a0424a5140458c9e00fe966803f2946) (q (ReplayFast.packedGroup 6 0x22c22f8003003a055405784030be217f4258943f0a123a7c6c28d1d010e03940fb8b6b000209b4a834003803a000c89d4129966e0b4457b4003841609d41ad875500061824094813b04160074150950305ba06ac25882d90b2906ae094834d033d000e10582a1003a04a409d81ab048a16541ce800302550d6eb6e820b04b10b7609482a1027606ac0014245854204a409d81ab00060914150813b08f2082c1c08129003a2cdc16c85910bfa04ac1c4811d2ba60b4416e434d82da00940d342d982560e720d5d46b047a5ef449a81e7023a067a09dc20b025248c412c4003841604a400e827906a22cdc4688a1f0002000c09382d914e204ec0fc80470d4a06ac4768ad28357082c09386a505b20d4484981ab094619a416ec59507be2bda09dc2d9000604ea16cc20b086d04ee1a8820b143e5e9456988d10276049c5388c2b15ee0b64a51400385ba5b6c10581f90eaa1d94538812907022c34567815d143e09e459b8af700060d341b996aa869b04a41f680a907d60b442d088271052206c4069575086610f41a6835a889f3bc40bb8f44889b17447914449879e0722223d405096e15da221c451110111061ce8590835f041cb778388813f0d04825403b91c22b3c57b809f035e00ec56943b3873a0e4a04fc38111c22b3c5388a1f09da027c0d78ad3266a0f7476593fb161a5aa40ae8e36835f0e041a88a1f035e0ecc3f087db21362c3221bd77704b1016624f80588867128402c443188da0162213c46b00b110962458058883b153402c44158a860162209c49100b1102e24780588813124c02c43fd892a01621fdc49900b10fd624d805887e7152c02c43f1891a01621f7c49d00b10fb62d4805887d711c402c43e78b4a01621f2c5cf09cd0f8e2e783fa83b717640ed43d38bb6076a1e8c5dd03b50e1626881da86d713640ed434f89be076a1a3c4e103b50cae26a81da8387070c0ed41bf837e076a190c58103b50c762c181da82230d3c08840a581b60292156d56905590bc630d8890859f0b3c18e41238b66048a070c35701c10ae613c82b885df5de41e8404784f2011a170c42d06d509ee25e827a859f006c19042bb88960aea158c60f05e10a4638a911e81a70d5c06941cb84f24142052c0d1068d02860668f38811b0234195406d964a072c0228279166e01b4093869d22ea2c3401f8825056101b61488b24808b2c9432a8b370c8e01b4052869d16721b7402281f9024e1aa457b8b0d0bd2076c57f865b241601642618547193501b657f83af059e2b4c0528af70d3a2ce446886550142412c59b805915be151c1e6806d05c22d1409342e1b07a1bbc170856480db2ce434e82cf20962c345698adf079a029457b8655166e234405080590a8e15ec50f82ef0c1e316489e806d132a497c351885880db2b7c1e688d1070208540368875159e190c0fc42ef943e2b7c5698b3905de0fcc3988380859f076c095c2e31671029659c83af070a2bfcbbb8adf014a287c34e88d10676115cab0857b2a660be402c956b070204ac10a9041233a17fc16788b2875f2ce41e9803e870b076c171c5e91619044e1c28b37164a2bfc22b860f075e0b8c0898ade868b0e141a283e1ac2a076a1efc45704b10ebe3489072870b0e1459b81270d4a59640fc438585ee50e40938b37007e0cec02c854b0dc20ebc42d403d85ee50e40938b3715ee00f401f854907be0e140ed43df966e19b4426885b07be1b9201ec719007a076c33688510fea21dc47083c9273a2b7a1ebc12707520f5a1c5c54915ed0e1638c86650af6307ca1c83a9166e19940fc83851a9a0e2c7738d4507bf23841a58ade87b30cec2e543d78cca0bbc0968d5a87a717945864387a70e0e1c1c081b5161a6144567424d84f221fc00e8a1f03822b7c10c96a9049a4aac72742fb8382349a17cc5b32795076617d81d91cc20be473641d983b2256a1e3c42b0f3d0ef61328a7e85f73d7c72b82fb1ecd0ec62a2805886ff0dfc3a8430f8cbe0c3a09ed44302790486090916e875722fc0ed43a98c8e09620c6cb3303190bbe59c82ef166d089633b8224873f0eec9834243a1f6076a118c23104850e762bd81da872f0ddc3874395a476076a1c9c5d703b50e363a3891487131e340ed4387a2ea1d1c9c483ed07561abc339891486cb1a5c11e8f65243a440c2b88365066e32aa159c32d05650dc619d866286d7162c78143658e9a18221b1cfeb0ba23c7a1abc35720a90d8686e837a80f324d403c84a50a350d7e5a984c100b10d5e32c85b102f90d56327896c86a7007456a4351807a076a1a2d37d007d0d0600e83408687007453843418d362c9219dc6610673007432d8b24865343940b6857f0b290c86017802913290c769a38f9c8637224c29a939e86274d8c2bc42698eee09a2187c00f26fd0c263fd856e860b237c02c42ef8d4e2c82174c3772b7e0efc1e082e9036e037a168c54700b10ab6347895e83b7076c00e82ac8563196c02c42ad8cb22c4a145c61d00560bac1be810b1e764caa13dc1030a6e22b20f0c49700b105660f0815884d313b4495424d820a0932118c2310d561a94680424399e22a94679423191f233e2000c01d000108962b79000808b033c497804483eb008c004405980b219641aa41c7844a00fa0a9d22308ae0a3413d8fc72ee9042e1be85e6810f1f142b0828a80fb) (ReplayFast.packedGroup 6 0x152402585f1003a09e42b788d115be2c341f385df073a02742619067014a20f4abe8219143e0e241218b171ac6167c2158b251a6211749388957030102962a485f1103613dc6b38d63087a102c2e583950336346204ec04b007a007458685df076501661f58058807b074c01e81190406096201ec0a5003a063401f801d15be0d440938af7098a017c1d6943914e21d1c13c87dd159e1c647238aad15fe352401e809d036a572c23a41e5879206d20c6c0a5031a04620dac6a30d4a06d439d418d80be0074093835106860b4c57b818d076a287a0c6c05f075a0632052c01d007e2a3c0f2801d014a00fa0f2c01d007e017c00e827915be096453888eb0cb607e40949033080e21741e483cb10822b3c586838d07d618ca036c01d15ed017e00e822300be287c0d5806d070e2bfa0e9c2790235017e02f806d03a617c40e78279003a29c459b8adf0382029c1a58219049a07920e9c05f003a01b40e7827914e22cdc56f81c1007e0d2c3a38b250cb604a40e996a90eb235420e9c279003a348417d81092396074c2b94227821640d202fc05f044506363a3818c80db01b4111c01d15a506ae0d5806d001101e62c481dd00f20e4a0bccdbd1dba05e475442118812154c75a41df8a1e407c02a81df07a2118c21480c4841f0d8c1fd828282d7419c1368510818b01e4141840901373c842e88ff280df18ac04d864f00dd026e02d801d0e521a7c04d8d0e80df18ac15e829100b61c5406287090e16468c0a794bb00dd031631582bd0522083c0b5805b003a1c5410880c50ef23e0c0558b9f20aa21120b5c20f003a05ac15e829104ee289c9d7840d0e56145c3a18226841f083c31582bd05220de49d787150e1a03141bb8319251e0bd406480dd0aee097a107c2bd052218ac02d928f0e2a1c3c89791a307460e9c17080ab2976026c1118dbb041e06a451385ab00ea2a0214cc56f09da451408480dd06da0bdc14c426d863615ba132c1390bd25d7a043c0871d65097e34f851684bb0074022424586d6144211ecfdd08163f7a11ccac507e62aea0c1cdf303060fec20480db1fba462c7ef41839e7a37cc722818322f23ac2114d3690b1d075673d8f2303aa3ae20e6c1f9025a341415e815504f906fe015837d04be0974ac6950e837b099416541bb94ea08c480990190826406a0dbc3f30dc106d638b81f8822729c41d6979d022506ae12c868f0141060638c8e90814f060401f40a1803a028459c82e3014d06061c58b3682af025c1e8413b8a765b22053c1bf014d03068b780312dfe10b406040a7814e025c02840a7814e055c0c0810b0276076c386831d07820f14018833d3075060603681810e121c2c381864c830301440ed80a702ae01b43868321078a420c9b984e505ca422c901825903d244ac3164157a09648ac050806d01b6076c028870d09860d3c1c285390a760f041e2924d024e4dcc6d983c926e207a40fc8d05042620dc5638d1127de3002053c72b014201b40048157014e0d3c028415785b60f141e1870b2ab5029e03680090276042c05396030369029e0ab875700da00240ab80a725ba04ec0858181020e06ac0dac243006106ae27d87610cbe34fc21a418181be082489981da82af08a411c413b86420d1c1e840a18142012a053d465037e0e741e8810b11ee0d1ca2240a1803a45d49da406d803a01b204ec53b07c901e62268ffa80a306fc1e9404781b6032c06888d88077571c3424003814e000c02880a1013a01e400e8755027609e401d8047079203240658ce0827701e400e80030219029e03c8003003a029c086c27907ad029e480807900060144050801d013a011e1a88279024e1d544688a71166e5c940fc80470d4a23b456983dd266a233439f950f067e4d62001c75522ca0604028809d014e1d64028809d00f2000a053c051013a01e400e875529fa582405388c7038209d40948d26814f01e402540a586ea0962028c0512205028603c80a6813b01e421b407d9b323bcc1fe8eec80a3007403c965906d201e482580510d360dc2028d04b014a0d9c1ae83690eaa043405e92b324d20bbc00b8051035602840db96ab00fa0272086c0a500f20d9c1b4801d0eaa055c05382ef28d65f3caa9813b03560434382807d25a602820d5c351039a0f741f14157839e0294470807906ba000e001801d070207045678b0d1a3a05748b68e3482771d5417797cf282a0272053c01d143d0296052807906b20da409d80a706ea3412053d04b014e400432d82c90c4e37fc1fd8ff0814f0d9c1b4869b0cb60b2431380a71bfe05567f8840b1ff104ee09682850d1e182a052c25900f3196432e866104160d5c327801d00061d542f88079039e08f47b29779053a440c90e8b33203a00041b28571036a497417786a108be45440dd911d0cca0c1c28e80a500ba04ec7598f3f1bea3bac4118ff11f4e30340f98de3056504ee00e808702ae4a1c60680190066587c6a1813b1bae09f46de8d7105fa210a09dc40b1e82358477640879b0a102c75a4079815e1984105864f003a000c3aa840302aa01e475980871d7217f4a8f92571d3e3ad429681f700ce102c6c287b305920b1c1608d1d1d5e3aa40de8d42810f10941fd8eb5017e361203cc20b003a0554001864f0cc202bc22f94011d6a021c75c84091b0a0b2423c905d27aa01e2043c6610416)))) (q (q (ReplayFast.packedGroup 6 0xc9288003015e16d400785b906f6000c05785b90e9e163496580012fae16d4599847904160294313864f02fe1c8c2c3800f015a437405395d303be02f46b88d851bee03a429080cf02f20c4c13b95ff23ea02c40a740cf8006043c057872304de033c20782bf1c56350c0d881ff065e0e442138240819f000c3a781bd158102f600180af0b1a161c3a7872b0b6a07ac9d680a503bd02b600180af0b6a36640568eeb08160fec7768ef10c9e12a2056cd99014f000c057858d0b6a193c0bf82112ba6029637c814c813f000c3a7820d23b61c4a02cc05913d2280202cc5e900b1027609c8b790bca2e2204dc09b013a380c1fa9010813b0fc42058e088137402470083fd200902666f98fe507fa0fd47ef94011fb9023eac283048103288c180808080db0a0c205809a80b317844ef404b82ca0fc463e40458c9e000a01ec3e71fed00c64538003800600c4396825c80630964001804b006201640228cef007a0cec036405984b2012c750803d12a5011612c8003003a080c022800280630cec2f882590006012c01880591d4201b6ab089a92a660a1c16b4059807a31aa018c00309da00f412e4003803a00c40018ade80630964025806d073a00c4047865512d204a40188059038229c412c865501320d2c08d4099806209640478655009601b41ce896900b25c240018d271a421b344cc408f8062023a02cc03100b2023e01e83ae80b3096404c809f2b5a10f4025806d073a183c3478905058607bc018809d00be1954b228381014a01641e6808f14e1016601e8003150e2ea45e380591769029601e800318d62b1c6658d1100b30fb41689033080e21745cd880b16ae01640fc409f806200f4086409d8756012a04cc031007a012c12c80990896195404e82b107ad0276025806d073a096404c844b00be4d8c01794d10caa027c32d872b162e17ec04e8304813f00c401e82590d1e0f5a04cc06d0486012c12c806d073a5dd402fc09302ad00c6025806d04b2115c750803107fe054c12c804b1d42115c1ff839d246a54cc34d833b005e0cac323898d0b0900c6036825900960e7491a9533067600c42e58199007e287c10c8d3a806301b4018827504b21a6c025845700be049c1ce92352a660d4416785b3013206e428c85410ab6130c40281c302a24d8cb208d0519362cda04cc259009601b41ce92352a6616cc04c403184ea09640258457073a48d4a999173006216cc4598099822e0e22018c00300621d5a036c06d007a04aa036c27514e2027c0368b370ec609640258457013209bcb2095ad03f24f64093406d966e1fc4036825900963a8450f88c30432085401f838102460a2c17c40998696096402587c70ec60c0c81980990a8206e204fc2e300622ce204ed0670765023e0948407166d00ee19280f5011d00c601e8279003a0274569401b83ba0e22001c3a90005001e6fe8fef08163fda001c01d164a195400180070062006c01e4031800600741d7401b8676172c00d400784b2001c0188003013e0294682812d007500c6001809f014a001c02581ab04b2115c75095df0d3604dc9e18287051a04d401884392535029601e874927320cec8b981ca813f000c00381f9003a012c04f803d06765c5c06b8371026e115c34d81452536130c1a28127158a08e40568c9a813f000c003804b013e16dc05286630096115caef869b02d60b1c0e640a58096027c2db8003000e34140968224813f000c0038d05025a006c12c803b8cb6089200dc04b067600ea001c04b0542000a003c339000e1a3c0894007a426012c003809f0036172c01dc0890cc5006e003804b055a198a003c04b04ea029415082750036001c331401b84ea19dc2b7804b014a007400d835d06ce587405e82fa803700f402582750cee15bc06780a5003a00ec00d82350cc60c2cb8382fa8037006c0528417007a442406d80dd00961c7433195c703f644741db82eb0e1e58e411387ed00f6067a01dc2750096006c01e80cf014e037c20b9193007644741c486632d923caa06fc04b0036029411f822d0332067406f8181072a198c15496632b51029e025801b04ea00f406780a5014e08fc11680df03020e74220858f26d258e40cb82a8830300f4b6485150cc5029e13a80a5082e5f4401e91930096198c01d82b11e56447425540a58006074200dc04b0c36029400d80a70b6e0bc401e81810576063434181b5061e303a0dac6b70cc5063600d804b014e16dc052861b03020aec089418184b6121402381138d1a198a053c04b0afa163c053804a8037006c0168029005e0074025800300020f64306803d0e3a1c04ab881ab1026029e2258258814b10ac025857d014a135c01e8886814b241c00140a1837e0e74130409d803a044c12c406d8682028202fc36b1e56183c344833f0c5a091428c92930142225201ec04b003a2c34036874900be0274839823502824e4401e8395087e49a4208403d8bbe00f204ec05f013a0e7413c801d007a17c4053806d164a47140e097091a4e15bc22185b70b1d027600e937d0079017e00e8af700be216c3ec809d070200f42d3806d0e9217c413c801d166e029cabe821311c22b3c84d83c91195017e036805f20e502760369073107a017e00e827900be2cdc42687df00da1d241d68259238a1a3c53881272872514c0f2866a80db0ce401e81d300da) (q (ReplayFast.packedGroup 6 0x90e81d8002848300047b040ed800203b20a5c0010295051e0008146847f0ae4001423980021eba11ac96f000502ce0598002845b0004b164229800221fa113c001096d089600087c881ab000406a422380024d7a10cc96d0005085e000975c842b3a94001421380025bba107c0012ca10836b258002841759240014203800245fa0fdc00114e907e6000875c83df00044d241eb80021e920f2c0012755077e0008a4283ab0004a7341d3a752000a0e8d055000507369478002839700048da41c5800250ea0e1c00125f907060009404837f0004a0f41bda772000a0dcc863000506de000924c836b4e0c00141afa692000a0d5d31f0005008e0118002834f242400141a3a4d6000a0cfcec9000506660009064831b170400141858b7e000a0c0c743000505e63a6800282d71c8c001415d8e3e000a0abc7150005054e3888002829f16d4001414580022faa09ec00106a504ee00083f8826f00041b6413580020fda098c001049d04ae000824a8253000456e412780022b22091c727000504760008bfa82371c9400141178b72000a089c5b100050446a438cc8821b32f42f08cae81d700044aa40e78d72056a06fc00123a5035eb2a8002819f0e741148440817b000c07580370cb201cc22f82690ed502c61608d4281534e9c16f83be810b036c06580dd0109029e7a08dad08163cfa044d401303101e603c80a706f602c410a80a9161e0114597833b07d602240018001161e2cbc1f5837b07da092c16a85b1090a3fda054c0010006029c058827906ae092c327833b00060d5c01f837b042a25e44b680bd161602a459540bd80060d5c01f87430e220fcc90885f9107e0f243b1873b0d46000c1ab81b7007d02c60018001014e0dec03c835315c20d5c01f824b042e011456d833b015b000c4b680a987d63d02053c0032976000c03c8659164d02260548f4080f3000c32e8003015a16c40538089160a000c05380ad0b620cec2f480b100f21102058c0030b6240ec382858f0112000c2d8874d0c0607c41d940ad807e17940988002814f0004001833b014e1d342d880ad015e09e428f40afacae000a056c003014e0cec947865d0cb202b457982d1164502b60228acb163e000456c80ad1645029e001833b007e029c2dc865d0ade071c32c8fff07ce2c12056c3cf2c79029e13c8001007e0dec10b824b0ade071c7a240a5895a000a03cc00300021d3430181af0c0d01de0e2800280a73db421e8dbd00a60fec2548f7080a73dbc7b6840b1b79000600e80012275006e6c284091d69003e2f485e11499000600180530036000400788a10a1e4942007c0030002014c00d874f24a2410418883828003000c02980af0b720004258858d003616d4007820b04f205345ad856f14464b040d383608003000c05785b5001e16e403b86590cba2c8c1bd8003015e014c2c6801b0b6a003c2dc820b007e0fcc0528001023a075444c4077800601dc13c80af0b6a003c029864f2802006c2dc820b00f200fc50e833516562c2c10b83eb02ba3d048b48eec814b3ae40c2844e80f3000c05785b5001e082c01f83f31aad01de00180af0b7216d4007837a80d319640014053800602bc2dc80530592006c105874f083e09cc20c4053800602bc00d85b5001e16e410580530cba01a45ad8a2306520d82034c0030c9e02bc00d85b5001e16e4054830480a7000c03c8069015e16d432785b9001e006c9a384830346007c105874f0cb2495c00086b100ee0c14029800280f3000c13c80af0b6a193c2dc800f00364d1c241820b00f1027e35883bd059501a600180af0b6a193c2dc800f00364d1c241820b00d2197403ccb5b060901a600180af0b6a003c00d85b903460004001874f0836000c3a780af24ae006c32785b5001e16e400f86590d6201dc1ac8367268e120c03483db00f20c14042d0ef076501e600180af0c9e006c2da800f0b72007c3a792570cb21ac403b806907b64d1c03c835906ce45b432e848304160c142b790ef29aa04441bd8823015a0214046d50f050502162058ec680d3000c05785b90b6a003c00d93470c9e120c8848069060901e6928800280ef588420b40698006006c05785b50b72082c3a7806908d215dc5ad9145080101a600180af0b6a082c3a780e727da43a4034979680bf57e41844025890a0c1200dc0030e9e02bc395864f014a16d42dc820b0cba2ccc00d821f126a023416482c70582021405f949f000204f42be93e9073a575c3b094692bf24ef41dd856f00060c54105864f015e16d420181ad1a86009409d805f066201dc7768ff5054e3f1203bc63104c9017e7f89001084a3fe2012c30d153e178454c401b80061d3c0578b330e461974395864f014a16d4105801b00be009403c84a90ade15dc28691652bf2410427f80dd00ee0a6c20c841b057e0b1425781dd00db01b41b140798006017c10580af0b6a029432787230e9e2ccc00d800f060a120caf8962b2a0257e403c841b24ae0ee445e4079800616d4182906703ba083c03c40258006193c05780a50b6a082c013802480bf000c05787230cba193c05285b50b72082c00087a3004b0054012802901a226ac964892d24b60a3a00dc0030e9e02bc59985b9073a006c02f80008037000c1ce805f015e1c8c00d83b327723a8a00dc0030e9e02941ca801b08360eac04f8388814b) (ReplayFast.packedGroup 6 0x7c01083fd0046069400880bb03e2564c04683b2804701a41218705003a065c1068afc804301a419d8007003e08bc11b85f102ea3bb42cd8021032e3ad4a61879b0ff216b2010c06904f200740d28df707ea3fa405d81f12b263fcc1d985d12a1e3c8200fc22f046e066410580bb002237dc1fa8fe880230fc41fe8df4800f08bc11b833b00d23fdc00f80110332082c05d80068023019c19d80451de608042cf81390862004200fc33b04f201a400e906f000e02ec0f895931ffa0ecc2e8950f1e4900467798175034a3aec16382c1021e05847b98d430f2609540218010800335646ab80d70676104c022801f0582350c1648003032e06440ba80010e52048c38284850b223bb475a8fc500be043c07a83230a460942000c33b0826011400f82c11a86000c0cb819102ea09e40e880012326273c010809b1f523bb43cb8eb48043011419d848480030cec20981e1008a007c1608d43058e0b240018197032201ec07f802102ea01a40e88001004602248bb84811d663f747758f6d084206c2011c09b065e026c7768ff91d6a3f141c881ff0a4a0282000c13b11a600041bf83171f060022010c003067601a40228279003a073492d8d57003e077c0cb82c110fa045200fc01f1bfa0fec2048fef23023fda00fc1e107de104c6fa91811bed000e19d804504f2074400e84850046007c010814b0496273400180cd0412081c05a802f056e52e4b6c809c8007092c095833b00d201140e8801d026208b40ea80c300060d7c05a82b701163b848b482cb030e02049d7805900a1008601180d6803f008c0678023015e007400f81e50169007e01081d10482092c011804506761214034827922d2035400f810501fe0adc165835f0192013402b858b0726030c44d94f31ccd0356120824b22020e240268479293e165a026c0d500990086011804506761214034827903a2007407381cb015e00148b4802101bf070406f4021875607440e58d570042226c31e80f707821c342c78591024a41bc06240f7840a07740ea81868043006401082e52405039e01180cf815e04aa011c33b04f2496c869817902461c1403b858f0a12008a040c1d1027601a4022801d01923b8404040c983a2061c0fc8098815315dc2998392814303d415a409b9fbe104c7f2402f84de00ba026c09b009a0fbc2098e028137381c80783fd202d01367048409202100be1af82c700d20b04017863502760132017cd5704f200bc6ac84131fd100be096842503c208c4815402784f2007400f913a803300bc013801901cd017e1f38232809b07ac0269011202e1094804404d809a403c1f89006809b07842099004803f013400e805f0882074400f805f08820504013804d0206000c0e9801d016a00bc065847f008a031c015816d01ee040406481c1075601a406783e126120a6c163809b04b607640f7409b839239547a68aa880bf01a402f919501361a7c3488729009a040c00181d30192074409187070e06055c11182c7058211f204dc019004e00ac065802f009a040c02f919501ee145c0f1916f0006040406481d1013616440f6817b051602840228f96814307440e280c705ce00bc065847f009a03dc001802b04c607f40d58b9f02e608ac03f81c9147a38a44ac409b80be162c0e88019004e00ac065802f009a040c8ca80f70a2e078c8b780c901364e9c17582730c6e3e5a04dc04d00060074063802b07c603dc0f4801f80fe007a02fc04d0206000c0e980f7003a163c38281231aae0a8c0e3404d8006032c063802f005600640228481031601dc026809b0e521a3c348810b019e118ca87803100be0d7a04dc279031601341758019004e00ac8b780450192026c7cb404d84f201a40d480450196032436a819f0316006403b801d0006031c01580a122c205cc0548151009a11040a49195044a0162054c02f004e006405481f502b6089435041a9808a032c050823f0381028603b8259005e0064013818b274e000c01581570556473c16581a902820282139c02b004e00648b782eb0d0909be034958484b30424065802f008a12046ab8d5907de104c6fb4223805e006401393a7018e032401581b70446543c175829a8317062c00c802f004e44e40ab81a3055606040e283a2844b159c0e941bb82a60604101418b818e000c8b0802b02e6062a06ac2250bbe0352083cdad08123d0207cc5df0231026e0c0872a8007041c07f80cb018e00bc0138019003a026c23f835f00d2118c00181530302098412c825d025657e41014003820e03fc01780cb013611fc1af8019008a01a42318279020a03e435e81bb0e52057428b826f05561e8c00182ca84df03fc08280cb038209bc017802b00323e0c9e481e308820e748ed81da8377041c07f802f019611fc1af8019008a01a423181a304e6041c03482790346070435e80c902461c1c38192810446068c0dd4273808a03fc082826fa05e1bfa04dc10701fe032c01780692b0a11fc1af408183d6026a000c0011dc901be0008080800701bc001426d8002111a0ddc001037509a6000829884570004115426186ae000a12fc35500050976166800284b7000414a406b800201aa0fac1f500050966a5d8002849f0004217424d80020e7a125c00128c503ee00080fb0005038600080e1000502d605a8002848b000418040d381a6000a0f8c1f10005))) (q (ReplayFast.packedGroup 6 0xac04582b702660c12013c01d00d209241654017801e45a48b6927103ce003c0b7802d02e2036c00093e9023649c400f833b08fe005c51195032822044c0ed9173011601b200bc00f02de00b40b880db067611fc08f800127d205ac3879271003e355c00b8615100a006606283d0802f003c0b7802d02e2036c19d847f004e005c01580d900020854035811f23124fa40b5870f023645a48b69271045601a4846801929f21caa013c0010236003c0b78171002e031c05b90410171007e00780010676007a010c483090a00b406d8172803f0654a72400f80d205f4000801d022e0dec0008117029e009c39680450042007400781bf01be1214017801f1db241bc182401f9aae00040a78117037e121409581cf0e5a084413c814b006224d482e8019003e397a018c9bd0e5e37fa017c001022e00840a7827901d9003e0008117029e009c3968021005e00c425d84b1072a003c2f48221027a0f3c13c826d1e79003e0008117029e00bc01884bb004e00842588395126a00f471a8e9303ae07b4007403d800200bc01884bb02ee34a2018cd57008a000408b814f005e02fc49a82c105920b1c6a196b3006234b469d81771aa600042c68d28806301942128eed1e8239dc7e28f6f03e613d4020832305fe201c20a886c805f00740008117029e009c396804521ba3b64411802f1aae0c141fd8485252e37fc113872f030500be13c8001008a12a400e8117029e437476c80270e5a0084099826d050a29b4001402782fa0cec010803d04f200740178001022e012c6ab856f01da00c40998181008a01340699041004e0d8400081170302054c00e8589013d0136010833b007a09e400e802f0096355c51181ba809709e457240438b8a0002018c27b035d00be000802f022e05f2017c381067600f4022821900620fac0178021000200740ba85c5008602b410d803e808705d400080e101f637dc6ab83050b1a084201ec01d164d00c6022801d163d00be09e802f000200740be811706f500be00e9851024d009e084813680472a641f98a9a804300040898076803f10947768e7703fe03a47dc852305821dd40978d4280333f742128fde800708f46f9400186760004059827900d2068c0018d570ade1ca4960801d016a074403b93cb004e15dc04280f902190006000804503a204f400f8019028a179408e4019800204f41f5801f0006355c000813d008a547c01e8118801708c47fc400184f2074400081c10006355c113826d02f2048c382857325f2163c82083c90032000c00e840714cd00060018d5700020114a8f800b0096008401184b1005d008e010807b004500be7ee8fc3080a3cfa011c0031aae008408180452a3e0004005816518fa012c034827903a200c42bb8023005e0b0409c8d570a6614dc0868d43010a0e4c318815d0e1a468c7f8402f87ce0462011c0031aae00840818279000200c4022951f0016059463e806903a2048c38280a90b320432010c0031aae000413c802122c2288c0bc8be0804300040058c7d00425f6401889cc8043000463e80031aae0114a8f816507fa01a45e489e10b3a5a946c9400b85920d240018d5704f20afc00f91450a3a00040018d5704f2288c8b0887917920114a8f82710032074404c807d1a86051c0ff800b065e099c10e86e6803f000401840198006355c13c81d1003e09b400c8023004200bc02f8c76805f09e40e880691fca0f3c680402384f20cd2010c0031aae09e400f8a2303a209b400c80450112591c0108b8716e600bc5bd402183a209e4011804500420f3c08c8cc9005f0f9c1f58ff68047000413c8fe51e7a07242fa8cb2804304e42248d08803f011413c801d165601dc13c801d003e0fac585401f82f2048c382858f0006355c022951f00023d047fb801f02ea06242588df6803f05e4091870504f2074400e836f037201e450e401984f2007409440038a8200040018f470c0a00462fb81188007150400086050005002600e81c6800f0ec411940038be60462000c0770006000419d8279000e068c0598729037e085c00f91ff036a00246ab80110582077c43e40098e12034429b85330ade1a0c4cb823b0a160aac03a857f0afa21ec0044011882610246fe40078006000419d804503a2089c22280070132096c008801f014a0064a04401f837e050410b40198002111400881d1044e036c19d8069014a1c1c00c80bb0282007c06b950f0109007e0e8800101b606da00cc0cb04260f02008c591034a1c1405281be800f0744000822700060cec022808901a201a483782c9058e013c2c88597232a1c14052821700325a9c12d807501362af46ab400380220cec003800307de078402280890002147406581d11fd237dc23c906f05920b040ba81911d6a16447e28d4310fa3bb408780f50646089c14981ff1fbd004619d800700060fbc0228089000207441c78227088a3bb46fb82c129d5000e003833b008a0224000806903a2355c29b8003071e089c2228ff91fbe3bb4397859b1979000e0008d57010a14cc29b833b04f2001c022808901b603440e88ff91fe617447908011034602cc39480ed042e15bc07c8265170a47fc0da823b022209cc35480028023074411384451fbe3bb43979152800f0cec02280891fed000e3528cc48003000c19d8069008a09e400e800124b608dc1178485000e) (q (ReplayFast.packedGroup 6 0x1a4002400b800e098402140098a6e06ba003c003000e01a411a817c800f0114001838f0002003c0ba818d022e09e400380690012002c6ab840901de004ca00845f1dda13b400b8ff9025a006c3328523040201cc14b8769063e1e443fb86d902be14ec00684c91fe5005e000800f031a001c03480090016004ca008d570a4a000c000818d08123bb4077811702ea0e3c1008017003643fc14b8f21065a09347d4401b811656146ab840900e2000400e8033006e00d423280ab1cce006c73b81590031005e6ab852501de00040c6840902ea000c1d08fdf057a0ccc01c8f6e8027355c0778001031a0fec001807102ea055c1828eeb090a56d4af8851d1fe20ddc127820107423f7415e83330072014a005c0090002003c0c68007023609e40ba84a90ade04cc142800b02aa005c0d98012802f14c42b784ed00c201c4134803501c646f43b4876b0eda1e443bb80a3039e091405380171dda3f1410082a4802f000c1c7840b1dd6167cacd40139cea102c73b400b8002063408d801280130004007818d023609e4004800b00270534395400b801209e4000800f031a04cc142856f09da12a40c9818f000e01c4034811b014e021cb4287690ed61fdc3bb892b0026005c0058fe91cee1994aaa90f11fe5005e20581b31ce9004e28e85310aee03f473f40098002003c0c9818f000e01c40c6800302ae355c1fd80ef00120c147598f3f090a57c4b42851d073256ac3b68d4305123f72004c0070002003c0c68d570812064c0c7800302ce05a40388069022e05d40ab940108be041c00d80bd1cee015428280ab23460ddc00b4007800609e4000800f022e063400386bd025a4a5c0048069003e063c0c98d85002600842bb86d9139e413c18282af059656143dd805b0105008600e85372da600fa009c0010326063494b81170006055c8c995ab0a6e0c1422f91a309da0154009401f8002063494b80031bee14b40348279025a199408b8175071e3664100859f02c604e43c987950862204400f9193108a14dc6fc83050286132200fc00304f237cc1d082af057e0a1436c8de51aae14ec01d8df88013000c0ab8279001e00040ca82c1295621f41d08397049e464a003c007058e001c13c8001001e045c0c681751bfe01a415e82c51bca00846cc801f0012037409980248043000c6a1832300ca055c88f8dff0a6200040c6838f02d2064c6d680f103ee09ac123881104fa419c0bf84832be2547c6fc8df508420ddc6ab84ef098e0f8c1404007800609e4000800f031a05d41c78007059236f46ff811b057e14c46a1806504aa0cc414f87b90f6e41b401081931b5a07dc13380f301ca355c6b881b30add00860018157071e3664a55887d074243841cb83370386369a003c0030002003c0ba838f000e37fc7e68f75032a066c77a8ebd05e61e6486782ed0161001e0348001001e06340018157071e001c1658de50a620abc193801f03260e641cd8dad2be237cc07881f700ba101412987eb07a9007e001815704f200040078117031a05d46cc80090462199400f84852be228d4183804701b60ddc3498022803f000c6fa820100c614c41c783051bee15bc211859f09da058c3c98795102224442648d712aaa37e2004c20100c60c9c2988003071e500422f8df70b3e058c3ca891104ce35c428586fa800f001c00482f7001e01fc000819d032a000c0ab8279031a0e3c1608d43295621f41d08331072e093c08c85771e62355c8ee894f083a0fcc83c40098122003c03f8001033a01ec0ca8069000609e402487b300120b0401040098006055c00482631d2a1abc1bb874101820ba2004c00302ae52ac43e83a1072e5422003c00f000206540348279031a001c17b81ad004e355c004809500fe01ec00081950006055c0154007801e01a413c8001031a007c003802d291615ba016c00f000e000413c8117031a355c004869f2b7a0f1c28b4007812a01fc000807b032a000c0ab8279022e06340038027005700ac74a95e9223e0682015c00302ae000408b818d06ee47ac8d183a5074e144c1f4928b09a61aba013c00302ae09e40998a2300460ddc16083a68047000c0ab82392a29007e007800104f2045c0c68315003e001e2b78d57000e008a00fc00f00020654034800304f2007c1578021a9564a04118401f801e01fc000819b00f606540018279031a007c4d5823112061a4434394730242134c9b2401f801e09e40008117031a1e7c30b8230802700040c68d57020e05d400f84092da6004c6b8401f9cee17dc0094017936a0062008c003003a087c002400f80d20cec001801d001e2524002400f8006007400780050bd224a2007c0010b8a000c00e838901260012001c2790002046c0b5800f002e06340228021003e061408b8193031e49c40348027005649840088a23026601bc3f6811f01161c3c8469221026a080c0fd80028023003c0008017031a0114010801f1aae064c0838185002100ae0078001002e06340228021030a045c00f961913a9009e034802d00d2003c0008017031a0114010802b030a045c00f801d004e0b2c0b9827f14464d6c182402d8002003c00b818d008a008400f8185022e08a40758173228a022c182402b808a003c0008017031a04fc0c28117003e01a4015817301b2288c04782b6805701a40008017031a04fc0c28117003e) (ReplayFast.packedGroup 3 0x33b00d2007457e80050006000400e811704b90016002800704c209e40008093002a00a404b80c301a215dc03480ab08ca045c008847f00310016003826104f200140488097018603444d585771aae0c3448983f3122d0016003825f001a0c1400480fd000e098413c856f0002001408b801d0016146434d8afc8017001c0c094108013000c00683050016001c0048256801b002c0028001032a001c001815700f601fc1608257295621f41d381bd0876083a005c1a7000d0016002800b012600a404b80d1043e0ecc23f806c800b001c1308003003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39774 : (runProg 6 (evenMask 217) (s39774,get4 s39774 0) p39774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 27] [57] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6229 := (m.poolC false [10, 54] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h84 h92 h94 h107 h110 h111 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R (R u58 (R Z5914 u28 28) 58) u92 92)
  have u47 := (R (R (R u58 (R Z6557 u28 28) 58) u92 92) u111 111)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s39774 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R (R Z7762 u28 28) u92 92),(R u1 Z4 1)⟩,⟨(R u47 (R u7 Z723 7) 47),Z4888,(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1605,(R Z5652 u60 60),Z1605,Z1605⟩,⟨Z2500,Z6848,Z2500,Z2500⟩⟩,⟨⟨(R u84 Z186 84),Z3947,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z899,Z5221,Z899,Z899⟩,⟨Z1814,(R Z5765 u42 42),Z1814,Z1814⟩,⟨Z2764,Z7001,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z366 71),Z4468,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5382 u26 26) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1954,(R Z5861 u50 50),Z1954,Z1954⟩,⟨Z2928,Z7266,Z2928,Z2928⟩⟩,⟨⟨Z555,(R Z4792 u26 26),Z555,Z555⟩,⟨Z1282,(R Z5494 u50 50),Z1282,Z1282⟩,⟨(R u121 Z2126 121),Z6732,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,Z7557,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,Z7808,(R u65 Z26 65)⟩,⟨Z780,Z4952,Z780,Z780⟩,⟨Z1659,(R Z5675 u107 107),Z1659,Z1659⟩,⟨(R u116 Z2587 116),Z6874,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨Z268,Z4092,Z268,Z268⟩,⟨(R Z940 u20 20),(R (R Z5268 u42 42) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1843 u52 52),(R (R Z5786 u42 42) u60 60),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2821,Z7073,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z428 65),(R Z4576 u42 42),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1132 7),(R (R Z5404 u26 26) u50 50),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),(R u58 Z6057 58),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3103,(R (R Z7355 u28 28) u92 92),Z3103,Z3103⟩⟩,⟨⟨Z594,Z4823,Z594,Z594⟩,⟨(R Z1388 u92 92),(R Z5519 u60 60),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2213 u41 41) u59 59),Z6759,(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3449,Z7636,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z802,(R Z5000 u60 60),Z802,Z802⟩,⟨Z1739,Z5699,Z1739,Z1739⟩,⟨(R u116 Z2649 116),(R (R Z6922 u28 28) u92 92),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4271 u26 26),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5304,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1866,(R Z5811 u107 107),Z1866,Z1866⟩,⟨Z2860,Z7176,Z2860,Z2860⟩⟩,⟨⟨Z479,(R Z4675 u50 50),Z479,Z479⟩,⟨(R u71 Z1172 71),Z5424,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,(R u58 Z6333 58),Z2030,Z2030⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7446 u28 28) u92 92),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z641,(R Z4847 u60 60),Z641,Z641⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5576 u50 50),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2288,Z6798,Z2288,Z2288⟩,⟨Z3519,(R (R Z7688 u28 28) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z847 65),(R Z5054 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,(R Z5736 u60 60),Z1760,Z1760⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6975,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z334,Z4344,Z334,Z334⟩,⟨Z1056,(R Z5351 u26 26),Z1056,Z1056⟩,⟨Z1914,(R Z5839 u50 50),Z1914,Z1914⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7227,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z515,Z4748,Z515,Z515⟩,⟨(R u84 Z1221 84),(R Z5462 u60 60),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2067,(R u58 Z6601 58),Z2067,Z2067⟩,⟨Z3328,Z7508,Z3328,Z3328⟩⟩,⟨⟨Z683,(R (R Z4870 u50 50) u107 107),Z683,Z683⟩,⟨Z1585,(R Z5624 u107 107),Z1585,Z1585⟩,⟨(R u47 Z2404 47),Z6825,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3593,(R (R Z7735 u28 28) u92 92),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,Z7772,(R u1 Z12 1)⟩,⟨(R u71 Z739 71),(R (R Z4892 u50 50) u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5661 u60 60),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2504 u110 110) u111 111),Z6852,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4010 u42 42),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z904 84),Z5234,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1818,(R (R Z5774 u42 42) u50 50),Z1818,Z1818⟩,⟨(R Z2770 u125 125),Z7017,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4506 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1108,(R (R Z5386 u26 26) u107 107),Z1108,Z1108⟩,⟨Z1962,Z5867,Z1962,Z1962⟩,⟨(R u121 Z2961 121),Z7273,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z564,(R Z4798 u26 26),Z564,Z564⟩,⟨(R (R Z1338 u92 92) u122 122),Z5502,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2166,Z6741,Z2166,Z2166⟩,⟨Z3388,(R (R Z7590 u28 28) u92 92),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3721,Z7826,(R u65 Z30 65)⟩,⟨Z787,Z4966,Z787,Z787⟩,⟨(R u65 Z1689 65),(R Z5679 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2599 116),Z6892,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z287,(R Z4116 u60 60),Z287,Z287⟩,⟨(R u84 Z944 84),(R Z5278 u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1849,(R Z5791 u107 107),Z1849,Z1849⟩,⟨Z2830,(R (R Z7085 u28 28) u92 92),Z2830,Z2830⟩⟩,⟨⟨Z440,(R (R Z4600 u50 50) u107 107),Z440,Z440⟩,⟨(R u7 Z1141 7),(R Z5408 u26 26),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u47 (R u7 Z1992 7) 47),(R (R u58 (R Z6129 u28 28) 58) u92 92),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u126 Z3201 126),Z7362,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z598 u92 92),(R Z4832 u50 50),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1392 u92 92),(R Z5540 u60 60),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2251,Z6771,Z2251,Z2251⟩,⟨Z3470,(R (R Z7645 u28 28) u92 92),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3787,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z806,(R Z5018 u42 42),Z806,Z806⟩,⟨Z1744,(R Z5703 u60 60),Z1744,Z1744⟩,⟨(R u116 Z2697 116),(R (R Z6936 u28 28) u92 92),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4291 u26 26) u50 50),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5314 u26 26),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1894,(R Z5815 u107 107),Z1894,Z1894⟩,⟨Z2865,Z7183,Z2865,Z2865⟩⟩,⟨⟨Z483,(R Z4692 u50 50),Z483,Z483⟩,⟨Z1182,(R Z5429 u60 60),Z1182,Z1182⟩,⟨Z2044,(R u58 Z6469 58),Z2044,Z2044⟩,⟨(R u126 Z3294 126),(R (R Z7452 u28 28) u92 92),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z649,Z4856,Z649,Z649⟩,⟨Z1553,(R Z5586 u60 60),Z1553,Z1553⟩,⟨(R Z2292 u107 107),Z6810,(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3534,(R (R Z7692 u28 28) u92 92),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z854 65),(R (R Z5199 u26 26) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1764,(R Z5750 u60 60),Z1764,Z1764⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R Z6982 u28 28) u92 92),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4368,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1064,(R Z5358 u26 26),Z1064,Z1064⟩,⟨Z1922,(R Z5848 u60 60),Z1922,Z1922⟩,⟨(R u116 Z2905 116),(R (R Z7248 u28 28) u92 92),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z525,Z4773,Z525,Z525⟩,⟨(R u84 Z1226 84),(R Z5468 u42 42),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2073,Z6714,Z2073,Z2073⟩,⟨Z3351,Z7518,Z3351,Z3351⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4875 u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1590,(R Z5632 u50 50),Z1590,Z1590⟩,⟨(R u47 Z2413 47),Z6832,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3610,(R (R Z7741 u28 28) u92 92),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,Z7778,(R u1 Z18 1)⟩,⟨(R Z754 u111 111),(R Z4899 u60 60),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1641,(R (R Z5666 u42 42) u50 50),Z1641,Z1641⟩,⟨(R u121 Z2541 121),Z6858,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4024,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z908,(R Z5248 u42 42),Z908,Z908⟩,⟨Z1823,(R (R Z5778 u42 42) u50 50),Z1823,Z1823⟩,⟨(R u126 Z2806 126),Z7039,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4524,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1118,(R Z5390 u26 26),Z1118,Z1118⟩,⟨(R Z1971 u110 110),(R Z5872 u60 60),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3045 121),(R (R Z7297 u28 28) u92 92),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z577,Z4806,Z577,Z577⟩,⟨Z1358,(R Z5506 u60 60),Z1358,Z1358⟩,⟨(R (R Z2185 u110 110) u122 122),Z6748,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3422,(R (R Z7596 u28 28) u92 92),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3750,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z794,(R Z4985 u50 50),Z794,Z794⟩,⟨(R u65 Z1698 65),Z5686,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z6905,Z2632,Z2632⟩⟩,⟨⟨Z291,(R Z4216 u42 42),Z291,Z291⟩,⟨(R u84 Z950 84),(R Z5286 u50 50),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1857,(R Z5797 u107 107),Z1857,Z1857⟩,⟨Z2849,(R (R Z7128 u28 28) u92 92),Z2849,Z2849⟩⟩,⟨⟨Z467,(R (R Z4614 u60 60) u107 107),Z467,Z467⟩,⟨(R u7 Z1148 7),(R Z5412 u26 26),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u47 (R u7 Z1997 7) 47),(R u58 Z6213 58),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z7401 u28 28) u92 92),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z621,Z4837,Z621,Z621⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R Z5549 u42 42) u60 60),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z2280,Z6785,Z2280,Z2280⟩,⟨Z3495,(R (R Z7651 u28 28) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3809,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z810,(R Z5036 u50 50),Z810,Z810⟩,⟨Z1752,(R Z5707 u60 60),Z1752,Z1752⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6942,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4308 u26 26) u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1028,(R (R Z5330 u26 26) u42 42),Z1028,Z1028⟩,⟨Z1899,(R Z5821 u60 60),Z1899,Z1899⟩,⟨Z2872,Z7195,Z2872,Z2872⟩⟩,⟨⟨Z487,(R Z4724 u60 60),Z487,Z487⟩,⟨(R Z1205 u20 20),Z5436,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2052,(R u58 Z6513 58),Z2052,Z2052⟩,⟨(R u126 Z3304 126),Z7461,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z653,(R (R Z4862 u42 42) u50 50),Z653,Z653⟩,⟨Z1566,(R Z5606 u60 60),Z1566,Z1566⟩,⟨(R u47 Z2310 47),Z6814,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3548,Z7700,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z5206 u26 26) u60 60),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1773,(R (R (R Z5755 u42 42) u50 50) u107 107),Z1773,Z1773⟩,⟨Z2748,Z6988,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z342 7),Z4392,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1073,(R Z5362 u26 26),Z1073,Z1073⟩,⟨Z1928,(R Z5853 u50 50),Z1928,Z1928⟩,⟨Z2914,(R (R Z7252 u28 28) u92 92),Z2914,Z2914⟩⟩,⟨⟨(R Z544 u107 107),Z4779,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u121 Z1268 121),(R Z5474 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2078,(R (R Z6721 u28 28) u92 92),Z2078,Z2078⟩,⟨Z3357,(R (R Z7526 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),Z4880,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1595,Z5637,Z1595,Z1595⟩,⟨Z2454,Z6838,Z2454,Z2454⟩,⟨Z3617,(R (R Z7747 u28 28) u92 92),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,Z7790,(R u65 Z22 65)⟩,⟨Z774,(R Z4903 u60 60),Z774,Z774⟩,⟨(R (R Z1654 u92 92) u94 94),(R Z5671 u42 42),(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨(R u121 Z2548 121),Z6865,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z247,(R Z4060 u26 26),Z247,Z247⟩,⟨Z917,Z5261,Z917,Z917⟩,⟨Z1831,(R Z5782 u42 42),Z1831,Z1831⟩,⟨(R u126 Z2813 126),(R (R Z7058 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4548 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1126 u94 94),(R (R Z5397 u26 26) u50 50),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1975 u110 110),(R u58 Z6009 58),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3057 121),(R (R Z7333 u28 28) u92 92),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z585,Z4813,Z585,Z585⟩,⟨Z1381,(R Z5512 u107 107),Z1381,Z1381⟩,⟨(R u47 Z2194 47),(R (R Z6754 u28 28) u92 92),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3428,Z7614,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z798,Z4990,Z798,Z798⟩,⟨(R u65 Z1704 65),Z5692,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2644 116),Z6909,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z295,Z4240,Z295,Z295⟩,⟨(R u84 Z997 84),Z5295,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u116 Z1861 116),(R (R Z5804 u50 50) u107 107),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2855,(R (R Z7132 u28 28) u92 92),Z2855,Z2855⟩⟩,⟨⟨Z473,Z4636,Z473,Z473⟩,⟨(R u71 Z1165 71),(R (R Z5417 u26 26) u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),(R u58 Z6305 58),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3258 u111 111) u125 125),Z7438,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z629,Z4842,Z629,Z629⟩,⟨Z1485,(R Z5570 u60 60),Z1485,Z1485⟩,⟨Z2284,Z6794,Z2284,Z2284⟩,⟨Z3503,Z7662,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z823 1),Z5041,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,(R Z5718 u107 107),Z1756,Z1756⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6955,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4334 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1046,(R (R Z5346 u26 26) u50 50),Z1046,Z1046⟩,⟨Z1905,Z5831,Z1905,Z1905⟩,⟨Z2876,Z7203,Z2876,Z2876⟩⟩,⟨⟨Z491,(R Z4742 u107 107),Z491,Z491⟩,⟨(R u84 Z1213 84),(R Z5448 u50 50),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2057,(R (R u58 (R Z6553 u28 28) 58) u92 92),Z2057,Z2057⟩,⟨Z3318,(R (R Z7491 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4866 u42 42) u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1581,(R Z5616 u42 42),Z1581,Z1581⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6820,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3574,Z7714,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3915,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z892 84),(R Z5212 u42 42),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1792,(R (R (R Z5759 u42 42) u60 60) u107 107),Z1792,Z1792⟩,⟨Z2755,(R (R Z6995 u28 28) u92 92),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z362 71),Z4412,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1077,(R (R Z5374 u26 26) u42 42),Z1077,Z1077⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5857 u50 50),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 Z2921 116),Z7259,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z548,(R Z4787 u26 26),Z548,Z548⟩,⟨(R u121 Z1276 121),Z5489,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2082,Z6725,Z2082,Z2082⟩,⟨Z3375,Z7534,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z4884,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1601,(R Z5642 u50 50),Z1601,Z1601⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6842 u28 28) u92 92),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3633,(R (R Z7753 u28 28) u92 92),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R (R Z7765 u28 28) u92 92),(R u1 Z5 1)⟩,⟨(R u47 (R u7 Z725 7) 47),(R Z4889 u50 50),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1606,(R Z5654 u107 107),Z1606,Z1606⟩,⟨(R (R Z2501 u110 110) u111 111),Z6849,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩⟩,⟨⟨(R u84 Z187 84),Z3976,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z901 84),Z5222,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1815 u107 107),(R (R Z5766 u42 42) u60 60),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2766 u125 125),Z7003,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4472,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5383 u26 26) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1956,(R (R Z5862 u50 50) u60 60),Z1956,Z1956⟩,⟨(R u121 Z2955 121),Z7267,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z557,(R (R Z4793 u26 26) u50 50),Z557,Z557⟩,⟨Z1322,(R (R Z5497 u50 50) u60 60),Z1322,Z1322⟩,⟨(R u121 Z2128 121),Z6733,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,(R (R Z7568 u28 28) u92 92),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,Z7818,(R u65 Z27 65)⟩,⟨Z782,Z4953,Z782,Z782⟩,⟨(R u1 Z1663 1),(R Z5676 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2589 116),Z6877,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z269,Z4096,Z269,Z269⟩,⟨(R Z941 u20 20),(R (R Z5271 u42 42) u50 50),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1844 u52 52),(R Z5787 u42 42),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2825,Z7075,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4584 u42 42) u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1135 7),(R (R Z5405 u26 26) u50 50),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u47 (R u7 Z1986 7) 47),(R u58 Z6065 58),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u116 Z3105 116),(R (R Z7357 u28 28) u92 92),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4824 u60 60),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1389 u92 92),(R Z5526 u50 50),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2242,Z6760,Z2242,Z2242⟩,⟨Z3451,Z7639,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z803,Z5001,Z803,Z803⟩,⟨Z1740,(R Z5700 u60 60),Z1740,Z1740⟩,⟨Z2656,Z6923,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4274 u26 26) u42 42),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1008 84),(R Z5308 u60 60),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1871,(R (R Z5812 u60 60) u107 107),Z1871,Z1871⟩,⟨Z2862,(R (R Z7178 u28 28) u92 92),Z2862,Z2862⟩⟩,⟨⟨Z480,(R (R Z4685 u50 50) u60 60),Z480,Z480⟩,⟨(R u71 Z1174 71),(R Z5425 u50 50),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2036,(R (R u58 (R Z6409 u28 28) 58) u92 92),Z2036,Z2036⟩,⟨(R u126 Z3291 126),(R (R Z7447 u28 28) u92 92),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z644,Z4848,Z644,Z644⟩,⟨(R (R Z1497 u94 94) u125 125),Z5578,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2289 u107 107),Z6802,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3521,(R (R Z7689 u28 28) u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3832,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z849 65),(R Z5056 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,Z5737,Z1761,Z1761⟩,⟨(R u116 Z2713 116),Z6976,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4356,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1058,(R Z5352 u26 26),Z1058,Z1058⟩,⟨Z1919,(R (R Z5841 u50 50) u60 60),Z1919,Z1919⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7228 u28 28) u92 92),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z518,(R Z4749 u60 60),Z518,Z518⟩,⟨Z1222,(R (R Z5464 u42 42) u107 107),Z1222,Z1222⟩,⟨Z2069,(R u58 Z6633 58),Z2069,Z2069⟩,⟨Z3335,(R (R Z7512 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z689,(R Z4871 u107 107),Z689,Z689⟩,⟨Z1586,(R Z5626 u50 50),Z1586,Z1586⟩,⟨(R u47 Z2406 47),Z6828,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3594,(R (R Z7736 u28 28) u92 92),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3654,Z7775,(R u1 Z15 1)⟩,⟨(R u71 Z742 71),(R Z4893 u50 50),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5662,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2506 u110 110),Z6855,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4014 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z905 84),Z5235,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1819,(R (R Z5775 u42 42) u50 50),Z1819,Z1819⟩,⟨(R Z2771 u125 125),Z7018,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z386,(R Z4508 u60 60),Z386,Z386⟩,⟨Z1109,(R (R Z5387 u26 26) u107 107),Z1109,Z1109⟩,⟨Z1963,(R Z5868 u60 60),Z1963,Z1963⟩,⟨(R u121 Z2962 121),Z7274,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z573,Z4799,Z573,Z573⟩,⟨(R (R Z1339 u94 94) u122 122),Z5503,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2171,Z6742,Z2171,Z2171⟩,⟨Z3390,(R (R Z7591 u28 28) u92 92),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,Z7829,(R u65 Z31 65)⟩,⟨Z788,(R Z4977 u60 60),Z788,Z788⟩,⟨(R u65 Z1692 65),Z5680,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2602 116),Z6894,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z288,Z4120,Z288,Z288⟩,⟨(R u84 Z945 84),(R (R Z5279 u50 50) u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 Z1850 116),(R Z5793 u107 107),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2836,(R (R Z7108 u28 28) u92 92),Z2836,Z2836⟩⟩,⟨⟨(R Z461 u26 26),(R Z4602 u107 107),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u7 Z1143 7),(R Z5409 u26 26),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R u58 Z6185 58),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),Z7378,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z599,Z4834,Z599,Z599⟩,⟨Z1393,(R (R Z5542 u42 42) u107 107),Z1393,Z1393⟩,⟨Z2260,Z6775,Z2260,Z2260⟩,⟨Z3471,(R (R Z7646 u28 28) u92 92),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z807,(R (R Z5019 u42 42) u60 60),Z807,Z807⟩,⟨Z1746,Z5704,Z1746,Z1746⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6937,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4299 u26 26),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5321 u26 26) u50 50),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1895,(R (R Z5816 u60 60) u107 107),Z1895,Z1895⟩,⟨Z2866,Z7190,Z2866,Z2866⟩⟩,⟨⟨Z484,(R Z4703 u60 60),Z484,Z484⟩,⟨Z1197,Z5431,Z1197,Z1197⟩,⟨Z2047,(R u58 Z6477 58),Z2047,Z2047⟩,⟨(R u126 Z3301 126),Z7453,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z650,(R Z4857 u60 60),Z650,Z650⟩,⟨Z1554,(R Z5592 u50 50),Z1554,Z1554⟩,⟨(R Z2293 u107 107),Z6811,(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3545,(R (R Z7693 u28 28) u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z856 65),(R (R Z5202 u26 26) u50 50),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1767,(R Z5752 u60 60),Z1767,Z1767⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),Z6983,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4376,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1067,(R Z5359 u26 26),Z1067,Z1067⟩,⟨Z1923,(R Z5850 u60 60),Z1923,Z1923⟩,⟨(R u116 Z2909 116),(R (R Z7249 u28 28) u92 92),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z540,(R Z4774 u42 42),Z540,Z540⟩,⟨(R u84 Z1227 84),(R Z5470 u42 42),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2074,Z6717,Z2074,Z2074⟩,⟨Z3352,(R (R Z7522 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4876,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1591,Z5633,Z1591,Z1591⟩,⟨(R u47 Z2423 47),Z6833,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3611,(R (R Z7742 u28 28) u92 92),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,Z7781,(R u65 Z19 65)⟩,⟨Z758,Z4900,Z758,Z758⟩,⟨Z1642,(R Z5668 u42 42),Z1642,Z1642⟩,⟨(R u121 Z2542 121),Z6859,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4028 u50 50),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z909,(R Z5252 u50 50),Z909,Z909⟩,⟨Z1825,(R Z5779 u42 42),Z1825,Z1825⟩,⟨(R u126 Z2807 126),(R (R Z7043 u28 28) u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4528,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1121,(R (R Z5391 u26 26) u50 50),Z1121,Z1121⟩,⟨(R Z1972 u110 110),(R (R u58 (R Z5989 u28 28) 58) u92 92),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z3046 121),Z7298,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z579,(R Z4807 u50 50),Z579,Z579⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5508 u60 60),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R Z2186 u122 122),Z6749,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3424,Z7605,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3752,Z35,Z35⟩,⟨Z795,Z4986,Z795,Z795⟩,⟨(R u65 Z1700 65),(R Z5687 u50 50),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z6906,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨Z292,(R Z4220 u107 107),Z292,Z292⟩,⟨(R u84 Z952 84),(R Z5290 u60 60),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u116 Z1858 116),(R Z5799 u107 107),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2852,(R (R Z7129 u28 28) u92 92),Z2852,Z2852⟩⟩,⟨⟨Z469,(R (R Z4615 u60 60) u107 107),Z469,Z469⟩,⟨(R u7 Z1149 7),(R (R Z5413 u26 26) u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),(R u58 Z6229 58),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3242,Z7423,Z3242,Z3242⟩⟩,⟨⟨Z625,Z4838,Z625,Z625⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z5550 u42 42),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2281,Z6786,Z2281,Z2281⟩,⟨Z3498,Z7655,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z811,Z5037,Z811,Z811⟩,⟨Z1753,(R (R Z5711 u42 42) u50 50),Z1753,Z1753⟩,⟨(R u116 Z2703 116),(R (R Z6949 u28 28) u92 92),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4316,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1032,(R (R Z5338 u26 26) u60 60),Z1032,Z1032⟩,⟨Z1900,(R Z5825 u50 50),Z1900,Z1900⟩,⟨Z2873,Z7196,Z2873,Z2873⟩⟩,⟨⟨Z488,(R Z4732 u60 60),Z488,Z488⟩,⟨(R Z1207 u20 20),(R Z5437 u50 50),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2053,(R (R u58 (R Z6537 u28 28) 58) u92 92),Z2053,Z2053⟩,⟨(R u126 Z3305 126),Z7463,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z654,(R Z4863 u42 42),Z654,Z654⟩,⟨Z1574,(R (R Z5608 u42 42) u107 107),Z1574,Z1574⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),Z6817,(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,⟨Z3550,Z7705,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3884,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z5207 u26 26),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1787,(R (R Z5756 u42 42) u107 107),Z1787,Z1787⟩,⟨Z2749,(R (R Z6992 u28 28) u92 92),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z343 7),Z4396,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1074,(R (R Z5367 u26 26) u50 50),Z1074,Z1074⟩,⟨Z1931,(R Z5854 u50 50),Z1931,Z1931⟩,⟨(R u116 Z2916 116),(R (R Z7253 u28 28) u92 92),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R Z545 u107 107),Z4781,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1270 121),(R Z5478 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2079,Z6722,Z2079,Z2079⟩,⟨Z3359,(R (R Z7527 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),(R Z4881 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1597,(R Z5638 u50 50),Z1597,Z1597⟩,⟨(R u47 Z2459 47),(R (R Z6839 u28 28) u92 92),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3618,(R (R Z7748 u28 28) u92 92),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,Z7793,(R u65 Z23 65)⟩,⟨Z777,(R Z4935 u60 60),Z777,Z777⟩,⟨(R (R Z1655 u92 92) u94 94),(R Z5672 u107 107),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u121 Z2550 121),Z6868,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z261,Z4064,Z261,Z261⟩,⟨Z928,Z5265,Z928,Z928⟩,⟨Z1833,(R Z5783 u42 42),Z1833,Z1833⟩,⟨(R u126 Z2815 126),Z7059,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4560 u42 42),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1127 u94 94),(R (R Z5401 u26 26) u60 60),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1976 u110 110),(R u58 Z6013 58),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z3059 121),Z7336,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z587,(R Z4816 u42 42),Z587,Z587⟩,⟨Z1384,Z5514,Z1384,Z1384⟩,⟨(R u47 Z2196 47),Z6756,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3430,Z7623,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z799,Z4994,Z799,Z799⟩,⟨Z1706,(R Z5694 u50 50),Z1706,Z1706⟩,⟨(R u116 Z2645 116),Z6911,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z296,(R Z4248 u60 60),Z296,Z296⟩,⟨(R u84 Z999 84),(R Z5296 u60 60),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1862,(R (R (R Z5805 u50 50) u60 60) u107 107),Z1862,Z1862⟩,⟨Z2856,(R (R Z7133 u28 28) u92 92),Z2856,Z2856⟩⟩,⟨⟨Z476,(R Z4644 u60 60),Z476,Z476⟩,⟨(R u71 Z1167 71),Z5419,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R (R u58 (R Z6309 u28 28) 58) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3259 u125 125),Z7443,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z631,(R Z4843 u50 50),Z631,Z631⟩,⟨Z1487,Z5571,Z1487,Z1487⟩,⟨Z2285,Z6795,Z2285,Z2285⟩,⟨Z3505,Z7667,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z840 65),(R Z5044 u50 50),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,(R (R Z5723 u60 60) u107 107),Z1757,Z1757⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z6961 u28 28) u92 92),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4336 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1051,(R Z5347 u26 26),Z1051,Z1051⟩,⟨Z1908,(R Z5835 u60 60),Z1908,Z1908⟩,⟨Z2877,Z7204,Z2877,Z2877⟩⟩,⟨⟨Z492,(R Z4745 u50 50),Z492,Z492⟩,⟨(R u84 Z1215 84),Z5450,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2058,(R (R u58 (R Z6565 u28 28) 58) u92 92),Z2058,Z2058⟩,⟨Z3319,(R (R Z7502 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4867 u42 42),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1582,(R Z5618 u107 107),Z1582,Z1582⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6821,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3575,Z7723,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3931,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z894 84),Z5217,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1794,(R (R Z5760 u42 42) u107 107),Z1794,Z1794⟩,⟨Z2757,(R (R Z6996 u28 28) u92 92),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z363 71),(R Z4416 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1079,(R (R Z5375 u26 26) u42 42),Z1079,Z1079⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5858 u50 50) u60 60),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u116 Z2922 116),Z7261,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z550,(R (R Z4789 u26 26) u42 42),Z550,Z550⟩,⟨(R u121 Z1277 121),Z5491,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),Z6726,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3376,Z7538,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),Z4885,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1602,Z5646,Z1602,Z1602⟩,⟨Z2497,(R (R Z6843 u28 28) u92 92),Z2497,Z2497⟩,⟨Z3635,(R (R Z7754 u28 28) u92 92),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,Z7769,(R u1 Z6 1)⟩,⟨(R u71 Z733 71),(R Z4890 u50 50),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,Z5655,Z1614,Z1614⟩,⟨(R (R Z2502 u110 110) u111 111),Z6850,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩⟩,⟨⟨Z189,Z3996,Z189,Z189⟩,⟨(R u84 Z902 84),Z5223,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1816 u107 107),(R (R Z5768 u42 42) u50 50),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2767 u125 125),Z7004,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4476 u42 42),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1103,(R (R (R Z5384 u26 26) u50 50) u107 107),Z1103,Z1103⟩,⟨Z1957,(R Z5864 u60 60),Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z7268,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z559,(R Z4796 u26 26),Z559,Z559⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5498 u50 50),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2131 u107 107),(R (R Z6738 u28 28) u92 92),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3385,(R (R Z7578 u28 28) u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,Z7822,(R u65 Z28 65)⟩,⟨Z783,(R Z4964 u60 60),Z783,Z783⟩,⟨(R u1 Z1666 1),(R Z5677 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2590 116),Z6880,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z270,(R Z4100 u50 50),Z270,Z270⟩,⟨(R Z942 u20 20),(R Z5274 u42 42),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1845,(R (R Z5788 u42 42) u60 60),Z1845,Z1845⟩,⟨Z2826,Z7077,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z431 65),(R Z4592 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5406 u26 26) u50 50) u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),(R u58 Z6073 58),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z3114 116),(R (R Z7358 u28 28) u92 92),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R Z596 u92 92),Z4825,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1390 u92 92),(R Z5530 u60 60),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2247,Z6763,Z2247,Z2247⟩,⟨Z3452,(R (R Z7643 u28 28) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z804,(R Z5010 u60 60),Z804,Z804⟩,⟨Z1741,Z5701,Z1741,Z1741⟩,⟨Z2665,Z6925,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4276 u26 26) u42 42),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5310 u60 60),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1879,(R Z5813 u107 107),Z1879,Z1879⟩,⟨Z2863,Z7179,Z2863,Z2863⟩⟩,⟨⟨Z481,(R (R Z4686 u50 50) u60 60),Z481,Z481⟩,⟨(R u71 Z1175 71),Z5426,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2041,(R u58 Z6449 58),Z2041,Z2041⟩,⟨(R u126 Z3292 126),(R (R Z7448 u28 28) u92 92),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z646,Z4852,Z646,Z646⟩,⟨(R (R Z1498 u94 94) u125 125),Z5580,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2290 u107 107),Z6806,(R Z2290 u107 107),(R Z2290 u107 107)⟩,⟨Z3524,(R (R Z7690 u28 28) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z851 65),(R Z5197 u26 26),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,(R (R Z5741 u50 50) u60 60),Z1762,Z1762⟩,⟨Z2719,Z6977,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z336 7),Z4358,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1060,(R (R Z5354 u26 26) u107 107),Z1060,Z1060⟩,⟨Z1920,Z5844,Z1920,Z1920⟩,⟨(R (R Z2902 u54 54) u64 64),Z7229,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z519,Z4750,Z519,Z519⟩,⟨Z1223,(R Z5465 u42 42),Z1223,Z1223⟩,⟨Z2070,(R u58 Z6649 58),Z2070,Z2070⟩,⟨Z3337,Z7513,Z3337,Z3337⟩⟩,⟨⟨(R Z699 u94 94),(R Z4872 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1588,(R Z5630 u60 60),Z1588,Z1588⟩,⟨(R u47 Z2407 47),(R (R Z6829 u28 28) u92 92),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3595,(R (R Z7737 u28 28) u92 92),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3656,Z7776,(R u1 Z16 1)⟩,⟨(R u71 Z745 71),(R Z4896 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5663 u42 42) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z6856,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4016 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z906 84),(R Z5245 u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1820,(R (R Z5776 u42 42) u50 50),Z1820,Z1820⟩,⟨(R u126 Z2800 126),Z7027,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z387,(R Z4516 u42 42),Z387,Z387⟩,⟨Z1112,(R (R (R Z5388 u26 26) u60 60) u107 107),Z1112,Z1112⟩,⟨Z1966,(R Z5869 u60 60),Z1966,Z1966⟩,⟨(R u121 Z2963 121),Z7278,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z574,Z4800,Z574,Z574⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5504 u60 60),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2177,Z6743,Z2177,Z2177⟩,⟨Z3413,(R (R Z7592 u28 28) u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z790,Z4978,Z790,Z790⟩,⟨(R u65 Z1694 65),(R Z5681 u50 50),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2611 u122 122),Z6902,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z289,Z4196,Z289,Z289⟩,⟨(R u84 Z947 84),(R (R Z5283 u60 60) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u116 Z1852 116),(R (R Z5794 u60 60) u107 107),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2842,Z7111,Z2842,Z2842⟩⟩,⟨⟨(R Z462 u42 42),(R Z4608 u107 107),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u7 Z1145 7),(R (R Z5410 u26 26) u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u47 (R u7 Z1995 7) 47),(R (R u58 (R Z6193 u28 28) 58) u92 92),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨Z3211,Z7388,Z3211,Z3211⟩⟩,⟨⟨Z605,Z4835,Z605,Z605⟩,⟨Z1447,(R (R Z5545 u42 42) u50 50),Z1447,Z1447⟩,⟨(R (R Z2265 u42 42) u60 60),(R (R Z6783 u28 28) u92 92),(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨Z3472,(R (R Z7647 u28 28) u92 92),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3803,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z808,(R Z5022 u107 107),Z808,Z808⟩,⟨Z1749,(R Z5705 u60 60),Z1749,Z1749⟩,⟨(R u116 Z2700 116),Z6939,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4303 u26 26),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1023,(R Z5324 u26 26),Z1023,Z1023⟩,⟨Z1897,Z5818,Z1897,Z1897⟩,⟨Z2868,(R (R Z7192 u28 28) u92 92),Z2868,Z2868⟩⟩,⟨⟨Z485,(R Z4716 u60 60),Z485,Z485⟩,⟨Z1198,(R Z5433 u42 42),Z1198,Z1198⟩,⟨Z2048,(R u58 Z6489 58),Z2048,Z2048⟩,⟨(R u126 Z3302 126),Z7456,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z651,(R (R Z4859 u42 42) u107 107),Z651,Z651⟩,⟨Z1557,(R Z5596 u60 60),Z1557,Z1557⟩,⟨Z2294,Z6812,Z2294,Z2294⟩,⟨Z3546,(R (R Z7696 u28 28) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z859,(R Z5203 u26 26),Z859,Z859⟩,⟨Z1768,(R (R Z5753 u42 42) u107 107),Z1768,Z1768⟩,⟨(R (R Z2743 u54 54) u61 61),Z6985,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4384 u42 42),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1070,(R Z5360 u26 26),Z1070,Z1070⟩,⟨Z1924,Z5851,Z1924,Z1924⟩,⟨(R u116 Z2910 116),(R (R Z7250 u28 28) u92 92),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4775 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1232,(R (R Z5471 u42 42) u60 60),Z1232,Z1232⟩,⟨Z2076,Z6719,Z2076,Z2076⟩,⟨Z3353,(R (R Z7523 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4877 u50 50),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1592,Z5634,Z1592,Z1592⟩,⟨(R u47 Z2425 47),Z6834,(R u47 Z2425 47),(R u47 Z2425 47)⟩,⟨Z3613,(R (R Z7743 u28 28) u92 92),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,Z7783,(R u65 Z20 65)⟩,⟨Z770,(R Z4901 u60 60),Z770,Z770⟩,⟨Z1652,(R Z5669 u42 42),Z1652,Z1652⟩,⟨(R u121 Z2544 121),Z6862,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4044 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z910,(R Z5256 u60 60),Z910,Z910⟩,⟨Z1827,(R Z5780 u42 42),Z1827,Z1827⟩,⟨(R u126 Z2809 126),Z7045,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4540,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1123 u94 94),(R (R Z5395 u26 26) u60 60),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1973,(R u58 Z5993 58),Z1973,Z1973⟩,⟨(R u121 Z3048 121),Z7300,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z581,(R Z4811 u60 60),Z581,Z581⟩,⟨Z1378,Z5509,Z1378,Z1378⟩,⟨(R (R Z2187 u110 110) u122 122),Z6751,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3425,Z7607,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3753,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z796,Z4987,Z796,Z796⟩,⟨(R u65 Z1701 65),Z5690,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R Z6907 u28 28) u92 92),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩⟩,⟨⟨Z293,Z4224,Z293,Z293⟩,⟨Z958,Z5291,Z958,Z958⟩,⟨Z1859,(R (R Z5800 u60 60) u107 107),Z1859,Z1859⟩,⟨Z2853,(R (R Z7130 u28 28) u92 92),Z2853,Z2853⟩⟩,⟨⟨Z470,(R Z4620 u107 107),Z470,Z470⟩,⟨(R u71 Z1158 71),(R Z5414 u26 26),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),(R u58 Z6245 58),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3244,Z7425,Z3244,Z3244⟩⟩,⟨⟨Z626,(R Z4839 u42 42),Z626,Z626⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R Z5557 u60 60) u107 107),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨Z2282,Z6788,Z2282,Z2282⟩,⟨Z3500,Z7656,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z814 1),Z5038,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1754,(R (R Z5715 u42 42) u60 60),Z1754,Z1754⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6950,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4320,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1038,(R (R Z5343 u26 26) u107 107),Z1038,Z1038⟩,⟨Z1902,(R (R Z5826 u50 50) u60 60),Z1902,Z1902⟩,⟨Z2874,Z7197,Z2874,Z2874⟩⟩,⟨⟨Z489,Z4739,Z489,Z489⟩,⟨(R u84 Z1209 84),Z5438,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2054,(R (R u58 (R Z6545 u28 28) 58) u92 92),Z2054,Z2054⟩,⟨(R u126 Z3306 126),Z7469,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z657,(R Z4864 u42 42),Z657,Z657⟩,⟨Z1578,(R (R Z5611 u42 42) u50 50),Z1578,Z1578⟩,⟨Z2339,Z6818,Z2339,Z2339⟩,⟨Z3551,Z7707,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3886,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z888 u20 20) u26 26) u50 50),Z5208,(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,⟨Z1788,(R (R Z5757 u42 42) u107 107),Z1788,Z1788⟩,⟨Z2751,(R (R Z6993 u28 28) u92 92),Z2751,Z2751⟩⟩,⟨⟨(R u7 Z344 7),Z4404,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1075,(R Z5370 u26 26),Z1075,Z1075⟩,⟨Z1937,(R (R Z5855 u50 50) u60 60),Z1937,Z1937⟩,⟨(R u116 Z2917 116),(R (R Z7256 u28 28) u92 92),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z546,(R Z4782 u60 60),Z546,Z546⟩,⟨(R u121 Z1271 121),(R Z5480 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2080,Z6723,Z2080,Z2080⟩,⟨Z3372,(R (R Z7530 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),Z4882,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1598,(R Z5639 u50 50),Z1598,Z1598⟩,⟨(R u47 Z2461 47),(R (R Z6840 u28 28) u92 92),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3619,(R (R Z7749 u28 28) u92 92),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3674,Z7798,(R u65 Z24 65)⟩,⟨Z778,(R Z4949 u26 26),Z778,Z778⟩,⟨(R Z1656 u94 94),(R Z5673 u107 107),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2551 121),Z6869,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z264,(R Z4084 u42 42),Z264,Z264⟩,⟨Z935,(R Z5266 u60 60),Z935,Z935⟩,⟨Z1836,(R (R Z5784 u42 42) u60 60),Z1836,Z1836⟩,⟨(R u126 Z2816 126),Z7061,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4564 u42 42),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1128 u94 94),(R Z5402 u26 26),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1977,(R u58 Z6029 58),Z1977,Z1977⟩,⟨(R Z3069 u107 107),(R (R Z7353 u28 28) u92 92),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z590,(R Z4817 u107 107),Z590,Z590⟩,⟨Z1385,(R Z5515 u50 50),Z1385,Z1385⟩,⟨Z2198,Z6757,Z2198,Z2198⟩,⟨Z3443,(R (R Z7633 u28 28) u92 92),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z800,Z4995,Z800,Z800⟩,⟨Z1712,(R (R Z5696 u50 50) u60 60),Z1712,Z1712⟩,⟨(R u116 Z2646 116),Z6912,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z297,Z4252,Z297,Z297⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5297,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 Z1863 116),(R (R Z5806 u50 50) u107 107),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2858,(R (R Z7136 u28 28) u92 92),Z2858,Z2858⟩⟩,⟨⟨Z477,Z4648,Z477,Z477⟩,⟨(R u71 Z1169 71),(R Z5421 u42 42),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),(R u58 Z6313 58),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3260 u111 111) u125 125),(R (R Z7444 u28 28) u92 92),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z632,Z4845,Z632,Z632⟩,⟨Z1490,(R Z5574 u50 50),Z1490,Z1490⟩,⟨Z2286,(R (R Z6796 u28 28) u92 92),Z2286,Z2286⟩,⟨Z3506,Z7668,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z87,Z3828,Z87,Z87⟩,⟨(R u65 Z843 65),(R (R Z5045 u50 50) u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,Z5725,Z1758,Z1758⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z6972 u28 28) u92 92),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4340,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1053,(R Z5349 u26 26),Z1053,Z1053⟩,⟨Z1909,Z5836,Z1909,Z1909⟩,⟨Z2878,(R (R Z7205 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨Z503,Z4746,Z503,Z503⟩,⟨(R u84 Z1219 84),(R Z5452 u60 60),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2061,(R u58 Z6569 58),Z2061,Z2061⟩,⟨Z3325,Z7503,Z3325,Z3325⟩⟩,⟨⟨Z679,(R Z4868 u107 107),Z679,Z679⟩,⟨Z1583,(R (R Z5619 u50 50) u107 107),Z1583,Z1583⟩,⟨(R (R Z2347 u111 111) u125 125),Z6823,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3589,(R (R Z7733 u28 28) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z3939 u107 107),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z895,Z5219,Z895,Z895⟩,⟨Z1803,(R Z5761 u42 42),Z1803,Z1803⟩,⟨Z2758,(R (R Z6997 u28 28) u92 92),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z364 71),Z4420,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1082,(R (R (R Z5376 u26 26) u42 42) u50 50),Z1082,Z1082⟩,⟨Z1951,(R Z5859 u50 50),Z1951,Z1951⟩,⟨(R u116 Z2923 116),Z7264,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z551,(R (R Z4790 u26 26) u107 107),Z551,Z551⟩,⟨(R u121 Z1279 121),(R Z5492 u60 60),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),Z6727,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,Z7547,Z3378,Z3378⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),Z4886,(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1603,(R Z5648 u60 60),Z1603,Z1603⟩,⟨Z2498,(R (R Z6844 u28 28) u92 92),Z2498,Z2498⟩,⟨Z3641,(R (R Z7755 u28 28) u92 92),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,Z7771,(R u1 Z7 1)⟩,⟨(R u71 Z736 71),(R Z4891 u50 50),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5657 u50 50),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6851,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩⟩,⟨⟨Z194,Z4008,Z194,Z194⟩,⟨(R u84 Z903 84),(R Z5233 u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1817 u107 107),(R (R Z5772 u42 42) u60 60),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2769 u125 125),Z7008,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4490 u50 50),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1105,(R (R Z5385 u26 26) u107 107),Z1105,Z1105⟩,⟨Z1960,(R Z5866 u60 60),Z1960,Z1960⟩,⟨(R u121 Z2957 121),Z7272,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z561,(R (R Z4797 u26 26) u60 60),Z561,Z561⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5500,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2164,Z6740,Z2164,Z2164⟩,⟨Z3386,(R (R Z7589 u28 28) u92 92),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,Z7823,(R u65 Z29 65)⟩,⟨Z785,Z4965,Z785,Z785⟩,⟨(R u1 Z1672 1),(R (R Z5678 u60 60) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2598 116),(R (R Z6891 u28 28) u92 92),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z272,Z4108,Z272,Z272⟩,⟨Z943,(R (R Z5275 u42 42) u60 60),Z943,Z943⟩,⟨(R u116 Z1847 116),(R (R Z5790 u50 50) u107 107),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2827,Z7078,Z2827,Z2827⟩⟩,⟨⟨Z436,(R Z4596 u107 107),Z436,Z436⟩,⟨(R u7 Z1139 7),(R (R Z5407 u26 26) u50 50),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R u58 Z6081 58),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3120 u92 92) u122 122),(R (R Z7361 u28 28) u92 92),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R Z597 u92 92),Z4831,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1391 u92 92),Z5531,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2249,(R (R Z6769 u28 28) u92 92),Z2249,Z2249⟩,⟨Z3469,(R (R Z7644 u28 28) u92 92),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3786,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z805,(R (R Z5015 u42 42) u50 50),Z805,Z805⟩,⟨Z1743,Z5702,Z1743,Z1743⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6926,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4278 u26 26) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5312 u60 60),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1893,(R (R Z5814 u60 60) u107 107),Z1893,Z1893⟩,⟨Z2864,Z7180,Z2864,Z2864⟩⟩,⟨⟨Z482,(R (R Z4688 u50 50) u60 60),Z482,Z482⟩,⟨Z1177,Z5428,Z1177,Z1177⟩,⟨Z2042,(R u58 Z6457 58),Z2042,Z2042⟩,⟨(R u126 Z3293 126),(R (R Z7449 u28 28) u92 92),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z647,(R Z4853 u50 50),Z647,Z647⟩,⟨(R Z1499 u125 125),(R Z5584 u60 60),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2291 u107 107),(R (R Z6808 u28 28) u92 92),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3531,(R (R Z7691 u28 28) u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z853 65),(R (R Z5198 u26 26) u42 42),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,(R Z5748 u60 60),Z1763,Z1763⟩,⟨Z2735,Z6978,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z337 7),(R Z4364 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1062,(R (R Z5357 u26 26) u50 50),Z1062,Z1062⟩,⟨Z1921,Z5846,Z1921,Z1921⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7238 u28 28) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z522,Z4772,Z522,Z522⟩,⟨(R u84 Z1225 84),(R (R Z5467 u42 42) u50 50),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2071,(R u58 Z6673 58),Z2071,Z2071⟩,⟨Z3341,Z7515,Z3341,Z3341⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4874 u60 60) u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1589,Z5631,Z1589,Z1589⟩,⟨(R u47 Z2408 47),Z6831,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3606,(R (R Z7740 u28 28) u92 92),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,Z7777,(R u1 Z17 1)⟩,⟨(R u71 Z748 71),Z4898,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,(R Z5665 u42 42),Z1640,Z1640⟩,⟨(R u121 Z2538 121),Z6857,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4020,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z907,Z5246,Z907,Z907⟩,⟨Z1822,(R (R (R Z5777 u42 42) u50 50) u60 60),Z1822,Z1822⟩,⟨(R u126 Z2803 126),Z7038,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4520 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1114,(R (R Z5389 u26 26) u107 107),Z1114,Z1114⟩,⟨Z1969,(R Z5871 u60 60),Z1969,Z1969⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7283,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z576,(R Z4803 u42 42),Z576,Z576⟩,⟨Z1341,Z5505,Z1341,Z1341⟩,⟨(R (R Z2183 u110 110) u122 122),Z6744,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3418,(R (R Z7593 u28 28) u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z791,Z4979,Z791,Z791⟩,⟨(R u65 Z1695 65),Z5682,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z6903,Z2613,Z2613⟩⟩,⟨⟨Z290,Z4200,Z290,Z290⟩,⟨(R u84 Z948 84),(R Z5284 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 Z1856 116),(R (R Z5796 u50 50) u107 107),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2848,(R (R Z7118 u28 28) u92 92),Z2848,Z2848⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4610 u107 107),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u7 Z1146 7),(R Z5411 u26 26),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R u58 Z6209 58),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u47 Z3231 47),Z7391,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨Z609,(R Z4836 u60 60),Z609,Z609⟩,⟨Z1461,(R Z5548 u42 42),Z1461,Z1461⟩,⟨Z2279,Z6784,Z2279,Z2279⟩,⟨Z3489,(R (R Z7648 u28 28) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z809,(R (R Z5027 u60 60) u107 107),Z809,Z809⟩,⟨Z1750,Z5706,Z1750,Z1750⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6941,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4307 u26 26) u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1025,(R (R Z5325 u26 26) u60 60),Z1025,Z1025⟩,⟨Z1898,Z5820,Z1898,Z1898⟩,⟨Z2869,Z7194,Z2869,Z2869⟩⟩,⟨⟨Z486,Z4720,Z486,Z486⟩,⟨(R Z1203 u20 20),(R Z5434 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2050,(R (R u58 (R Z6493 u28 28) 58) u92 92),Z2050,Z2050⟩,⟨(R u126 Z3303 126),Z7457,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z652,(R Z4861 u42 42),Z652,Z652⟩,⟨Z1560,Z5597,Z1560,Z1560⟩,⟨Z2295,Z6813,Z2295,Z2295⟩,⟨Z3547,Z7698,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z864,(R Z5205 u26 26),Z864,Z864⟩,⟨Z1770,(R (R Z5754 u42 42) u107 107),Z1770,Z1770⟩,⟨Z2746,Z6987,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z341 7),(R Z4388 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1072,(R (R Z5361 u26 26) u60 60),Z1072,Z1072⟩,⟨Z1925,(R Z5852 u60 60),Z1925,Z1925⟩,⟨(R u116 Z2911 116),(R (R Z7251 u28 28) u92 92),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4778 u50 50),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u121 Z1265 121),(R Z5472 u42 42),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2077,Z6720,Z2077,Z2077⟩,⟨Z3355,(R (R Z7524 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z705,Z4879,Z705,Z705⟩,⟨Z1594,(R Z5636 u60 60),Z1594,Z1594⟩,⟨(R u47 Z2426 47),Z6835,(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3614,(R (R Z7744 u28 28) u92 92),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,Z7787,(R u65 Z21 65)⟩,⟨Z771,Z4902,Z771,Z771⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5670 u42 42) u60 60),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u121 Z2547 121),Z6864,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4048,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z915,Z5257,Z915,Z915⟩,⟨Z1829,(R (R Z5781 u42 42) u60 60),Z1829,Z1829⟩,⟨(R u126 Z2812 126),Z7049,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4544,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1124 u94 94),(R Z5396 u26 26),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1974 u110 110),(R u58 Z6001 58),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z3055 121),Z7302,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z583,Z4812,Z583,Z583⟩,⟨Z1379,(R Z5511 u42 42),Z1379,Z1379⟩,⟨(R (R Z2188 u110 110) u122 122),Z6752,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3427,Z7613,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z797,(R Z4989 u60 60),Z797,Z797⟩,⟨(R u65 Z1703 65),(R Z5691 u60 60),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2640 116),Z6908,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z294,Z4236,Z294,Z294⟩,⟨Z969,(R Z5292 u50 50),Z969,Z969⟩,⟨(R u116 Z1860 116),(R (R Z5802 u50 50) u107 107),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2854,(R (R Z7131 u28 28) u92 92),Z2854,Z2854⟩⟩,⟨⟨Z472,Z4624,Z472,Z472⟩,⟨(R u71 Z1163 71),(R (R Z5415 u26 26) u60 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),(R u58 Z6265 58),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3255,(R (R Z7434 u28 28) u92 92),Z3255,Z3255⟩⟩,⟨⟨Z628,(R Z4840 u107 107),Z628,Z628⟩,⟨Z1484,(R Z5558 u107 107),Z1484,Z1484⟩,⟨Z2283,Z6789,Z2283,Z2283⟩,⟨Z3501,Z7659,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z817 1),(R Z5040 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,(R Z5717 u107 107),Z1755,Z1755⟩,⟨(R u116 Z2706 116),Z6952,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4328,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1044,(R Z5344 u26 26),Z1044,Z1044⟩,⟨Z1903,(R Z5827 u50 50),Z1903,Z1903⟩,⟨Z2875,Z7198,Z2875,Z2875⟩⟩,⟨⟨Z490,(R Z4741 u42 42),Z490,Z490⟩,⟨Z1210,(R Z5441 u60 60),Z1210,Z1210⟩,⟨Z2055,(R (R u58 (R Z6549 u28 28) 58) u92 92),Z2055,Z2055⟩,⟨Z3315,Z7479,Z3315,Z3315⟩⟩,⟨⟨Z663,(R Z4865 u42 42),Z663,Z663⟩,⟨Z1580,(R (R Z5615 u42 42) u60 60),Z1580,Z1580⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R Z6819 u28 28) u92 92),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3572,Z7713,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3895,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z891 84),Z5209,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1791,(R (R Z5758 u42 42) u107 107),Z1791,Z1791⟩,⟨Z2752,(R (R Z6994 u28 28) u92 92),Z2752,Z2752⟩⟩,⟨⟨(R u71 Z361 71),Z4408,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1076,(R (R Z5371 u26 26) u60 60),Z1076,Z1076⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5856 u50 50),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2920,Z7258,Z2920,Z2920⟩⟩,⟨⟨Z547,Z4783,Z547,Z547⟩,⟨(R u121 Z1274 121),(R Z5486 u60 60),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2081,Z6724,Z2081,Z2081⟩,⟨Z3373,Z7532,Z3373,Z3373⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z4883 u50 50),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1600,(R (R Z5641 u50 50) u60 60),Z1600,Z1600⟩,⟨(R u47 Z2463 47),(R (R Z6841 u28 28) u92 92),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3620,(R (R Z7750 u28 28) u92 92),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3679,Z7799,(R u65 Z25 65)⟩,⟨Z779,(R (R Z4950 u26 26) u60 60),Z779,Z779⟩,⟨(R (R Z1658 u92 92) u94 94),(R (R Z5674 u50 50) u107 107),(R (R Z1658 u92 92) u94 94),(R (R Z1658 u92 92) u94 94)⟩,⟨Z2556,Z6870,Z2556,Z2556⟩⟩,⟨⟨Z267,(R Z4088 u107 107),Z267,Z267⟩,⟨(R Z938 u20 20),Z5267,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1839 u52 52),(R Z5785 u42 42),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2818 126),(R (R Z7072 u28 28) u92 92),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4568 u42 42) u50 50),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1129,(R (R Z5403 u26 26) u50 50),Z1129,Z1129⟩,⟨(R u7 Z1981 7),(R u58 Z6041 58),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z3102 116),(R (R Z7354 u28 28) u92 92),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4820 u50 50),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1387,Z5516,Z1387,Z1387⟩,⟨(R u47 Z2207 47),Z6758,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3446,Z7634,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z801,(R Z4996 u50 50),Z801,Z801⟩,⟨(R Z1734 u42 42),Z5698,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 Z2647 116),Z6920,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z298,(R Z4267 u26 26),Z298,Z298⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5301 u50 50) u60 60),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1864 116),(R Z5810 u107 107),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2859,Z7154,Z2859,Z2859⟩⟩,⟨⟨Z478,Z4672,Z478,Z478⟩,⟨(R u71 Z1171 71),(R Z5422 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2024 u111 111),(R u58 Z6321 58),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R Z3261 u111 111) u125 125),(R (R Z7445 u28 28) u92 92),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z635,Z4846,Z635,Z635⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5575 u50 50) u60 60),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2287,Z6797,Z2287,Z2287⟩,⟨Z3517,Z7678,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R u65 Z845 65),(R Z5052 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1759,(R Z5730 u60 60),Z1759,Z1759⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6973,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4342,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1054,(R (R Z5350 u26 26) u60 60),Z1054,Z1054⟩,⟨Z1911,(R Z5837 u60 60),Z1911,Z1911⟩,⟨Z2888,(R (R Z7217 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨Z514,Z4747,Z514,Z514⟩,⟨(R u84 Z1220 84),Z5453,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2064,(R u58 Z6585 58),Z2064,Z2064⟩,⟨Z3326,Z7505,Z3326,Z3326⟩⟩,⟨⟨Z680,(R Z4869 u107 107),Z680,Z680⟩,⟨Z1584,(R (R Z5623 u60 60) u107 107),Z1584,Z1584⟩,⟨(R u47 Z2402 47),Z6824,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3591,(R (R Z7734 u28 28) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3942,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z897,(R Z5220 u60 60),Z897,Z897⟩,⟨(R Z1813 u107 107),(R Z5763 u42 42),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2761,(R (R Z7000 u28 28) u92 92),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z365 71),(R Z4464 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1088,(R (R (R Z5380 u26 26) u42 42) u60 60),Z1088,Z1088⟩,⟨Z1953,(R (R Z5860 u50 50) u60 60),Z1953,Z1953⟩,⟨Z2924,Z7265,Z2924,Z2924⟩⟩,⟨⟨Z553,(R Z4791 u26 26),Z553,Z553⟩,⟨(R u121 Z1280 121),Z5493,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z6731,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3380,Z7548,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),(R Z4887 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1604,(R Z5650 u60 60),Z1604,Z1604⟩,⟨Z2499,(R (R Z6847 u28 28) u92 92),Z2499,Z2499⟩,⟨Z3642,(R (R Z7759 u28 28) u92 92),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39774 ok39774)
