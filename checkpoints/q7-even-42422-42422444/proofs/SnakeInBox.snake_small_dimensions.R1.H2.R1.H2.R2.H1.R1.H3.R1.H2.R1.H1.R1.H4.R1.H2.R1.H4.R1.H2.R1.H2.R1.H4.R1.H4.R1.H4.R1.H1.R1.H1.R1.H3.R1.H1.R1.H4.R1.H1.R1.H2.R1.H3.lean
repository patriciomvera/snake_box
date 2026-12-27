import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s32948 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98960341893131) (lf 155653) (lf 155653)) (node (lf 2214846487) (lf 119857236934684) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 1035937872303685696) (lf 46734412161093) (lf 46734412161093)) (node (lf 1612349146718330950) (lf 882806691161735176) (lf 1612349146718330950) (lf 1612349146718330950))) (node (node (lf 1155085) (lf 119860995194891) (lf 1155085) (lf 1155085)) (node (lf 99517413499043) (lf 954857684640202796) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912455614661) (lf 1035937873511891016) (lf 114912455614661) (lf 114912455614661)) (node (lf 3187075) (lf 7305631310497920057364) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 7527046284777389129752) (lf 10134659219) (lf 10134659219)) (node (lf 1351106279510458404) (lf 98962489475124) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448519) (lf 128658162090080) (lf 14027448519) (lf 14027448519)) (node (lf 3178801) (lf 7305793446681575456800) (lf 3178801) (lf 3178801))) (node (node (lf 48930482233353) (lf 954846691940007960) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638307581975) (lf 1026940574022533174) (lf 34638307581975) (lf 34638307581975)) (node (lf 122059885166742) (lf 12349472816) (lf 122059885166742) (lf 122059885166742)) (node (lf 3375481) (lf 891820485338775620) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597587) (lf 128655074705415) (lf 1597587) (lf 1597587)) (node (lf 12819095703) (lf 981901277468983324) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 116555749425216) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129454243913) (lf 7969930263337716285448) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112711552966797) (lf 126458467762187) (lf 112711552966797) (lf 112711552966797)) (node (lf 10846928735012479320070) (lf 8412634126500250615852) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 1035940071327137868) (lf 1663051) (lf 1663051)) (node (lf 3293449) (lf 8781370837496880168982) (lf 3293449) (lf 3293449))) (node (node (lf 46732801187861) (lf 8412526029114077249560) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 981896881033019444) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418129) (lf 128658296471654) (lf 62127843418129) (lf 62127843418129)) (node (lf 3506497) (lf 7969876235535350530084) (lf 3506497) (lf 3506497))) (node (node (lf 119309428007061) (lf 1035911484695953432) (lf 119309428007061) (lf 119309428007061)) (node (lf 855784546461073558) (lf 15704997952) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311240331416) (lf 5682227753418909384712) (lf 119311240331416) (lf 119311240331416)) (lf 810731499300257799))) (node (node (node (lf 10000375941) (lf 12483166219) (lf 10000375941) (lf 10000375941)) (node (lf 725166411895472272) (lf 85769960816668) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 12027736546106338197510) (lf 128658296324160) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856897103) (lf 7969714092754625363980) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695889) (lf 128658162089995) (lf 1695889) (lf 1695889)) (node (lf 12416589989) (lf 1026915279752134700) (lf 12416589989) (lf 12416589989)) (node (lf 1053962173398212802) (lf 119860995424340) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 3326231) (lf 936831192845123606) (lf 3326231) (lf 3326231))) (node (node (lf 117110136348821) (lf 1035930179077980184) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446959) (lf 128657491656756) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916691) (lf 81373255860236) (lf 14295916691) (lf 14295916691)) (node (lf 3391821) (lf 7674737340853250474026) (lf 3391821) (lf 3391821))) (node (node (lf 102815008792731) (lf 6715425576528734748700) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356211743) (lf 112162669199436) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827023) (lf 5903633718300100444168) (lf 1827023) (lf 1827023)) (lf 819740903148535836))) (node (node (node (lf 1122313) (lf 119860189790219) (lf 1122313) (lf 1122313)) (node (lf 12013887651) (lf 8412526040109193527340) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 119860189986888) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657386792661942320) (lf 909828289194442764) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5436088337) (lf 6346382606463792283672) (lf 5436088337) (lf 5436088337)) (node (lf 102815948431523) (lf 819754094670823476) (lf 102815948431523) (lf 102815948431523)) (node (lf 936861435992506508) (lf 116556286525524) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3178789) (lf 828752502127362080) (lf 3178789) (lf 3178789))) (node (node (lf 100615582834835) (lf 1053952274168610840) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824083) (lf 128654941028404) (lf 12550824083) (lf 12550824083)) (node (lf 118761551708308) (lf 12349292570) (lf 118761551708308) (lf 118761551708308)) (node (lf 3391845) (lf 936856486981271620) (lf 3391845) (lf 3391845))) (node (node (lf 15944730714125) (lf 8486322014807327686684) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 126456320278624) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 8781370829800298774536) (lf 15772442787) (lf 15772442787)) (lf 102266124468231)))) (node (node (node (node (lf 548875) (lf 119858848129076) (lf 548875) (lf 548875)) (node (lf 4228112411) (lf 85769960554524) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150469) (lf 954875276826345536) (lf 55530505150469) (lf 55530505150469)) (node (lf 131407143526567) (lf 999900281473581064) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000833945388945089052676) (lf 1026937269984591883) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611185285) (lf 128654403698732) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614601) (lf 981901280690208844) (lf 114912455614601) (lf 114912455614601)) (node (lf 3260675) (lf 936849887495585812) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 8412490000317058220056) (lf 10403111059) (lf 10403111059)) (node (lf 97318390292645) (lf 98963563216948) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 126451354222688) (lf 14966972619) (lf 14966972619)) (node (lf 3473717) (lf 7969885240535582031904) (lf 3473717) (lf 3473717))) (node (node (lf 88520954929301) (lf 119856968892440) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091763) (lf 1026920777310273590) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287332377) (lf 14497022040) (lf 53332287332377) (lf 53332287332377)) (node (lf 3473785) (lf 909835983359918150) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409359877) (lf 12482773003) (lf 1409359877) (lf 1409359877)) (node (lf 1318945) (lf 1053958871506911260) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 126458467762240) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500738633) (lf 999873891047030792) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 918828892453732493) (lf 14630715403) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15503515811) (lf 954857685445673004) (lf 15503515811) (lf 15503515811)) (node (lf 129206509478091) (lf 1053967670821290060) (lf 129206509478091) (lf 129206509478091)) (node (lf 3162383) (lf 828755799991205910) (lf 3162383) (lf 3162383))) (node (node (lf 117108257235091) (lf 810731503863889944) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 918833287546896436) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192721) (lf 81372987424776) (lf 62128917192721) (lf 62128917192721)) (node (lf 3162439) (lf 972867686445547556) (lf 3162439) (lf 3162439))) (node (node (lf 6789122479188201341064) (lf 83570937692184) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416622745) (lf 954873084648259656) (lf 12416622745) (lf 12416622745)) (node (lf 120410684874907) (lf 7305541231908302716936) (lf 120410684874907) (lf 120410684874907)) (lf 954846692946640920))) (node (node (node (lf 13221666949) (lf 116557292929088) (lf 13221666949) (lf 13221666949)) (node (lf 88521290481808) (lf 1026906485001322524) (lf 88521290481808) (lf 88521290481808)) (node (lf 127007486189767) (lf 15704457280) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407411994831) (lf 7674584201973245181964) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433759) (lf 125353386246244) (lf 1433759) (lf 1433759)) (node (lf 828759099600830600) (lf 94566053838892) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 42336231399437) (lf 128657088315476) (lf 42336231399437) (lf 42336231399437)) (node (lf 3195163) (lf 7674566195271317061658) (lf 3195163) (lf 3195163))) (node (node (lf 7822230220957885309074) (lf 918817891968090136) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11216124826914795126800) (lf 1035926877187604532) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569923) (lf 12349177868) (lf 14698569923) (lf 14698569923)) (node (lf 3539277) (lf 909828291610361904) (lf 3539277) (lf 3539277))) (node (node (lf 120409073885339) (lf 7527082315773431414812) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325111) (lf 1026937275756085332) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457315872) (lf 7674521149379438624776) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 954848891969896476))) (node (node (node (lf 9740205143286557491204) (lf 128656283328584) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 29140078338083) (lf 810742498980167724) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933703852101) (lf 119860190117960) (lf 48933703852101) (lf 48933703852101)) (node (lf 1728691) (lf 7674737324360576057356) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 7379400274593406222360) (lf 11879456909) (lf 11879456909)) (node (lf 129205167055019) (lf 918836590645182516) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 14630715488) (lf 1695823) (lf 1695823)) (node (lf 3162407) (lf 738678306798600224) (lf 3162407) (lf 3162407))) (node (node (lf 12282175639) (lf 981896879153971224) (lf 12282175639) (lf 12282175639)) (node (lf 20669964308) (lf 954863182198341686) (lf 20669964308) (lf 20669964308)) (node (lf 14967054547) (lf 96767761055776) (lf 14967054547) (lf 14967054547)) (node (lf 3539301) (lf 972886383511928902) (lf 3539301) (lf 3539301))) (node (node (lf 1279038238836817932) (lf 900822190525055004) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 1035953271103864932) (lf 13624713411) (lf 13624713411)) (node (lf 195720049893412) (lf 7674593206973476683784) (lf 195720049893412) (lf 195720049893412)) (lf 918828887084204043)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026919680147488820) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375858207) (lf 900805693824106524) (lf 6375858207) (lf 6375858207)) (node (lf 125907571876035) (lf 128656551280704) (lf 125907571876035) (lf 125907571876035)) (node (lf 130857387704486) (lf 7969876220142187741192) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 95117487743109) (lf 116557293158484) (lf 95117487743109) (lf 95117487743109)) (node (lf 15369281669) (lf 7822320301741961707564) (lf 15369281669) (lf 15369281669)) (node (lf 119310502109321) (lf 954875278705459276) (lf 119310502109321) (lf 119310502109321)) (node (lf 3449251) (lf 972858890352525332) (lf 3449251) (lf 3449251))) (node (node (lf 14161240211) (lf 774702706844860440) (lf 14161240211) (lf 14161240211)) (node (lf 96768634470564) (lf 981894682009731124) (lf 96768634470564) (lf 96768634470564)) (node (lf 8781650092566125297862) (lf 8053981280) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3408183) (lf 936836690403262496) (lf 3408183) (lf 3408183))) (node (node (lf 119307817394327) (lf 128653061783576) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015777091735) (lf 1053968768856539190) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769417) (lf 13154189380) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 999907975907491910) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 116560715481099) (lf 2483134469) (lf 2483134469)) (node (lf 53330676293661) (lf 1026940572277702684) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412634141899923931268) (lf 125351037239360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407411765419) (lf 828744804203675660) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253963) (lf 126450683084811) (lf 253963) (lf 253963)) (node (lf 127005875298467) (lf 954857686519414828) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416439491) (lf 1035940071998275660) (lf 120410416439491) (lf 120410416439491)) (node (lf 3293455) (lf 972878684648833046) (lf 3293455) (lf 3293455))) (node (node (lf 86321931657349) (lf 1053942378563813400) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040468655) (lf 8412670159695316156468) (lf 16040468655) (lf 16040468655)) (node (lf 114912791199944) (lf 93467615510536) (lf 114912791199944) (lf 114912791199944)) (node (lf 3293511) (lf 936839988938145830) (lf 3293511) (lf 3293511))) (node (node (lf 7969822190145161576584) (lf 7822194192156302082076) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015911211163) (lf 128656283746376) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410617757850) (lf 5682263782215928414216) (lf 120410617757850) (lf 120410617757850)) (lf 83569326358539))) (node (node (node (lf 73735) (lf 125351036977163) (lf 73735) (lf 73735)) (node (lf 2886000675) (lf 128653330350108) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 918844281589432392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911055) (lf 6494019602851450667020) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140957193) (lf 126451354222603) (lf 1140957193) (lf 1140957193)) (node (lf 101166882275464) (lf 1026915281094344748) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495239061920104460) (lf 1053967671358160980) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3391773) (lf 765696606027989018) (lf 3391773) (lf 3391773))) (node (node (lf 1237015) (lf 1026904284635594776) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 8486529193584326639668) (lf 12282405043) (lf 12282405043)) (node (lf 186922882998292) (lf 87970862596116) (lf 186922882998292) (lf 186922882998292)) (node (lf 3490133) (lf 7674737344151785357360) (lf 3490133) (lf 3490133))) (node (node (lf 837756402579759250) (lf 8412526031313100505116) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819292319) (lf 116560715776084) (lf 12819292319) (lf 12819292319)) (node (lf 15504023779) (lf 828747002958528520) (lf 15504023779) (lf 15504023779)) (lf 1035913685262712860))) (node (node (node (lf 10268844169) (lf 119860458258443) (lf 10268844169) (lf 10268844169)) (node (lf 55528357404677) (lf 900822191598796844) (lf 55528357404677) (lf 55528357404677)) (node (lf 48933166948361) (lf 109958679756872) (lf 48933166948361) (lf 48933166948361)) (node (lf 25233924184) (lf 972854492306014220) (lf 25233924184) (lf 25233924184))) (node (node (lf 14026940553) (lf 702645111196188696) (lf 14026940553) (lf 14026940553)) (node (lf 1053944579064430763) (lf 1026922981702271028) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7449747535) (lf 125358956281956) (lf 7449747535) (lf 7449747535)) (node (lf 3195179) (lf 7969741125347505913888) (lf 3195179) (lf 3195179))) (node (node (lf 6715326495144419672198) (lf 918817894384107544) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 99517816152213) (lf 1053952276181876790) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967054487) (lf 108862389141536) (lf 14967054487) (lf 14967054487)) (node (lf 3342703) (lf 114361558171728) (lf 3342703) (lf 3342703))) (node (node (lf 86322065875085) (lf 102265051152412) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 128658297012326) (lf 14161600707) (lf 14161600707)) (node (lf 15369781444) (lf 7305676339897124077576) (lf 15369781444) (lf 15369781444)) (lf 119858310512651)))) (node (node (node (node (lf 1597573) (lf 128654940471307) (lf 1597573) (lf 1597573)) (node (lf 14966595743) (lf 8412634117704157593628) (lf 14966595743) (lf 14966595743)) (node (lf 117111747322053) (lf 116554675683392) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454243941) (lf 891787499989942280) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112711552868493) (lf 14630838368) (lf 112711552868493) (lf 112711552868493)) (node (lf 125906229436549) (lf 900814491527741484) (lf 125906229436549) (lf 125906229436549)) (node (lf 936859236700815496) (lf 128657491853388) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3178761) (lf 7305631311597431685142) (lf 3178761) (lf 3178761))) (node (node (lf 46732801122323) (lf 7527082313574408159256) (lf 46732801122323) (lf 46732801122323)) (node (lf 96768634421388) (lf 1053952276047659060) (lf 96768634421388) (lf 96768634421388)) (node (lf 62128917192783) (lf 128658162188388) (lf 62128917192783) (lf 62128917192783)) (node (lf 3350935) (lf 792723701350400036) (lf 3350935) (lf 3350935))) (node (node (lf 88520954912905) (lf 1053967667331629080) (lf 88520954912905) (lf 88520954912905)) (node (lf 855785096552530086) (lf 116560715481152) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14564368585) (lf 118761215164496) (lf 14564368585) (lf 14564368585)) (node (lf 116557292929035) (lf 1071975465952804952) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 9463472261) (lf 126456320548966) (lf 9463472261) (lf 9463472261)) (node (lf 87046200935750735069642768) (lf 1026906483659112476) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1630279) (lf 1035953265466703936) (lf 1630279) (lf 1630279)) (node (lf 130857655943338) (lf 7453178237092054122508) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 81605370723245044590002182) (lf 7516979211) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11208532105) (lf 1035947772606201900) (lf 11208532105) (lf 11208532105)) (node (lf 981897982156300482) (lf 112158240014412) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 3211543) (lf 7674737329858134196246) (lf 3211543) (lf 3211543))) (node (node (lf 117108257235077) (lf 954865385785163800) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819226791) (lf 954862085102796852) (lf 12819226791) (lf 12819226791)) (node (lf 114912656949392) (lf 111059801817096) (lf 114912656949392) (lf 114912656949392)) (node (lf 3457353) (lf 792726999885283370) (lf 3457353) (lf 3457353))) (node (node (lf 10404098780955983101962) (lf 8486276978811053899804) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 104466155389082) (lf 119860459159628) (lf 104466155389082) (lf 104466155389082)) (node (lf 1827035) (lf 7305577260705321746440) (lf 1827035) (lf 1827035)) (lf 83571944325144))) (node (node (node (lf 1122439) (lf 8053587979) (lf 1122439) (lf 1122439)) (node (lf 15235063971) (lf 7527082324569524437036) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 981901280421773384) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856913457) (lf 7453250294686092181516) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214731785) (lf 15704580216) (lf 2214731785) (lf 2214731785)) (node (lf 1342096881098178570) (lf 94566053969964) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 114912724082829) (lf 1035944470044786772) (lf 114912724082829) (lf 114912724082829)) (node (lf 3522845) (lf 7674737332057157451802) (lf 3522845) (lf 3522845))) (node (node (lf 10256632912558071889926) (lf 7527172385566955733016) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12550856883) (lf 1053968768722321460) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530389) (lf 9932963860) (lf 119311307530389) (lf 119311307530389)) (node (lf 3408225) (lf 909831590682116158) (lf 3408225) (lf 3408225))) (node (node (lf 981886983952621714) (lf 810733702887145500) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 175926223028256) (lf 15705260218) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772475619) (lf 7305631303900850290696) (lf 15772475619) (lf 15772475619)) (lf 85770967646236))) (node (node (node (lf 106507) (lf 128656551280647) (lf 106507) (lf 106507)) (node (lf 10773348927598900822020) (lf 102266124894252) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874249) (lf 1026930673720262728) (lf 57729796874249) (lf 57729796874249)) (node (lf 1827007) (lf 828747003763834900) (lf 1827007) (lf 1827007))) (node (node (lf 1204243) (lf 702645112806801432) (lf 1204243) (lf 1204243)) (node (lf 26941055131685) (lf 102266661961780) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 15705260144) (lf 6375989319) (lf 6375989319)) (node (lf 3440941) (lf 909828290536620064) (lf 3440941) (lf 3440941))) (node (node (lf 18143619768329) (lf 8412670144302153367576) (lf 18143619768329) (lf 18143619768329)) (node (lf 828761849185206420) (lf 954863183003811894) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122060287918278) (lf 12349374500) (lf 122060287918278) (lf 122060287918278)) (node (lf 3482023) (lf 909831585313407038) (lf 3482023) (lf 3482023))) (node (node (lf 87971467575436) (lf 102265051349020) (lf 87971467575436) (lf 87971467575436)) (node (lf 8338874188302428700867) (lf 15704998008) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 7674638242969750470664) (lf 1892455) (lf 1892455)) (lf 94565516541963))))) (node (node (node (node (node (lf 286725) (lf 918833285130780683) (lf 286725) (lf 286725)) (node (lf 4228128799) (lf 1026906483658850332) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 128656282812480) (lf 55530505183301) (lf 55530505183301)) (node (lf 1612349146718330918) (lf 891813890416492552) (lf 1612349146718330918) (lf 1612349146718330918))) (node (node (lf 42333143965709) (lf 116557293027412) (lf 42333143965709) (lf 42333143965709)) (node (lf 125905692565667) (lf 119858310676524) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502125765) (lf 128656283140168) (lf 119310502125765) (lf 119310502125765)) (node (lf 3195139) (lf 7674566191972782178324) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 7822194189957278826520) (lf 10403094675) (lf 10403094675)) (node (lf 1351106279510458380) (lf 1026919677798383668) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966989007) (lf 125351842578528) (lf 14966989007) (lf 14966989007)) (node (lf 3309873) (lf 7674728328156437577760) (lf 3309873) (lf 3309873))) (node (node (lf 10330573015638421454868) (lf 119856968761368) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 170428463505446) (lf 128657491673142) (lf 170428463505446) (lf 170428463505446)) (node (lf 1777753) (lf 114361021104176) (lf 1777753) (lf 1777753)) (node (lf 3408249) (lf 7969930296323065118788) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597603) (lf 128655074705419) (lf 1597603) (lf 1597603)) (node (lf 14966579351) (lf 954848889352650780) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 116556286296128) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755017) (lf 8191291192222633558024) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 774704907479523460) (lf 15705260167) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 10847144907794593103878) (lf 8486421102795223040044) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175202411205714526218) (lf 128656551444556) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 3195149) (lf 828752501456273430) (lf 3195149) (lf 3195149))) (node (node (lf 83417800140907063963435012) (lf 8486313005409049673752) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243499) (lf 918833286473154612) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192777) (lf 126451891175526) (lf 62128917192777) (lf 62128917192777)) (node (lf 3522881) (lf 7674737337554715590692) (lf 3522881) (lf 3522881))) (node (node (lf 101715631349897) (lf 1035911485232824344) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416639157) (lf 12483166272) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 5903588682303826657288) (lf 122610245066955) (lf 122610245066955)) (lf 810731504870522904))) (node (node (node (lf 11074117765) (lf 12483354744) (lf 11074117765) (lf 11074117765)) (node (lf 725166411895472272) (lf 8486529180390187106332) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 13490512067) (lf 126451354222656) (lf 13490512067) (lf 13490512067)) (node (lf 62129856897071) (lf 720652913172807692) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1302663) (lf 125351842578439) (lf 1302663) (lf 1302663)) (node (lf 11879620745) (lf 1035922479141093420) (lf 11879620745) (lf 11879620745)) (node (lf 1679437) (lf 119860995489876) (lf 1679437) (lf 1679437)) (node (lf 3490073) (lf 972859989864153110) (lf 3490073) (lf 3490073))) (node (node (lf 117110136283269) (lf 128655343943704) (lf 117110136283269) (lf 117110136283269)) (node (lf 62126769446957) (lf 119858847940660) (lf 62126769446957) (lf 62126769446957)) (node (lf 1794259) (lf 87970325725196) (lf 1794259) (lf 1794259)) (node (lf 3440973) (lf 891806191687614506) (lf 3440973) (lf 3440973))) (node (node (lf 120407194837147) (lf 837768497206820892) (lf 120407194837147) (lf 120407194837147)) (node (lf 1432179319744348190) (lf 112162669264972) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1826975) (lf 6493929528659879837704) (lf 1826975) (lf 1826975)) (lf 102265050595339))) (node (node (node (lf 9739988966106397196292) (lf 109960223260744) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15235113123) (lf 8486313016404165951532) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 1026940575230492744) (lf 57730333745223) (lf 57730333745223)) (node (lf 1657386792259289136) (lf 936849886958714892) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 5436219409) (lf 6641530511643681980440) (lf 5436219409) (lf 5436219409)) (node (lf 129204227498147) (lf 819754095744565300) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362968260748) (lf 125358956118112) (lf 114362968260748) (lf 114362968260748)) (node (lf 3195173) (lf 7305649331493499338784) (lf 3195173) (lf 3195173))) (node (node (lf 10268893331) (lf 900803495874592792) (lf 10268893331) (lf 10268893331)) (node (lf 6863008549520194945170) (lf 98964100481076) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 972894631594852500) (lf 111061009776666) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3424613) (lf 972885284000301124) (lf 3424613) (lf 3424613))) (node (node (lf 18143888187405) (lf 1053942378832248860) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 15704997984) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 828752500516749320) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 102266124468235)))) (node (node (node (node (lf 286739) (lf 119858847449099) (lf 286739) (lf 286739)) (node (lf 6375596059) (lf 7527172387765978988572) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 119860458258496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127008828350631) (lf 101164197412872) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017446539126980612) (lf 1035944471588290644) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15369347237) (lf 94565516705836) (lf 15369347237) (lf 15369347237)) (node (lf 119310502125705) (lf 954875277631717452) (lf 119310502125705) (lf 119310502125705)) (node (lf 3293443) (lf 7674737328758622568468) (lf 3293443) (lf 3293443))) (node (node (lf 12013723795) (lf 8486276976612030644248) (lf 12013723795) (lf 12013723795)) (node (lf 97318390292621) (lf 98964100087860) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 126451891093600) (lf 16040714443) (lf 16040714443)) (node (lf 3506485) (lf 891800694129475616) (lf 3506485) (lf 3506485))) (node (node (lf 84122774184073) (lf 119856968957976) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957927) (lf 128655075049526) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 1507432) (lf 66526426865737) (lf 66526426865737)) (node (lf 3506553) (lf 7969930297422576746566) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483101701) (lf 112162668904455) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293663) (lf 954848890426392604) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377182341) (lf 15705260096) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642313) (lf 1071931485487693832) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918828892453707908) (lf 125353386082400) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12282355879) (lf 8412670155297269645356) (lf 12282355879) (lf 12282355879)) (node (lf 120410282221763) (lf 1026932872743518284) (lf 120410282221763) (lf 120410282221763)) (node (lf 3211535) (lf 7453250300183650320406) (lf 3211535) (lf 3211535))) (node (node (lf 99516339626131) (lf 819738699360550936) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 918833288083767348) (lf 11879702699) (lf 11879702699)) (node (lf 101553901283135817486237712) (lf 82472499068936) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3211591) (lf 7674737338654227218470) (lf 3211591) (lf 3211591))) (node (node (lf 7969714099905612644488) (lf 6641602571436743295004) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101717040857240) (lf 119860190724168) (lf 101717040857240) (lf 101717040857240)) (node (lf 122060489244874) (lf 7674476113383164837896) (lf 122060489244874) (lf 122060489244874)) (lf 119856969080856))) (node (node (node (lf 13221798021) (lf 116553870213131) (lf 13221798021) (lf 13221798021)) (node (lf 88521156264080) (lf 1053968767111708700) (lf 88521156264080) (lf 88521156264080)) (node (lf 15503794375) (lf 8053981248) (lf 15503794375) (lf 15503794375)) (node (lf 131407411994799) (lf 7969732107153134878732) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695903) (lf 128658296324107) (lf 1695903) (lf 1695903)) (node (lf 101166882275492) (lf 8486529189186280128556) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388872717) (lf 116555749523540) (lf 44535388872717) (lf 44535388872717)) (node (lf 3244315) (lf 828752501724708890) (lf 3244315) (lf 3244315))) (node (node (lf 7822230218758660702340) (lf 954846689523925016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702701) (lf 128654940831796) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 114358605185036) (lf 14698569875) (lf 14698569875)) (node (lf 3178833) (lf 972878686393663536) (lf 3178833) (lf 3178833))) (node (node (lf 102815008776339) (lf 7822230220953321111580) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325103) (lf 1035944475010842708) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401457250336) (lf 7969669054559328321544) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 119857236639755))) (node (node (node (lf 9740205143287027277830) (lf 109960223391816) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 55528357404707) (lf 819749696624312364) (lf 55528357404707) (lf 55528357404707)) (node (lf 57729796874309) (lf 119860190183496) (lf 57729796874309) (lf 57729796874309)) (node (lf 15168323762) (lf 891789699013197836) (lf 15168323762) (lf 15168323762))) (node (node (lf 14026940557) (lf 7526974227183351070744) (lf 14026940557) (lf 14026940557)) (node (lf 129205167022243) (lf 954865387664212020) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465227) (lf 1035953273251348580) (lf 5436465227) (lf 5436465227)) (node (lf 3211559) (lf 7231871362397781671968) (lf 3211559) (lf 3211559))) (node (node (lf 10671546515) (lf 918817893310365720) (lf 10671546515) (lf 10671546515)) (node (lf 169328347742228) (lf 119858981765174) (lf 169328347742228) (lf 169328347742228)) (node (lf 14564352199) (lf 12349341728) (lf 14564352199) (lf 14564352199)) (node (lf 3359079) (lf 108864000032838) (lf 3359079) (lf 3359079))) (node (node (lf 1279039888305586188) (lf 918836589034569756) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 128658162794596) (lf 14161584323) (lf 14161584323)) (node (lf 195719848296484) (lf 7969741112153366380552) (lf 195719848296484) (lf 195719848296484)) (lf 954857688062918700)))) (node (node (node (node (lf 1106053) (lf 1026919677798285323) (lf 1106053) (lf 1106053)) (node (lf 10805829787) (lf 8412616103305648078876) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 112157702848576) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008761233574) (lf 882780300735184904) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 112709673787525) (lf 116555749425163) (lf 112709673787525) (lf 112709673787525)) (node (lf 99517413499013) (lf 981894681472860204) (lf 99517413499013) (lf 99517413499013)) (node (lf 119311039013001) (lf 954875279242330188) (lf 119311039013001) (lf 119311039013001)) (node (lf 3482023) (lf 828747003898052630) (lf 3482023) (lf 3482023))) (node (node (lf 7748434236364146507923) (lf 837768496938385432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 792728653582860428) (lf 900818887963639860) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 1053968771943546980) (lf 1712209) (lf 1712209)) (node (lf 3424567) (lf 972865487422292000) (lf 3424567) (lf 3424567))) (node (node (lf 101715094462601) (lf 83570400690200) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 128655075180598) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287234073) (lf 118760544075846) (lf 53332287234073) (lf 53332287234073)) (node (lf 3416479) (lf 972891875701358672) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 14631256071) (lf 4630618117) (lf 4630618117)) (node (lf 53330676293657) (lf 128657491460124) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670170696942895236) (lf 15704260672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 129207851638955) (lf 7969669056758351577100) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385035) (lf 15704580192) (lf 385035) (lf 385035)) (node (lf 8486322024707295297670) (lf 954857687056285740) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509461699) (lf 1035940072535146572) (lf 129206509461699) (lf 129206509461699)) (node (lf 3326223) (lf 999900282413105174) (lf 3326223) (lf 3326223))) (node (node (lf 99516339658901) (lf 102264782454808) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 8486457135990288580660) (lf 11745452199) (lf 11745452199)) (node (lf 941365585509941392) (lf 12349145096) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3342663) (lf 972868785957175334) (lf 3342663) (lf 3342663))) (node (node (lf 7969822190145161560200) (lf 981879287236100124) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 102816351084699) (lf 109963645943880) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 5903624711100845686792) (lf 1826911) (lf 1826911)) (lf 1026904286984699928))) (node (node (node (lf 188423) (lf 126450682822667) (lf 188423) (lf 188423)) (node (lf 11208532131) (lf 128653330415644) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 8412634141893413404744) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 828755799320117260) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731789) (lf 126452897874022) (lf 2214731789) (lf 2214731789)) (node (lf 101166882259080) (lf 1035922479812231212) (lf 101166882259080) (lf 101166882259080)) (node (lf 1495237412451287052) (lf 1026937270790029396) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3440925) (lf 909828290133966874) (lf 3440925) (lf 3440925))) (node (node (lf 30238650343447) (lf 128653061521432) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550840499) (lf 1053967669210677300) (lf 12550840499) (lf 12550840499)) (node (lf 186922681532436) (lf 12349243412) (lf 186922681532436) (lf 186922681532436)) (node (lf 3539285) (lf 909823888732012592) (lf 3539285) (lf 3539285))) (node (node (lf 981871590655615122) (lf 8486313007608072929308) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 860289795624386718) (lf 14631256160) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772459235) (lf 693629116385280008) (lf 15772459235) (lf 15772459235)) (lf 1035913683047514123))) (node (node (node (lf 13490069641) (lf 112159246516300) (lf 13490069641) (lf 13490069641)) (node (lf 55528894275589) (lf 918836590108311596) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259970569) (lf 109959216627784) (lf 57729259970569) (lf 57729259970569)) (node (lf 206716307046488) (lf 828744804740546580) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 11879587985) (lf 8412417942723020161048) (lf 11879587985) (lf 11879587985)) (node (lf 1053944578930204834) (lf 1035930180957028404) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5302214727) (lf 128658297274470) (lf 5302214727) (lf 5302214727)) (node (lf 3244331) (lf 747685506053357600) (lf 3244331) (lf 3244331))) (node (node (lf 1253401) (lf 918817894920978456) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 981896881167237174) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564253847) (lf 114359947362336) (lf 14564253847) (lf 14564253847)) (node (lf 3408241) (lf 118759604682840) (lf 3408241) (lf 3408241))) (node (node (lf 88521223348365) (lf 1026922980091658268) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 126456320360550) (lf 15235342531) (lf 15235342531)) (node (lf 15369781412) (lf 7453250292487068925960) (lf 15369781412) (lf 15369781412)) (lf 1026915279751708683)))) (node (node (node (node (lf 1204359) (lf 98963563118603) (lf 1204359) (lf 1204359)) (node (lf 10671579287) (lf 1053954473460334620) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 1026937269984591936) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 7674755336560062316552) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95118293049477) (lf 125358956118023) (lf 95118293049477) (lf 95118293049477)) (node (lf 8412526040113556504708) (lf 7822338316140471222316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 972888033719779464) (lf 119860458553420) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 3211529) (lf 7674566193072293806102) (lf 3211529) (lf 3211529))) (node (node (lf 29139004497941) (lf 7822230218754297856024) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 900818889037381684) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 128658162253924) (lf 53331750395977) (lf 53331750395977)) (node (lf 3408193) (lf 882806693040783396) (lf 3408193) (lf 3408193))) (node (node (lf 119307817394325) (lf 1026904285441196056) (lf 119307817394325) (lf 119307817394325)) (node (lf 855785096552530070) (lf 14631256128) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14564368537) (lf 13959495760) (lf 14564368537) (lf 14564368537)) (lf 9060483083))) (node (node (node (lf 10000343173) (lf 126456320278539) (lf 10000343173) (lf 10000343173)) (node (lf 87046201075363972919787536) (lf 1035913683048071196) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027628456416746422278) (lf 128658162090048) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 129207784521898) (lf 6272613637970259607564) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1187975) (lf 9060679776) (lf 1187975) (lf 1187975)) (node (lf 12416589991) (lf 128657491591212) (lf 12416589991) (lf 12416589991)) (node (lf 1053955576194228418) (lf 119860995293268) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 3227927) (lf 7969885235038023893014) (lf 3227927) (lf 3227927))) (node (node (lf 117110136316053) (lf 119859250921496) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 119858847809588) (lf 16040452263) (lf 16040452263)) (node (lf 1745107) (lf 114358336749576) (lf 1745107) (lf 1745107)) (node (lf 3195211) (lf 936849888971980842) (lf 3195211) (lf 3195211))) (node (node (lf 1270030489893355530) (lf 1053936881274028060) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 102816283967642) (lf 112162669068364) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967070879) (lf 7453151213295266594824) (lf 14967070879) (lf 14967070879)) (lf 83571944390680))) (node (node (node (lf 1237127) (lf 954873081225707592) (lf 1237127) (lf 1237127)) (node (lf 11476983971) (lf 7822230229749414133804) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 954873078608461896) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856716849) (lf 7674611223571009454092) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473609) (lf 15704457227) (lf 3288473609) (lf 3288473609)) (node (lf 1342097980609806346) (lf 819754092523339828) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 112713566560397) (lf 1035944470581657684) (lf 112713566560397) (lf 112713566560397)) (node (lf 3178785) (lf 891797395594592282) (lf 3178785) (lf 3178785))) (node (node (lf 10256632915856673923078) (lf 7822320290746845429784) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12282388643) (lf 1035926877858742324) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 12349259798) (lf 117112149942421) (lf 117112149942421)) (node (lf 3440993) (lf 972881985465417790) (lf 3440993) (lf 3440993))) (node (node (lf 1286173) (lf 819740898383806492) (lf 1286173) (lf 1286173)) (node (lf 1441187619047604256) (lf 14631256176) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 7674566185375712411656) (lf 15504007363) (lf 15504007363)) (lf 85769960259595))) (node (node (node (lf 221195) (lf 128656551280651) (lf 221195) (lf 221195)) (node (lf 11611185315) (lf 1026922981165400108) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745161) (lf 1026930674257133640) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040845503) (lf 6051252713483388846100) (lf 16040845503) (lf 16040845503))) (node (node (lf 1543675923) (lf 6641602569237720039448) (lf 1543675923) (lf 1543675923)) (node (lf 26941055131661) (lf 918833285130879028) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 15705260152) (lf 7449731143) (lf 7449731143)) (node (lf 3457325) (lf 972878685319921696) (lf 3457325) (lf 3457325))) (node (node (lf 48930482233367) (lf 8486457120597125791768) (lf 48930482233367) (lf 48930482233367)) (node (lf 99517749035156) (lf 8486457137089800208438) (lf 99517749035156) (lf 99517749035156)) (node (lf 122060287918230) (lf 107763145932836) (lf 122060287918230) (lf 122060287918230)) (node (lf 3506545) (lf 7674737355146901635140) (lf 3506545) (lf 3506545))) (node (node (lf 86321998758028) (lf 900805692213428252) (lf 86321998758028) (lf 86321998758028)) (node (lf 1613893) (lf 12483231856) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 7969786148149640167432) (lf 61029942616103) (lf 61029942616103)) (lf 94567060668460))))) (node (node (node (node (node (lf 548869) (lf 954862086109429812) (lf 548869) (lf 548869)) (node (lf 6375612447) (lf 128653329956892) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 109958679560256) (lf 55531042054213) (lf 55531042054213)) (node (lf 1612345848116068390) (lf 936849886690279432) (lf 1612345848116068390) (lf 1612345848116068390))) (node (node (lf 42334217805837) (lf 116554675683339) (lf 42334217805837) (lf 42334217805837)) (node (lf 125906229436579) (lf 94564442964012) (lf 125906229436579) (lf 125906229436579)) (node (lf 110514274869385) (lf 128656283205704) (lf 110514274869385) (lf 110514274869385)) (node (lf 3227907) (lf 720657311219318804) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 981879286967664664) (lf 12013707411) (lf 12013707411)) (node (lf 1351104630041640972) (lf 1035926877187342388) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040730831) (lf 125352379449440) (lf 16040730831) (lf 16040730831)) (node (lf 3391797) (lf 882793494874718240) (lf 3391797) (lf 3391797))) (node (node (lf 10330573015638421454856) (lf 1026940572009267224) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 170428463505430) (lf 119858982158390) (lf 170428463505430) (lf 170428463505430)) (node (lf 53332287332425) (lf 11812012080) (lf 53332287332425) (lf 53332287332425)) (node (lf 3424633) (lf 936856481612562500) (lf 3424633) (lf 3424633)))) (node (node (node (lf 873787397950718084) (lf 100063074762763) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 14966841503) (lf 8412670146501176623132) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 14630518848) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642341) (lf 936823496263729160) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918820095555379332) (lf 14630649867) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10847144912193109417990) (lf 918828889500385324) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1486229663507824650) (lf 112158239883340) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 3244301) (lf 7969732112650693017622) (lf 3244301) (lf 3244301))) (node (node (lf 86321931657363) (lf 1053941279052169240) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 8412634130898297126964) (lf 4228243495) (lf 4228243495)) (node (lf 53331750363153) (lf 15704457328) (lf 53331750363153) (lf 53331750363153)) (node (lf 3547567) (lf 891802893152731172) (lf 3547567) (lf 3547567))) (node (node (lf 119307817394313) (lf 128653061914648) (lf 119307817394313) (lf 119307817394313)) (node (lf 101717107974297) (lf 12483231808) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245066907) (lf 6272523563778688778248) (lf 122610245066907) (lf 122610245066907)) (lf 900803497418096664))) (node (node (node (lf 13221601413) (lf 12483231755) (lf 13221601413) (lf 13221601413)) (node (lf 88521290514584) (lf 1053967667600064540) (lf 88521290514584) (lf 88521290514584)) (node (lf 127007083520195) (lf 126451891093568) (lf 127007083520195) (lf 127007083520195)) (node (lf 1648378493358686254) (lf 828752500785184780) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433735) (lf 125353386180708) (lf 1433735) (lf 1433735)) (node (lf 12416491657) (lf 128654403960876) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921925) (lf 1026937269984690260) (lf 44535388921925) (lf 44535388921925)) (node (lf 3522841) (lf 999881587628425238) (lf 3522841) (lf 3522841))) (node (node (lf 6641530511650192507012) (lf 102264782848024) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695672337) (lf 119858848006196) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728707) (lf 90169349013516) (lf 1728707) (lf 1728707)) (node (lf 3457357) (lf 7674755355251759988778) (lf 3457357) (lf 3457357))) (node (node (lf 102814874558611) (lf 810733699129049116) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309487) (lf 119860996030548) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332689952801) (lf 828744803935240200) (lf 53332689952801) (lf 53332689952801)) (lf 85766202163211))) (node (node (node (lf 79791760533807327459983364) (lf 1026930675263766600) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8338730055520019054755) (lf 1053941280394346540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 1035947774485250120) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859795) (lf 101164465848332) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 837755302798655512) (lf 9731940489) (lf 9731940489)) (node (lf 129205167038635) (lf 102266661503028) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713499443340) (lf 15705260128) (lf 112713499443340) (lf 112713499443340)) (node (lf 3227941) (lf 7674584212968361459744) (lf 3227941) (lf 3227941))) (node (node (lf 100615985504407) (lf 900803496411463704) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482805) (lf 128655344189494) (lf 1482805) (lf 1482805)) (node (lf 117112082825364) (lf 90170691190816) (lf 117112082825364) (lf 117112082825364)) (node (lf 3457381) (lf 107764488405060) (lf 3457381) (lf 3457381))) (node (node (lf 1279039888305635348) (lf 819740901605031964) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033746499) (lf 12483166304) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 7969732104954111623176) (lf 1876069) (lf 1876069)) (lf 94562295316491)))) (node (node (node (node (lf 548883) (lf 98962489376775) (lf 548883) (lf 548883)) (node (lf 4228112407) (lf 7822320292945868685340) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342723) (lf 112156629106752) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143297191) (lf 7305793433487435923464) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017453136196747268) (lf 128657088634964) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12148056197) (lf 94566053576748) (lf 12148056197) (lf 12148056197)) (node (lf 119311039013061) (lf 8412670172889455689804) (lf 119311039013061) (lf 119311039013061)) (node (lf 3318163) (lf 891794097059708948) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 1053936881005592600) (lf 14161207443) (lf 14161207443)) (node (lf 95119232770189) (lf 7527172400960118521908) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 15704391776) (lf 14966972615) (lf 14966972615)) (node (lf 3522869) (lf 909815092638990368) (lf 3522869) (lf 3522869))) (node (node (lf 101715094462613) (lf 1026904284635856920) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957911) (lf 1053967669344895030) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972287513) (lf 118760007204926) (lf 48933972287513) (lf 48933972287513)) (node (lf 3539321) (lf 936857581124190278) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630585349) (lf 112162668904459) (lf 4630585349) (lf 4630585349)) (node (lf 35736342732825) (lf 954848890963263516) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412670172896167502018) (lf 14630649920) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407411962059) (lf 828743704692031500) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 139275) (lf 125351037239307) (lf 139275) (lf 139275)) (node (lf 15503581351) (lf 8486457131592242069548) (lf 15503581351) (lf 15503581351)) (node (lf 129206375243971) (lf 1026932873280389196) (lf 129206375243971) (lf 129206375243971)) (node (lf 3244303) (lf 7969786155846221561878) (lf 3244303) (lf 3244303))) (node (node (lf 117108525670547) (lf 819738701508034584) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 981901279079596084) (lf 11879702695) (lf 11879702695)) (node (lf 114912858317001) (lf 84671522357256) (lf 114912858317001) (lf 114912858317001)) (node (lf 3227975) (lf 891803992664358950) (lf 3227975) (lf 3227975))) (node (node (lf 7969822190145161576596) (lf 774704902110019612) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911276715) (lf 109963645812808) (lf 105015911276715) (lf 105015911276715)) (node (lf 122060489244826) (lf 7969624018563054534664) (lf 122060489244826) (lf 122060489244826)) (lf 83569326358535))) (node (node (node (lf 7231862348606289805445) (lf 14630838336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2617548835) (lf 1035913683719208988) (lf 2617548835) (lf 2617548835)) (node (lf 15503777987) (lf 7822338331533634011208) (lf 15503777987) (lf 15503777987)) (node (lf 16040943823) (lf 738667311682322444) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695919) (lf 126451354222599) (lf 1695919) (lf 1695919)) (node (lf 96768164659336) (lf 1053967668673806380) (lf 96768164659336) (lf 96768164659336)) (node (lf 1495239061920104516) (lf 116556286394452) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3277083) (lf 828755800259641370) (lf 3277083) (lf 3277083))) (node (node (lf 7822230220957683957892) (lf 119856968499224) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879686289) (lf 98963563479092) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 118756651761676) (lf 1744981) (lf 1744981)) (node (lf 3391829) (lf 7305766433879904206896) (lf 3391829) (lf 3391829))) (node (node (lf 120409073901723) (lf 981883685282676764) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 128657089052756) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738332016672) (lf 675614717875765256) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 1026906483658555399))) (node (node (node (lf 10268778629) (lf 109960223457352) (lf 10268778629) (lf 10268778629)) (node (lf 55528894275619) (lf 8412535047308448284716) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120437257) (lf 1026930672914923592) (lf 44535120437257) (lf 44535120437257)) (node (lf 206716307046488) (lf 909804097522712588) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10805715081) (lf 7822122132363240767512) (lf 10805715081) (lf 10805715081)) (node (lf 837765199746654370) (lf 119859251150900) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5436465223) (lf 128658163056740) (lf 5436465223) (lf 5436465223)) (node (lf 3309863) (lf 7305658338692754096160) (lf 3309863) (lf 3309863))) (node (node (lf 12282159251) (lf 8412634115505134338072) (lf 12282159251) (lf 12282159251)) (node (lf 169328347742228) (lf 1026920777310011446) (lf 169328347742228) (lf 169328347742228)) (node (lf 14564352151) (lf 104464342564896) (lf 14564352151) (lf 14564352151)) (node (lf 3457383) (lf 972888582535184458) (lf 3457383) (lf 3457383))) (node (node (lf 88521223397525) (lf 954865386053599260) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 125356808732772) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727093284) (lf 747672311913824264) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 954857684640038923)))) (node (node (node (node (lf 1204357) (lf 1035926879402246196) (lf 1204357) (lf 1204357)) (node (lf 10805829783) (lf 1053952274437046300) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 112158239719488) (lf 125907840311491) (lf 125907840311491)) (node (lf 130857387475110) (lf 7674737322161552801800) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 95118293082253) (lf 116557293224020) (lf 95118293082253) (lf 95118293082253)) (node (lf 125906229502117) (lf 900814489917128748) (lf 125906229502117) (lf 125906229502117)) (node (lf 972891882211819716) (lf 119860458422348) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 3514795) (lf 6125039690877872898070) (lf 3514795) (lf 3514795))) (node (node (lf 1220629) (lf 810731500105793560) (lf 1220629) (lf 1220629)) (node (lf 96768634470540) (lf 8412616116499787612212) (lf 96768634470540) (lf 96768634470540)) (node (lf 62127843434573) (lf 1035953266137808996) (lf 62127843434573) (lf 62127843434573)) (node (lf 3522871) (lf 8781623044573571514400) (lf 3522871) (lf 3522871))) (node (node (lf 119307280507017) (lf 83570937561112) (lf 119307280507017) (lf 119307280507017)) (node (lf 100617327796375) (lf 109963645616192) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769369) (lf 13288407110) (lf 66526963769369) (lf 66526963769369)) (node (lf 3383707) (lf 999913473465630800) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 14631256075) (lf 2483200005) (lf 2483200005)) (node (lf 53330676293649) (lf 119857237327900) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670172895966150788) (lf 7516979264) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130857656139978) (lf 6272586616372495335436) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 647179) (lf 15704260619) (lf 647179) (lf 647179)) (node (lf 11879637157) (lf 119858310938668) (lf 11879637157) (lf 11879637157)) (node (lf 129207314800843) (lf 128656551575628) (lf 129207314800843) (lf 129207314800843)) (node (lf 3195157) (lf 7305793441184017317910) (lf 3195157) (lf 3195157))) (node (node (lf 117108525703317) (lf 900822190256619544) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 1053958873117524020) (lf 12819226795) (lf 12819226795)) (node (lf 114912791199888) (lf 104462731952136) (lf 114912791199888) (lf 114912791199888)) (node (lf 3375433) (lf 999890383721447462) (lf 3375433) (lf 3375433))) (node (node (lf 1269787) (lf 774704904257503260) (lf 1269787) (lf 1269787)) (node (lf 104466155454634) (lf 109963646009416) (lf 104466155454634) (lf 104466155454634)) (node (lf 192420910841886) (lf 6124985639985762959368) (lf 192420910841886) (lf 192420910841886)) (lf 1035911486239457304))) (node (node (node (lf 319495) (lf 15703998471) (lf 319495) (lf 319495)) (node (lf 11476967587) (lf 85769960947740) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 1053954476413124680) (lf 44535120453701) (lf 44535120453701)) (node (lf 1076488969238724782) (lf 7010528436916257636364) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3288473613) (lf 15704580208) (lf 3288473613) (lf 3288473613)) (node (lf 1400875) (lf 1035922480349102124) (lf 1400875) (lf 1400875)) (node (lf 1495239061920055308) (lf 1026937271326900308) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3473693) (lf 999900282681540634) (lf 3473693) (lf 3473693))) (node (node (lf 84022336846697872777953286) (lf 83570400428056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170915) (lf 1026919678603984948) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522401300) (lf 104463537258516) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3277151) (lf 8191291214212866113584) (lf 3277151) (lf 3277151))) (node (node (lf 981886983952629915) (lf 1053941279320604700) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738356162593) (lf 125358956822628) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 6125039683181291503624) (lf 15369789635) (lf 15369789635)) (lf 128653329661963))) (node (node (node (lf 13490135177) (lf 1026932871938015243) (lf 13490135177) (lf 13490135177)) (node (lf 10773132750418740527108) (lf 954865387127341100) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333810761) (lf 8486529204579442917448) (lf 57730333810761) (lf 57730333810761)) (node (lf 1958111) (lf 7674521155976508391444) (lf 1958111) (lf 1958111))) (node (node (lf 14027071633) (lf 1053928084912439320) (lf 14027071633) (lf 14027071633)) (node (lf 1053944579064422562) (lf 128655344173108) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6375989323) (lf 126458467844198) (lf 6375989323) (lf 6375989323)) (node (lf 3309867) (lf 7453250305681208459296) (lf 3309867) (lf 3309867))) (node (node (lf 18143619768341) (lf 981901277200547864) (lf 18143619768341) (lf 18143619768341)) (node (lf 101167217918116) (lf 8486421108292781178934) (lf 101167217918116) (lf 101167217918116)) (node (lf 14967005383) (lf 118757993938976) (lf 14967005383) (lf 14967005383)) (node (lf 3441009) (lf 7453376422963449479230) (lf 3441009) (lf 3441009))) (node (node (lf 720662262378037388) (lf 128655343976476) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 126456320426086) (lf 14161633475) (lf 14161633475)) (node (lf 125909249589412) (lf 765686710423339016) (lf 125909249589412) (lf 125909249589412)) (lf 128654403534855)))) (node (node (node (node (lf 1597575) (lf 98965107179572) (lf 1597575) (lf 1597575)) (node (lf 12819095707) (lf 918820093407363100) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342661) (lf 1035944469373550656) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273498697) (lf 7969903241739952013320) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112710479093893) (lf 125358956118027) (lf 112710479093893) (lf 112710479093893)) (node (lf 1368103) (lf 981896880496148524) (lf 1368103) (lf 1368103)) (node (lf 972891882211819656) (lf 119860458618956) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 3227913) (lf 7969714098252183502870) (lf 3227913) (lf 3227913))) (node (node (lf 46731190542357) (lf 981883685014241304) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228259887) (lf 900818889574252596) (lf 4228259887) (lf 4228259887)) (node (lf 62127843418185) (lf 125352379547748) (lf 62127843418185) (lf 62127843418185)) (node (lf 3440961) (lf 936849888569327652) (lf 3440961) (lf 3440961))) (node (node (lf 101715094446217) (lf 1026904285978066968) (lf 101715094446217) (lf 101715094446217)) (node (lf 828762948696850582) (lf 12483035200) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14564270233) (lf 14496366680) (lf 14564270233) (lf 14564270233)) (lf 702645113813434392))) (node (node (node (lf 11074084997) (lf 15704997895) (lf 11074084997) (lf 11074084997)) (node (lf 88521357631641) (lf 128653330219036) (lf 88521357631641) (lf 88521357631641)) (node (lf 98531217785703672605851654) (lf 125351842578496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071985919098699946) (lf 828750301761896460) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302673) (lf 8053850123) (lf 1302673) (lf 1302673)) (node (lf 11879637129) (lf 119858311069740) (lf 11879637129) (lf 11879637129)) (node (lf 1053962173398221003) (lf 1026940576035799124) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 3277079) (lf 891795196571336726) (lf 3277079) (lf 3277079))) (node (node (lf 99516339626117) (lf 102264782716952) (lf 99516339626117) (lf 99516339626117)) (node (lf 1450033) (lf 1026940573888315444) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 118756383326216) (lf 14698586323) (lf 14698586323)) (node (lf 3244363) (lf 101166479114282) (lf 3244363) (lf 3244363))) (node (node (lf 1270031589404983306) (lf 774704905331245084) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1564735) (lf 1026932877709574220) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 7674512142180183867400) (lf 14967070927) (lf 14967070927)) (lf 774704900767711243))) (node (node (node (lf 1368199) (lf 119860189790215) (lf 1368199) (lf 1368199)) (node (lf 12013854883) (lf 981883686356418604) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 1053958874459701320) (lf 48933703852103) (lf 48933703852103)) (node (lf 1657386792662138960) (lf 765688909446594572) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5435957257) (lf 9060679792) (lf 5435957257) (lf 5435957257)) (node (lf 102816082665643) (lf 7822239241346715402292) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724033677) (lf 128657088446548) (lf 114912724033677) (lf 114912724033677)) (node (lf 3211553) (lf 972862188887408666) (lf 3211553) (lf 3211553))) (node (node (lf 10256632915856606773254) (lf 900803494800850968) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388627) (lf 1035926878395613236) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 104463671476246) (lf 119311307415701) (lf 119311307415701)) (node (lf 3490145) (lf 104465953521726) (lf 3490145) (lf 3490145))) (node (node (lf 18143888236565) (lf 7822239228152575868956) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441187619047604256) (lf 14631256184) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 7969714090555602108424) (lf 15504007331) (lf 15504007331)) (lf 810742499986800684))) (node (node (node (lf 352267) (lf 112158239719435) (lf 352267) (lf 352267)) (node (lf 12148056227) (lf 128655344107564) (lf 12148056227) (lf 12148056227)) (node (lf 99135164195684672269221896) (lf 1053968770064498760) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15973728446) (lf 6125039689778361270292) (lf 15973728446) (lf 15973728446))) (node (node (lf 1812111379) (lf 837764098891808792) (lf 1812111379) (lf 1812111379)) (node (lf 24741897609229) (lf 954862082686713908) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 14630715504) (lf 7449862223) (lf 7449862223)) (node (lf 3506477) (lf 101165808025632) (lf 3506477) (lf 3506477))) (node (node (lf 48929945346057) (lf 1053958871238475800) (lf 48929945346057) (lf 48929945346057)) (node (lf 101167217803412) (lf 1053958873251741750) (lf 101167217803412) (lf 101167217803412)) (node (lf 118761350283414) (lf 11140923430) (lf 118761350283414) (lf 118761350283414)) (node (lf 3539313) (lf 7969885260326791331908) (lf 3539313) (lf 3539313))) (node (node (lf 87971467526284) (lf 918820090991345692) (lf 87971467526284) (lf 87971467526284)) (node (lf 55530505150531) (lf 954873077803057216) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273252903) (lf 792708308187611144) (lf 57731273252903) (lf 57731273252903)) (lf 94566053412875))))) (node (node (node (node (node (lf 155659) (lf 954862082686615563) (lf 155659) (lf 155659)) (node (lf 2080595991) (lf 85769423683612) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 109959216431168) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 972878683709308936) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 80999653353768227677749252) (lf 1026937272333533268) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148121765) (lf 1026915279751872556) (lf 12148121765) (lf 12148121765)) (node (lf 119311039013063) (lf 109959216758856) (lf 119311039013063) (lf 119311039013063)) (node (lf 3252619) (lf 828752501322055700) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 774702705234247704) (lf 14161191059) (lf 14161191059)) (node (lf 1351106279510409228) (lf 128654940569652) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13893198023) (lf 128658296324192) (lf 13893198023) (lf 13893198023)) (node (lf 3424565) (lf 7674737335355692335136) (lf 3424565) (lf 3424565))) (node (node (lf 10330573015638421438472) (lf 128657491427352) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 170427993604118) (lf 119858982223926) (lf 170427993604118) (lf 170427993604118)) (node (lf 66526963769429) (lf 13960151120) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 972885278631592004) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 100063611633675) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843104918) (lf 8486457122796149047324) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 125358956118080) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454227529) (lf 972852293282758664) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 918828891648401540) (lf 14630838392) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12282290339) (lf 981901278542725164) (lf 12282290339) (lf 12282290339)) (node (lf 120410416455883) (lf 8486529206778466173004) (lf 120410416455883) (lf 120410416455883)) (node (lf 3260685) (lf 747680008495218710) (lf 3260685) (lf 3260685))) (node (node (lf 99516071190675) (lf 810731503327019032) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 1053954475070947380) (lf 7449468967) (lf 7449468967)) (node (lf 62127843385361) (lf 76974940848136) (lf 62127843385361) (lf 62127843385361)) (node (lf 3178821) (lf 936838889426518052) (lf 3178821) (lf 3178821))) (node (node (lf 119309428072601) (lf 128653061980184) (lf 119309428072601) (lf 119309428072601)) (node (lf 12416639129) (lf 918844287629230152) (lf 12416639129) (lf 12416639129)) (node (lf 122610245001371) (lf 828739306377019400) (lf 122610245001371) (lf 122610245001371)) (lf 918817895927611416))) (node (node (node (lf 11074183301) (lf 109960223064128) (lf 11074183301) (lf 11074183301)) (node (lf 88521290514576) (lf 1026906484464451612) (lf 88521290514576) (lf 88521290514576)) (node (lf 13893181639) (lf 15704391744) (lf 13893181639) (lf 13893181639)) (node (lf 16040943847) (lf 7231862344203410636812) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695879) (lf 125351842578443) (lf 1695879) (lf 1695879)) (node (lf 12416589961) (lf 94565516967980) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921869) (lf 1035944469373648980) (lf 44535388921869) (lf 44535388921869)) (node (lf 3162395) (lf 828750302701420570) (lf 3162395) (lf 3162395))) (node (node (lf 7822122132367603810436) (lf 102264782913560) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446929) (lf 1026919677798645812) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728659) (lf 96766418878476) (lf 1728659) (lf 1728659)) (node (lf 3490125) (lf 936842187961401386) (lf 3490125) (lf 3490125))) (node (node (lf 120407060603027) (lf 7379508363183486566428) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911309471) (lf 116560715579476) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457315920) (lf 7305586267904576503816) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 918820090991050763))) (node (node (node (lf 9740205138888510980100) (lf 1035937874518523976) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351717) (lf 810742498443296812) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 128657491820616) (lf 57729259986953) (lf 57729259986953)) (node (lf 1859763) (lf 7969876222341210996748) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 702645109048705048) (lf 10805715085) (lf 10805715085)) (node (lf 129204361715875) (lf 900822192135667764) (lf 129204361715875) (lf 129204361715875)) (node (lf 114362968211596) (lf 14630649952) (lf 114362968211596) (lf 114362968211596)) (node (lf 3309861) (lf 7969732118148251156512) (lf 3309861) (lf 3309861))) (node (node (lf 10671562903) (lf 7822338305145354944536) (lf 10671562903) (lf 10671562903)) (node (lf 20669964324) (lf 900819985864589366) (lf 20669964324) (lf 20669964324)) (node (lf 118761551593620) (lf 91270202834976) (lf 118761551593620) (lf 118761551593620)) (node (lf 3506533) (lf 936857586492899398) (lf 3506533) (lf 3506533))) (node (node (lf 1279039888305635340) (lf 102265050890268) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 12483231840) (lf 13356277955) (lf 13356277955)) (node (lf 195720049893444) (lf 7305658325498614562824) (lf 195720049893444) (lf 195720049893444)) (lf 900814492534374444)))) (node (node (node (node (lf 548899) (lf 98962489376779) (lf 548899) (lf 548899)) (node (lf 6375596055) (lf 981894680399118364) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 1026932871938015296) (lf 117111478853827) (lf 117111478853827)) (node (lf 130857387704518) (lf 7674728314962298044424) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 86321394720901) (lf 128657088217099) (lf 86321394720901) (lf 86321394720901)) (node (lf 15369412773) (lf 7527172396562072010796) (lf 15369412773) (lf 15369412773)) (node (lf 114912455598217) (lf 1053958874728136780) (lf 114912455598217) (lf 114912455598217)) (node (lf 3326211) (lf 936830093333495828) (lf 3326211) (lf 3326211))) (node (node (lf 12013756563) (lf 774702706307989528) (lf 12013756563) (lf 12013756563)) (node (lf 97318390243469) (lf 7822320306140008218676) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 15704457312) (lf 16040714439) (lf 16040714439)) (node (lf 3359031) (lf 8191291205416773091360) (lf 3359031) (lf 3359031))) (node (node (lf 119307280507029) (lf 1035911484024815640) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091751) (lf 1026920778115612726) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865689) (lf 12751536190) (lf 66526426865689) (lf 66526426865689)) (node (lf 3187075) (lf 972886378143219782) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 116560715898964) (lf 1409392645) (lf 1409392645)) (node (lf 53328528777241) (lf 119857237196828) (lf 53328528777241) (lf 53328528777241)) (node (lf 7822338331541218279556) (lf 14630715456) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407411962027) (lf 6272568601973985820684) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647185) (lf 126452897726560) (lf 647185) (lf 647185)) (node (lf 15503646887) (lf 1053958872580653100) (lf 15503646887) (lf 15503646887)) (node (lf 129207314784459) (lf 1053968770332934220) (lf 129207314784459) (lf 129207314784459)) (node (lf 3260687) (lf 936849887629803542) (lf 3260687) (lf 3260687))) (node (node (lf 117110136283283) (lf 8486322012608304431128) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 954862083492184116) (lf 12819243183) (lf 12819243183)) (node (lf 114912724066449) (lf 87970057289736) (lf 114912724066449) (lf 114912724066449)) (node (lf 3260743) (lf 8191291208715307974694) (lf 3260743) (lf 3260743))) (node (node (lf 7969822186296669536392) (lf 7527046286976412385308) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911276699) (lf 1026930678686318664) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060489179290) (lf 630578721601978376) (lf 122060489179290) (lf 122060489179290)) (lf 83571944194072))) (node (node (node (lf 1105927) (lf 14630256651) (lf 1105927) (lf 1105927)) (node (lf 2885984291) (lf 1035913684256079900) (lf 2885984291) (lf 2885984291)) (node (lf 15503843527) (lf 981896882375196744) (lf 15503843527) (lf 15503843527)) (node (lf 16040943791) (lf 7674593209172499939340) (lf 16040943791) (lf 16040943791))) (node (node (lf 927837191354318982) (lf 126452897808486) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101166211170440) (lf 1026915280557473836) (lf 101166211170440) (lf 101166211170440)) (node (lf 12248998395249496195084) (lf 8486529211176512684116) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3326235) (lf 7453250302382673575962) (lf 3326235) (lf 3326235))) (node (node (lf 7822230220957885309060) (lf 83569326686232) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 97318457409680) (lf 98964100350004) (lf 97318457409680) (lf 97318457409680)) (node (lf 186922882998340) (lf 9396092940) (lf 186922882998340) (lf 186922882998340)) (node (lf 3424597) (lf 7969876242132420296752) (lf 3424597) (lf 3424597))) (node (node (lf 120409073868947) (lf 810733701276532764) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292335) (lf 116560715710548) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401054597152) (lf 5903651732698609958920) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 1026906483658555403))) (node (node (node (lf 13490004101) (lf 954875276826345483) (lf 13490004101) (lf 13490004101)) (node (lf 55528894341157) (lf 1053942379905990700) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745221) (lf 128656283009096) (lf 57730333745221) (lf 57730333745221)) (node (lf 25233924200) (lf 936825695286984716) (lf 25233924200) (lf 25233924200))) (node (node (lf 11879456905) (lf 981870490874511384) (lf 11879456905) (lf 11879456905)) (node (lf 1053937981860438178) (lf 102266661765172) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 6376005711) (lf 125358956216420) (lf 6376005711) (lf 6376005711)) (node (lf 3162411) (lf 7674593220167616217120) (lf 3162411) (lf 3162411))) (node (node (lf 12282224791) (lf 1053954473191899160) (lf 12282224791) (lf 12282224791)) (node (lf 101716973740181) (lf 128655074787382) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967054535) (lf 107762877497376) (lf 14967054535) (lf 14967054535)) (node (lf 3285391) (lf 111063023288394) (lf 3285391) (lf 3285391))) (node (node (lf 88521223397517) (lf 119859250954268) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 125356808798308) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 828755799051681800) (lf 125909316706469) (lf 125909316706469)) (lf 119858310512647)))) (node (node (node (node (lf 1335429) (lf 128654940471303) (lf 1335429) (lf 1335429)) (node (lf 12819112095) (lf 918820092333621276) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 119860995194944) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071983720075411622) (lf 7969885227341442498568) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112710479126669) (lf 14630518791) (lf 112710479126669) (lf 112710479126669)) (node (lf 125905692565637) (lf 1053952275510788140) (lf 125905692565637) (lf 125905692565637)) (node (lf 7969930299079227113608) (lf 1026940575498928204) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 3547567) (lf 828750302432985110) (lf 3547567) (lf 3547567))) (node (node (lf 29139004465171) (lf 7379508360984463310872) (lf 29139004465171) (lf 29139004465171)) (node (lf 95119165653132) (lf 8486403092794760036404) (lf 95119165653132) (lf 95119165653132)) (node (lf 62127843434569) (lf 1035953266674679908) (lf 62127843434569) (lf 62127843434569)) (node (lf 3309887) (lf 765702103586127908) (lf 3309887) (lf 3309887))) (node (node (lf 119309428007063) (lf 8486529178191163850776) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642742935) (lf 112162668904512) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426767385) (lf 13556842570) (lf 66526426767385) (lf 66526426767385)) (node (lf 85770966892555) (lf 1071971067906293840) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 4630814725) (lf 125356808634379) (lf 4630814725) (lf 4630814725)) (node (lf 87045020344130017658339344) (lf 119857237393436) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412670172896167501956) (lf 8053850176) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130857656139946) (lf 828747003226963980) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 647215) (lf 9060614240) (lf 647215) (lf 647215)) (node (lf 12416508069) (lf 1026940573351444524) (lf 12416508069) (lf 12416508069)) (node (lf 129207314768067) (lf 128656551641164) (lf 129207314768067) (lf 129207314768067)) (node (lf 3162391) (lf 882787997316579350) (lf 3162391) (lf 3162391))) (node (node (lf 99516071190661) (lf 918836588766134296) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040452267) (lf 954862084565925940) (lf 16040452267) (lf 16040452267)) (node (lf 114912791167120) (lf 108860778528776) (lf 114912791167120) (lf 114912791167120)) (node (lf 3408201) (lf 7305703380186586021930) (lf 3408201) (lf 3408201))) (node (node (lf 10404098780955983101962) (lf 8412490002516081475612) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 104466155454618) (lf 954875283671515212) (lf 104466155454618) (lf 104466155454618)) (node (lf 14967070927) (lf 828743704423596040) (lf 14967070927) (lf 14967070927)) (lf 128653062103064))) (node (node (node (lf 581639) (lf 15703998475) (lf 581639) (lf 581639)) (node (lf 12013838499) (lf 837768498280562732) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 918844283200045128) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856913489) (lf 7305676342096147333132) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957261) (lf 15704391691) (lf 5435957261) (lf 5435957261)) (node (lf 10994466657705893576714) (lf 128654404157484) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724082885) (lf 1053968770869805140) (lf 114912724082885) (lf 114912724082885)) (node (lf 3490077) (lf 101165405372442) (lf 3490077) (lf 3490077))) (node (node (lf 10256524826167014998022) (lf 83570937298968) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12148170899) (lf 1026919679140855860) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 108861583835156) (lf 119311307530437) (lf 119311307530437)) (node (lf 3318163) (lf 999895881279586352) (lf 3318163) (lf 3318163))) (node (node (lf 981886983818403986) (lf 810733702350274588) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 175926223028272) (lf 126458468450406) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 828750301493461000) (lf 15369789603) (lf 15369789603)) (lf 85769423388683))) (node (node (node (lf 7379382255801213173892) (lf 1035940071326973963) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10773348923200854310916) (lf 119859251085356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852041) (lf 1053967670552854600) (lf 48933703852041) (lf 48933703852041)) (node (lf 1958079) (lf 675621314945531924) (lf 1958079) (lf 1958079))) (node (node (lf 14027202705) (lf 702645112269930520) (lf 14027202705) (lf 14027202705)) (node (lf 1417261) (lf 102266661896244) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 126458467909734) (lf 7449731147) (lf 7449731147)) (node (lf 3391789) (lf 7969786161343779700768) (lf 3391789) (lf 3391789))) (node (node (lf 13745439023113) (lf 954846690329395224) (lf 13745439023113) (lf 13745439023113)) (node (lf 101167217918100) (lf 1053954475205165110) (lf 101167217918100) (lf 101167217918100)) (node (lf 14966907031) (lf 10738270240) (lf 14966907031) (lf 14966907031)) (node (lf 3457393) (lf 7674737351848366751806) (lf 3457393) (lf 3457393))) (node (node (lf 87971467575444) (lf 102265051283484) (lf 87971467575444) (lf 87971467575444)) (node (lf 15235375299) (lf 15704998000) (lf 15235375299) (lf 15235375299)) (node (lf 15369535652) (lf 7305703361494888349704) (lf 15369535652) (lf 15369535652)) (lf 128654403534859)))) (node (node (node (node (lf 1335443) (lf 1035927978913873974) (lf 1335443) (lf 1335443)) (node (lf 14966579355) (lf 918820093944234012) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 128657088217152) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642343) (lf 909801898499457032) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112711552835717) (lf 126458468032614) (lf 112711552835717) (lf 112711552835717)) (node (lf 56628540203047) (lf 918828888426643500) (lf 56628540203047) (lf 56628540203047)) (node (lf 972891882211803272) (lf 1026932871938179148) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 3260681) (lf 720658410730946582) (lf 3260681) (lf 3260681))) (node (node (lf 46732801155093) (lf 810731502253277208) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 7822338320538517733428) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 128658296406118) (lf 62128917192781) (lf 62128917192781)) (node (lf 3473729) (lf 101166076461092) (lf 3473729) (lf 3473729))) (node (node (lf 119307280490633) (lf 1053968766843273240) (lf 119307280490633) (lf 119307280490633)) (node (lf 855785096552431766) (lf 125356808634432) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311307448473) (lf 5460866824533992112136) (lf 119311307448473) (lf 119311307448473)) (lf 774702707851493400))) (node (node (node (lf 13221568645) (lf 12483166215) (lf 13221568645) (lf 13221568645)) (node (lf 88521223381137) (lf 85769423945756) (lf 88521223381137) (lf 88521223381137)) (node (lf 12027736546106405347334) (lf 125352379449408) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1957999) (lf 7674566187574735667212) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 1035953267681312868) (lf 1433745) (lf 1433745)) (node (lf 12416508041) (lf 119858311135276) (lf 12416508041) (lf 12416508041)) (node (lf 1053962173263995074) (lf 128657491918932) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 3293463) (lf 8191291199919214952470) (lf 3293463) (lf 3293463))) (node (node (lf 117108525670533) (lf 1026922979823222808) (lf 117108525670533) (lf 117108525670533)) (node (lf 62125695688749) (lf 1035947773143072820) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916739) (lf 9127657480) (lf 14295916739) (lf 14295916739)) (node (lf 3342667) (lf 7453376411968333201450) (lf 3342667) (lf 3342667))) (node (node (lf 87421711769747) (lf 774704905868115996) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356211759) (lf 128656552181836) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070879) (lf 666607518621007880) (lf 14967070879) (lf 14967070879)) (lf 810733703893778460))) (node (node (node (lf 1630343) (lf 119860190306376) (lf 1630343) (lf 1630343)) (node (lf 15235080355) (lf 810742497369554988) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 954873080219074632) (lf 57729796874311) (lf 57729796874311)) (node (lf 1657386792662138928) (lf 792710507210866700) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3288604689) (lf 8053981195) (lf 3288604689) (lf 3288604689)) (node (lf 129204361732267) (lf 981884786404933684) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362968260804) (lf 128657088512084) (lf 114362968260804) (lf 114362968260804)) (node (lf 3244321) (lf 6125057710773940551712) (lf 3244321) (lf 3244321))) (node (node (lf 87421443301523) (lf 8412616101106624823320) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550824099) (lf 128654940962868) (lf 12550824099) (lf 12550824099)) (node (lf 118761551708356) (lf 93468823470106) (lf 118761551708356) (lf 118761551708356)) (node (lf 3514795) (lf 891820490707484740) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 981884784794320924) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 125356808634464) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442819) (lf 720650714149552136) (lf 15772442819) (lf 15772442819)) (lf 810742494416699403))) (node (node (node (lf 614411) (lf 119860995612756) (lf 614411) (lf 614411)) (node (lf 15369281699) (lf 102266125090860) (lf 15369281699) (lf 15369281699)) (node (lf 99135754527523827993837576) (lf 1035937872975020104) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 3162371) (lf 828750302298767380) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 774702703086764056) (lf 1812127763) (lf 1812127763)) (node (lf 26941055082509) (lf 119858847547444) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 1035953265466703968) (lf 14027448523) (lf 14027448523)) (node (lf 3522861) (lf 855771897110446112) (lf 3522861) (lf 3522861))) (node (node (lf 18143619751945) (lf 954846691403137048) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499191) (lf 119858982027318) (lf 1499191) (lf 1499191)) (node (lf 122060287819926) (lf 12349423658) (lf 122060287819926) (lf 122060287819926)) (node (lf 3252619) (lf 8191246189211708604484) (lf 3252619) (lf 3252619))) (node (node (lf 2214846491) (lf 954848888547180572) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021443) (lf 119860189790272) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808136231) (lf 855785093397463048) (lf 61029808136231) (lf 61029808136231)) (lf 102266661404683))))))
set_option maxRecDepth 524288 in
private def p32948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80481444f589ea40da091c0fd02451de603c905e8ee30804833476f8402406a3b6c07920d91dae23b8fd080cf0144033406380a2018a034c05100d10196028806485430154150408b80f2022a046c07901190b6603e82d8837301ec0dc41bd80f606f221ec0570879021e03c80868877015c21d444180ae110221fc057087d0a9602a82a482bb014c0ae415780a6055a0acc05302b1056e029815a82ab014c0aa44a380fe128a252c07f0949022603c80888ec7147c26642db80fa0b6a0ddc07b03751c4e3c387128ebf1e1c3b147418f261d0237bc7930ded1b463c986d08d0b1dfc34246e58efe1b92392c78f20c919fe3c7867e8e471c94391470d8e4a1c3237fc7250dfd1b6639286d88d8b1c94362475d8ebe1d723a8c75f0ea11d1e3af87468daf1d7c36b47658ef21db23a2c7790e891ce63bc87388eaf1de43b247558f2a1daa38cc7190ee11b9e3ab86e68dc71dbc3aa46838f221a0a347c7910dc5004634780108d171a2c00846898d120042342c68500211a0e34180108cff19fc008423781b2014411b472b80aa1caa0ffc0ff00a6409a0dbc1ff036d0dc60238370891303c424442b380ba0aca228c05f08a105c602d817080ef016403b4733831a1cca7e2c03f1f893e7e02e8f9e846f08dc0314189842a016c0c4901c836f01ec07e81dd036d414e2ef80248df71de437d503f81b640fa38bc7570e2d1cfe38c873e8d8f1e3c36346ed8022414c376507d8206009283dc215019d41e60b3857ca0ef112c2be46f18de20b6a7dbc03f1f6d1abe0ce81f68547015415145778aee0e8205cc6af017141d607b90738a06033a835c01120d61a92837c7290d3140563be87250e460f7a39dc3a707311cb62d985808e570c8480a46ad8e561e4439d46a981721aa4356878f0efe1a64396906f087541c602e832d019d41be002806680170e04005506d804e022a3a5c69d0de514ae3a5852a8d671acc05c506b8efe1a12834c0b90d521e3c34c8066a0cf01440bc8156a0cb1aa405c503580a240d2831c0d900d7014403550358056018a80dc17901b20c6c005c051206a1d5c37682a10016000c80d503580a21a8435f9034a043004405c90210d051bd63ab86f48e67040482446b58e321cca355c6ab0171048e014805101b2077403286b50245418682c83de846f411c11b505f80a20344043806520bb1a7435242d780fa0b5a82dc583035540b6074830f205941663c2871ca0af41544928b35023a275282ad0550236047c514505592fa048447a50538eae1a2a34ac6950ea1414629c85c88f0b1e1c3c246b18d6202e23a6c7930e99413e0ba8368a09b186c7d5502b81ce40aa35ac6b50f221a6a825c505019d1a36072868ca093016c110839102e11bc605c90210de11bbe3c786eea08f1b7c34ec77f0d3940fe02a903ea08b03d4124504386ce4106803866e9f9f00ec7e7503f8052018a351c7910d451c063808348a05b010c05146eb8dd61cc63c886f08dd3035417f83488d1b00e405146818dd21bb4340868d0d321cc4816503d8d5a02e2816d02d00cd40ee3bf872ca0731bb43ab8730a06f0f94220503580c600040aa503389fe033a818d031017140be81780b88d771dfc35d50318d761dfc356502f8d5e1af40aa47038d1a1c0a816c005087940ae0f987768d6f1e3c35b502980a600ac06c81792023018c05c90110d311b363b786cca04f081c0aa502586720e72811c78f0dd11b263c886c88e531e3c39450218f221aaa36dc6db0471407e06f82370172404436d468781721ab434386bb02ad40760808170a037055403190198d6e1e3c34c5017866a0bc280ac2510541404e08481d88e0302e438090118f1e1aa23bbc04101451a4e34987768e2b10642af46978d2e1c52807c25d04be19aa34ac6950f15403611785c8a01705a41ce5009812e139a803c7830e0b1e4c38246918f0a1a4438e83d6a00b0cf41eb500386a20dda800c6950eba17227ffc25900493ff63ae86950e420f627fdc23307b11c3e3ca870e9ff308c41ec4ff78a76166c7fac1350ac11c1e38383d90d221c727f9c3a91fdd3fc603a849c9fdf0d4c09d83768e9f1e1c3a746c38d2a1b0a7f6cfe70cd53fae3698fe98f0e1c1a7f3c01f0042178a7f2c263066e0bba7f1c33505d93f8619982ee8e4f109426f440b88160044393878f0cfd3f7e25784de8a731e143c3875a8a6314c406085389e9f0054010842e9ccf399c17f8f4e9fbb095c12a83ba9fb70edc1dd82551fb30cd4177437186e204140a24fbd87de3ef27ebc10102893f567ea8cb1996218643128cb2996332e430d8cb09fab32b4655861f194d118e2318e2108be385a231cfd11c4a118c70a4fd38182032c1214fd188ea117470c4fcf80b203b40cc80768d7b1dbc35e4fcd86a60dd27e5c0c70049096612b82590cd53f2628484c09f8f19942bd4fc581da01640d2849100ed092e05d80c3048d091612580bd04893f0e28185369f8303241234fbf81e60d3a7dec50709713eee14785f69f6b0fa47da4fb98a02017c24083e708a1122628084889f6f0164078848f00ed3ed626b8fb389fe12e2244c4890a6d3ec614c828500493ebe2ca86709f5b096c1764fab8cde3ea62f48fa78f061d863c987609f4b04440e94fa38a7e15040124fa18686198a7cfc25b06660aca7cec34306013e6e28e85231949) (ReplayFast.packedGroup 6 0x16c02c8dcd08be371a8fcc05f00b2377c22f8dd8a3db016c02c91eca3ef11842368f5ea3eb1a64394843a9e13118422f8e289d77017c02d84611d7605e47844ee78f5e148c3dc4ea5a22217a26f2cea51bca05e477351f380be016c29d857ca3e3381c0bd8dc4a3db39cc8f68db700b601648f7c1751b8947b602d8e7300b2375a739d1ed02f205fc73951ed9cfe05dc74b4dc99b9205d46de51eb839207da8f4c11f0f7d218e19e82cc908f218c3d28233108d3bfe1c08efe9ceb05e40bf8e749e073c0c2398f108f7f0da47f4875a8f471efc3d151e780ba016c1e483590741479602e805b06a20e728f1c05f00ba47862e886128d031a7c39784610876001403242a38d020a8a8efc6650cd209928eec359076d476e19382a2a3b3157c0a551d78072039403b51d59f9611428e9c50f08a1474606580c1032209228e7c6490bb2183a8e6c4db23970fa425c45a58b4a07628e4c0e703de028a8e3c54507ee19aa8e2c1f1029d470e25385b6a38310ac02385f4a37f08cc8dec83b0ce546ee08181d8a373142c31683f7097546de8db91b911e6047c51251b9823604844bc51b79242274408e8b308f471e743d481210f451efe8db87bf023e1f228dbc11d023620128dad10b0f0546ce29d866aa36305a473c91aca35f0e9480151ad8a8616ac21b8580a357100c31485e686d70dac8d4c7570bd10dae384836aa263085c89851a78c4e4696202910aa34712bc27251a18ba217c2889c5f30be2012c889519f8ba60b7c31b519d86ae04bc1bd519b81420c528ccc411084600928cbc3a900ea06ba8cac0450155464e13385e8a3231d7c3ba5111a2221da28c7c28706f946362258612a317107c24d51898b66172a8c3c07505a5461608a8550a307147432e51818cca16028bfc4070bcd45f6203854e9cf316742bd4e2d9cfe39e40ef8e2ca2f7163c8bcc11f22e945de090917586d21c348b9c78d0ce145c63ab8708a2df046c1b4516d8cce0dea8b5c53d0b6145a62e8866a8d2f0e1433886970f19459e4588550a2cb1a542a851639f5219b2731c51f010a398a8b0c045014d457e13082630cd5457633582630775456e07b85348cff0154126867ea2b34364260515781d20c2c0535155843a0ec40e8515381e6085c067515181e60864067514f86560c248a6c25505d9452e01e807698ff18a43128c7e98f3187c311861b18f145262cb897c9f333e6479985ff1f1d3e9e7d3866ea28f110c012513d80b644f285ec53b217945167cf82cca287199430951418cbe44fe3498788a16342c421d513d80be15fa89dc4ed08c241bc21f5139808e052a89bc20701fe06e289ac32f07a544ce82e8086a2630cd40674687821e076216bc0530d0d094612882d6a25f012c012512d81da069403b50318bb619aa21bc507086d056e100903102b544ae10e83b1066a0f4a894c3b11fc5449e1de82d5076944967f4871ca24702840fe51218ec217a288fc13306ed44761438374829f040c0e84149829e00540a4511b8a7a157a88cc0eb0a6910de1f78450885b10b400c8436a22f03ac0535115808a136c889c3e9085d44463868366a21f14f42b0510d87f6134a885c7610bcd442620384d2a20f14f42b25105852a0dea881c0a1220307240fd50ff884a15923acc7410eb143f60b48580a1f714ec2b150f9883e159a87bc075036543d633285f30be2012c1f5842ea1e714ec2b050f186a20de2877c4250be943b60b4839aa1d70b941dd50e98b6616b2873c5d30c69439625785aaa1c705a42cd857aa1c307242d650df8b9e234629c86709197175c01248b18ea21e2c33848a18466173a43bc3fb0bcd214e09f85648fa7175c2ea80248db31b642dc88a08db31b6445047498b0e15442a7811507f607f427382290a26173a36cc8cb0a862344458885300fe01e42d585ad095e21dc28f84d10e921b6486187d2a1bb14f42d550db839243662a185aca1af19c441dd05907b11f4e41d81c90fa543560a0837a86070d0c18150d3824207a2868c2e50c6d433e2e985f2a19b0b941da50cb84aa0bba864c07f00f24312863d0bf0da5431628f84d0a18701ec03c90c18462079a85fc7850ce142f60a08560a177039c06750b9808a029285bc0f5048d42d621e906fa0de019a839c21901ea41ca859c5d90c6942c68378064a15f00e405245b78b6e42b62a185aaa157086c08481d0a15316947d250a78ada16aa852c21b214706340b8403381ae00cc265808aa14307440ea81110b55427e34c8066a0a71784829509d8bc619aa84dc3f307e219aa378c07d06461bc4359800f21331ad421d46f180fa0c8c37850978f2210ba84ac50108a1424e29d855ea1230d441ba508f891601da846c05b0442033a845c18d028942261118170a10f174c2f8507b80b641ea842c0d1004e018a841c147029e04141ba50818b3214ec38a46dd8472022435186dca0ff1e44219506d8ba618ea823d0470471419e1b387050e360f5a832c6bd0d11417e01184308db71c9436d452b8e4a14aa81cc01f053540de095827d00491d2e3a582d6a053096414d50278a1e0f9c228501d8442406e08081708d3b007c0858377053501ae34e806aa03303ac26e80a69fa30f9c219479580c61a6435b87708f271aec0ab479187da0fac33541ff80c640640ff478f81ea14ca3c3d03908791a0602b86808eff)) (q (ReplayFast.packedGroup 6 0x379c1858df70636037c1a44e1783c6385a780c02f1c2f034c044488380be016444192091c2d220e441858b0b0a22ea441c1151106160c879887e9107160c88788830b22225236ec1e30db93a2e33285648487114c06380bb0a6e090a232d2330b41090e23282430ab3017c02c85591d1638322accd3b0ab13a2e70a846b1c3136ee02f805d0c2534ee22f922e8ab334ec27cc4551c25090e2298dbb08e613e42328f010486017c90c805f1d1a16cc0d0805f00b616842ac85809b7b05e4823806281170bfc0454dbb89f2119402f92131b733dec23c8f809b6b017c7c04d3782f23ada27cc46508b6118423380c70176114c91244659e02114c06380bb003a004c69b8465085e157427c846108ce14cc74744f980b2114c00e8013085e157406380bb23fe14cc6de4465848611942298f010aba006c00984590342052c1b9801d086616cc27a85f288cb36e41218d3708a6119423380c70176487a232c059098613e402e804f1b7a36d426b8dbb07ca11946df4db99a6e0164230845f1b7d34de02f8059242634dc74592351b7134de22c8f0108a6482a27ac05f00b64602232c5fd240a13d222cd21300b2119469b84591c0934de232846100b234ca232c05900be380c69b8f6688af115c70184711ebd115e23284571c011a5634a854e9efb08c42e74f01848616cc89e445d80be016470e845c916f22dc7be847b1f0122de23888b69d77116c23384651f0d3ad6137836d22e217b270ec4651bd7119c2308f92909321241a1889088bb118c713805f00b2118c22e8e249aaf01749144d299c32115c70948af80ba016443148aba0820da2439c1c923b911662338f70848734a46ab88bb048611642c18873115e188c33687830e9a37ac230845b1c3a486c2c1859b1155387645d862308a6482c06380bb244937ae6ab824310e622bc45d862308b234a422980c7017601646f58e1c91571554441487388b2090c6ab8d2910e622ec22980c7017601646f588ab1c3b384c22a85371c4937ae45d845300b2482c4558e0a90e7114c02f801d0026118490a92190aba478c2194459a3e6090c6ab88bb00b2220c2c58eb510e6384422c8e2690e7355c45d88830b16016475a824308a6017c00e801307f610bc6f5846310e537ae261805909ae387402e80591bd6389c90e85fd115d3ad66ab88bb1106162c121845b08ce220c439d2210ce5090e6ab88bb1a52017c02c8ebb0486220c2c588731c2e3df445bc4731f1d21ce229805f00b216840d08e0323ee4832121cebb1a52017c8f99223048611e490a92188487488c69491f31d76355c2cd8453018e02ec29b923b116e031c05d84530a6e1ebc061805f00b611b428e8eb510e605e478084e703e6090a91dc05f1f19488e6ab88bb00be01644558e189d77355c69492232476144c45d805f00b2220c2c58ebb1f16385a75dc45300be01649058ebaa447355c45d8d2908a648f4441858b2446482c906522388a6488a91ecd29247715748f952398f1219b291bc7830e0a0da27c5cf8b08ee11e47c74f8b9f1611ec7c6523588f23a32910c7830e9a1552694cd291aae4882919c53b0ac9488602f8e8d117622ae3118629115534a622980c7017634a42309220915722bc8f188aaa4631a5433640078e5e40ec35e903d000e055a917c4591c1d489e33887ba9aaf355c22980c7017614dc913522d8ba217ca915c6650af948a602c82cca44f149402c8d3aa42b485422980c70176482c913845b24494856229847b08e6119c90a5223818e02ec02f922ca42b031c05d805f2455355e6ab92150a4a114c06380bb00be488c914847b08e648ae915922d8a6e3e2a915c0c70176017c90585371ef548a6229922780be3b9c7c652238a4a114c06380bb08b6119c91192258a6e3e12911c46508ce355c90a852508a6031c05d920b0a6e3e4a6abc52508a6031c05d8d572443119c90fc5371d1d48761f284f30bf248142204d5780be355a904c0c30176482290dc45300be16842ae9219a43211cc22d8f6aa4333d7c2338f64a42f116c7b052158a4a114c90684671ee2484e2298ee6a41b017c7b38ee7818e02ec29b452580be016477385251d77380c69bc4791ed5149669b846d08ee3b9c229805f00b614940b9920d24223aec9058eb502f23c02908c0c301760922906c5251a6e11e4773805f00b648340bb8ebca41b3b9c69b847900be3a323d3d1b50ce5149669b8ee70a4a48343d3847908ee017c02d8ebd1f1e3a340d3802901f61e5478547a788da11e423b8ee70a36114c02f87bb0f4e19cc3c187610bce48443d950ff8a7643fa908cf8f1f0210942d0520f895e18d2906cd3708da11e423b8ee7241a1eec33987830e9a045402f85550f5247cc2ae8f8082b70e04192815aa41b017c0d08f8e9a6f017c77380591a6d47ee05084e69dcf148c46e845f08ba19cc3c5875d0f061d3422a846108a601647058e2723f6384c9058dbf241a3b9c02c845f08c211742cd8e26a41b117422a85230a9e2242905c1a10aba1682904c1a70491481e8288672a40b1ab42514dcf87ca128a6d8c6690b01368e3c18da18e0a0d9a694c0591a51367e6d08db31b3e077c6d84da19b42368c0f08dce9b43078c0ee8da0a40709bc2f64ee79dce05d42e45201a3ee380a8ffc05f00b236fc22f8db8a16b003c00190b4a3fb19ec1d051fb80be) (ReplayFast.packedGroup 6 0x14da914c267244f368c33952258e0e0da2911c6250cbd488628591c70981487e090921d846207aa90dc7510aa548460909210a43300941b0876b8a8e19aa231c4630ed548560908a32a427151c0b68580a42308c4906c369224a0f7a904c121148948161ef9059a0b219ba8ffc44b1c3947e62c38554a3b7173c29cc5390ce546fe20d85f4a363012c27351af883a139a8c0c58722ed45c621482970be9454e10980cea28710a4273513f823e0484478513d851617d289dc28b0bed44ce14585f2a16f1e0c33650b5845e2542857c2f5066e19f2434c00b10d1216e005885aa15308c40f250a58466238a12dc25b06660bd2851c2311895411e1a68318a08316142c38b1ca07f1864752503b8b2a46fa81bc28d206d1a76080869c8d0303743404ebb8a8646c270bc0dd2275371e2898dc6811700c40454d3b88ce34ea45bcebb116d31fe30d8c7e865f0cbc8a9412382fe048a3bcc0270ef114960748524805f00bc70b50358c3217a2816c1092149404610c90b68edb03443b64feb86a60ed22d2c21f0b493f9609991ae9fc3087c8544fad8c5e3f927c7c3331f593e2e021829a897b12f425d853d07d215927c4c4310abd3e060e485ae9eff07247bdc5ad0cd20eea7bbc59921253dd67f583689ea3147c2e34f4d84de0c127a1c7850cdd3d060e488ba9e6f01f403c826f1e5b0c14795c6f91e4b3fa41b34f2386b20e62780c5990abd3b9e2ce857e9db7199c3094ed98cc644fc33942a381b60a8a75ec353076d3ae607580a89cd7142c19b86310ca90a8e85a82a29c3b150c2dc85789c3716e486c4df7808e05326f8c34b053537a6312861f17d1344e312861f1a25379e4cd8971080e25fa6e7c6270c4218ac68b4dc788c21afa231cdc708c51dae6e38e250ed6389a6e3ce1d1f1536f666d8407196531e630c86270c4a320263acc7b18f231d236ec0270db9169608885a48543093419282a09b5703948574d2b807604040c58146917714f42d647af843e053a3cdc66b0f221d2e2ee80248e5b161c8b146df84b63f8236ec0d12266018a360c5df095a18d235dc101071a428a129c25305651ad617283108a4b0c2c02280a288bb01ec07f8207204100ce1f184ed00661a9481d843a88b3186c128d1b50cdd00762ff91da8017016c00e800b08a6094423084671dce3b02128c059003a016c695424380b63a7a0adc1ef014900760ad801d08ba090c22985a1022a48ca0adc15b08ba116412182510a4a05dc22980c70176016490485371bb5149600e825102b611742c187af244e0d266da878a84a30944121817508ba160c00e92270f161d7422985a10aae056c02f805b0e5a171a128c24302ea00743d7423b8d2a19c2100c74d0a9d056e005805908c2117c69f40fb80b234ba00ec00b0486116422e8251003a0d2422f805d00b237b4005824308b21174128801d0692117c27681a702e6160c07d804f23f20804070852502ae1e6c45d86bb02b60b5c36f831b0476156634886728693484c0d3817301f6017402c8e1b1bd2376c27983e50402055c36086b5088217f4712401d8ab21174229801d00260d242cd842e8693114c22e85590692094422c81a702e6090c07d80590986136c6d586dd1bb608043a546dd848600bc128845d08b2069c0b980d723f2080429286dc9b57094400580591b56117c6d7434989ae0d223a5c1e30e963c022acc251242615626dcc0c501760d3a128d2130016090c22e8459034e05cc128846108ce3c42128c0fb04a136d63ae85ce9b53450c2be445d8016484c22e488387be173c3ae87208f2b05cc90847938eae48e23a5c7930d490d2606380bb0a6508e62798dce801708e402f800b08a6031c05d8f6b08f214dc7b3400b80160d2411c4731a21e10ba377c34307bd1afe6dc846d08e63e32275c2c10be50d2602f845324123b9c7c5400b80160c8602f8d7080170c84292823908f2002c12180d900520d2402f805b1d7908de10082368643484c11c824300b6017c75c80fb02fe094606c80290f29002e9098239048605fc06c80bb00be017402d801303b6078c0ee84eb1e563ae47348ed90402028c17b800b205a0c2c7918f41206a0934190874a8017006c02d805f1d7201747958f511b5240fc00586991eee1bbc8aa82511e8113ae11c805f00b611e475e823908f2017c02e8f2d0486076c11c84790e62078c02f8e6b0186006c0e98239048602ec00980a50146220c816830b08f211b402f84eb1b6a136c6de8f251e8601fc35f4db588f211b46da44eb80be13bc2758dbd09b6169c7bf4dbd80be3e22441c2010036030c0e8847902fe036402f8da91b8e36f444184eb1f11371e6d480bb00260294061801b03a611b402f84db0b4e3dfc2e284ef0f36220a6dec07d00fe3cfc1d8800b1ee936a602f801b06360c941908f4d22aa3cda441c20102fe0364014804f20211cc60ee805f1db51afe190877e869308046de423980b2017c02d8dc70486380c4418dd9040203ec0ba81570d761b7c2298ee71c2a0384292823903b6078c1a48da88a4b1714292434981c2016402f805b1b8e080407d817502ae1afc38186bd00ba379c05d804f0026028c17b87311be20d2418585230a2e37dc3cd831b01711cc602c805f00b6371c10080fb02ea055c35c873100ba379c7afc32104a10d2605d801301460bdc02e805f00b2))) (q (q (ReplayFast.packedGroup 6 0xf24791532d839233ea451c72d02820dec7ed81c9265a228c9d753b18b3243ca9d7c28d04fa4eb47d187910ac94eb613e828d00494eae15785db088a184a9d4c54520611cb67d8872d27154e9e84d85808e5b436c3968ce4a74b18949ab472da1b61cb455d539da1b62d02396d39d273e161c39690db27474ae45a053a180ea126a396d39f21b633e4312872d04ce161c1a9837b022a45968b28672a73f436c67d539da1b632fa9cdc5b30c7e19f29ccc0e30cb60c7c38052df88061162628c407080a3142791c35925be3c8a996c01f26594e5e04e81fc8ebf09bc81f475b8ebe1d6a9cac34326c14e4e38d86eea0cf0d0c833515da2ba3f6237fc6ff0ed14e46098809d03f54e3e8908772a02b40543315125a322198a7fdcffb224a0da29c6c419262d14be2e084470afd14b6296852ea717436c6765389a5562aea9c3d0db185545ae0e4916a8eb31d642665385846624229bac1c926714d4e0fb81f90082052a7d8d0db1f6142fe28f88a09f6342fc9a988a31f61317e2c98c5ea17f4dd485f8b40a653456c07b80cd069d42fe6728cfb265233e465f8587193230ac28f90bf0eb60a3c2e78fcd04660ea44c3532f8a8a110c1fc511f8752447a820c5450cd53ec61a99041038a4e0499785f10be610547d85383846617229c0c13d05320dea9bac36526e91dee3ae877aa6ff4d7c9bec04503f54dee1a1865ea6f3150c33553778a1212ea9bad0db26a54dce3158fa0a6a74d4c5a053718a2616cc2e35353a6a633ea9b7c44b09394db61548612a6d70e9c805535399ca4d4c2c391730ce21c343c183670e9a4da613393678a9e0fec2fb53658ba217d29b1c44b0c1d4d8611983dea6bf07dc0fd80e7014d4d7600b8023085d4d6e01f82cca08341047ed85f2a6b30a442fb532f8bae175499750db8b72436a9abc34325914d5620a85f4a6a74ca465f534ba6964d229a8c5870b16163c4ae534f883617c28a1c09d22854d3600c809d085249e29a5c5890b1a31ca34ac6950ce5410633385d71fb12c768208b1d169e161459c5041a69641042c88b0ea6972c4c2c58b2ea69326544b2858513014d1e25384de8f4b002c3d25345a6560ed29a1c0f520114d060e28fdaa67f164448b4b0d8a3e148c586533d91a2171a99dc59716254ca6994835302820a3c1bd5329a6424ca45a05339a64a0edc99bc21703ed4cd65af862b16314cce589862b16994cc699583b6a6534ca42158417084a3fdc29d92fd265e02ec06191f322c209242ae81fca65f4cac012932d838a3f62995c35f06c20092994d3210a76159408a855f0b0645d467d53278a463e82992c1f703f6039c1245279a4f21392991c34307ad4c862dc8f40a63f0ed47d6866aa63b0fa425d531b8a3e146c63453198b2a16447fb8960a62f04d42cf8566a62b04548ba5313877a1c1e3838366a6230d641e483b6a61f0d641e483b4a61b04841b4530b8686148c3158ed8a6133dd40f553078ce21e0c382836704ce17da982c61f1155134628f808509a148361a1920ca60709146a85301a40646447d04d45810a351297fc02506be1e6a97ec35f0bae19aa97dc59f13494be60428d4aa5ef14f497952f5a5ea18943158c76a5eb34643148c82a5e715942af81150b0645d2803d00706d94bc637b8782a5df05c42c052ed84621722975c11521e54ba68b7890ca5cf08bc0f252e58bae17c2971c5dd0cd54b8602080e901454b7e36f83b4a5bb109c2734fd987763f641db52058462481296dc667076941468288670a5b30d648d952d7809210c296ac11506d14b4e04290c0a5a3175c13f85f2a59f167c2b052cd8a7a4b2e02580470ac94b26348866ea5630cf495852c78b0a10142a752c5880e442a961c2af1e454a7e94f8766a5831d543c052bf84de413295ec5871691232e2fb85f30852232a802c3bd20094a862e892a08b5316a433552bb8192090295cc26f1b47368c33852b78a864ad60b4857aa56702040f547538ea61b140c352b184520f7a957c44b0af14ab6118822d123d4aae13791110bd54aa602180aaa43709bc1b346e5a4360db213ac6e504e94a9e08a9166a54b010c05252a38b0e459a950c2af0c254a7e3a88554a53b0fdc2f1529b84ce0d9a94cc2d31b560c6294bc54b039e16b2949c40725254a5630d866ea5270484948c3692437486c385528f86b240c2946c3ef0a0e12ea24ac495007e1272945c3e9227908861108580a5130eec943c3b5043a074a942d0c10da21c6a939c0bd24e54a0e27f8536a50308c4116898ca4ff04b4012527d838a07ea803d0070ce549ee3128629163549e626084ff09cd42d685a8a02a4ef257c63685971319257e2c8859512bd49d611888f4a0fb157c2b083e920f949ce0e980c100421302938c6250c4e3212937c42710a549b60818144a4d708c4934c5230b9d499e005886ca4cb04548545263803e008417a80cd09814986050925ca4bf161c339525d8e9219ba297c52f019d496e2a28024a4b34184338525787f6144c8fd52558c4a19ba11ec23d019d494e1578614a4a30f2433e47498f061e2c3a6875d0e91154e2a9924f8ea21d9a926c3f707d217c2925c547004949262c3858b18dd491e30f866c98e3161c2c58c70a48b19942bc52438c5619b2920c41b234148fe2e8860ea47b0e6c91dc21b0212074a91cc267246b0fec2fa522f81ea) (ReplayFast.packedGroup 6 0x10c2a57c02300420d8c3c854ad83be00c404454aba64a08540fb4fd780763f5aa54c0ed0491529e67f8ccf0b0e345aa52c3f70b6216b42fa83e926ed528e27e84f10b8d528630f8604870f014c02a8386a0cb186c30242c9a3ae0b220abc38702ae014c832549f895e16c2a4ec1690361526e09d837ca933160c6d1549780960a6aa4ac6670be5522e1d4948aa9274fb4012812706ed1c6603a8718a9230a3c916548f8bb61134309548d8c4a458aa45c28f25a23eec2f9837907da01240938024a91305048015487a81616021fbc6650b5a16c41fb937682af0e0c1c3820d02ad1d4e3a98554a90b19a42bd54838282443aa40d481120e161c481458995662b242c48910a90316542c78aa8a8ff1474201865d232346442f3547d9f46157aa3dc4b70b5551e62a3857ca8ef3e7c165511980963e52856c4d922310c6e2dc90ac85470c6c151547585d20b743965033842603d4819547383e2074a834c05120d10cce19980cea8e313cc1f2843aa8df0bc417682630c6951b62e98636a8d704548f554698bb24342a33c0e307bd007627d824d0039519631884baa59f04d496754638b2a5152a30c59f221d517e1fd8513092d517622d8f84a0a3161c82848999132516e02f805b2343150c8d051e58b3247ca8d0c5b90b0142c61d191e4a13f05dc0ba8dde8cff00ac33f909ea05f3a2c2fa4787a1a20b9496d46f187f6144c24c46ed883e4682150c24d0dda0a8206ac0a109c9022e06a808a84130824378477180a640ba003c053000d00762ff878700391a06236802d00c900060bc868108c21af43b8800d000242c238cc44b0b3a1272359c03b00ed191635987190c8951662f892d123313d0e7a18774885f0124217545781ea412a41dc83b0cdd515608d9174894f129c2d5545380ea05a4a28c59d035d49269248c5d0b223322a27c6371f1e185aa26c437212a137aa25c16d245551260b6857d280615eaa23c16d073951161cd82b70741510e0b0839ca88319a41cd543f98b61daaa1ec4250be150ee2149358a873039405354378baa105c2f854358bee17cc2ea842ea86710ac9ac54318bae09fc153835b04c950be15d83a0a85b199c1cd542b8d921a6aa14c5ab0b6216dc10f80cea7f34cac9fc53e588564f929fccfa327f20092a13c5d7050617caa12c10703f5508e10981d8a84307f40fc81032271507e024814aa83b4ff4012541b804a071499851ef8a8a0fe2739cf1f1cca0bf479e4db79ce6375c8f78db6a83314ec3cd5417882e14fc2b254159f1e1842a09c1c5025607ea945c1c725154f5e9eb8578a8230cac1988636a81f012c2f8540d86a60ddaa05c21b021205c2a04c21d03b13e561f480249d3b3a745d6858b178d3a762c38f949bbb161c49c4dcb9bba372c0bf8e9c9bbb05d40bb8ddc866b0cd417a540787ea12e2a02c43726ee15e2a01c50d08a106fe0df81f7042a044aa00c4ab09bd4ff62a581c727fa4ffe9bb85b0a7fb16ac2d684bb038e3f2a9fdc1c30b594fe69ef812d038a044c0fb819126714fde28d84d4a7eb316c33553f387ce4fb27cac59117513e46086866a9e133e447848f949c07117c23c8e02a7e317cc33385d50bae0dec9f7c12b00492a4654a858715214fb61aa835700494f9620b93e498b70d6c62d5019808a40629f5c38d0cd54fa654c8ac90b0a2aca9f3c0cb08a1316e1ae802492b74f9c4ad859518b54f9e2c7858712b94f960a093e2a79f08cc9a4534ba79e4c929a4c51b0b9d317e9a5934918be33329f1d19d06f60d5401253e18a8e0d7433553df9f4600940968560a7bb028427153db82d20e7a9ecc13306f94f5e87e85a09e973d2c1ea8efaa7ab0124217814b06a21e429e9c16f0b014f4608281070cd508fe06080cb049108f611f823ca79f08640fb47799c4e1de473853cd8ba644ca9e4c10b0af94f1e28d93c8a517152c2d64f7b8ba60b9431b8f7b278e4a2a9e5cb290a362c6a627c5232636313a9e4c4010b0a3e0a9e3c2e501420a2c18b53c5812a0c527bdc1c91ef619ec1dc528b85ca174c31d86370a164a2c25c436b84de0daa587c91b0b2e2c3a8a4d1490b16163c4b05149a2923172180cf250df20c029e1c57d211215e23c9c79323554f0630d862516b51f9e00587e6a77f07242d853bd95aa09bc5ae53bb854e0e729dcc2d122960b2a9dbc61d1a454ece9d68374a73b0fec22c46918d2219c2990c6270cc53c8656c826f16c5399e7338f20a30b1bdc1824fb18e9a4612451c3cd03820eda396cfb111461cb49908ceca633160422585a091674c7c33e48a3914619a41af836106a64c645a58d0f158a09bc1b3870d0f1a1cb44598da30cde160c31485610abe4edc637531991460d841af86690e5a4e742c185610abe04d409f93b32632165420787b726554ece46c89a7004a164c2078c84a73b228c396939d27724ecc8b9870d06ce09bc55d53b38cd2072487085b10a124c549d953b9a73a33ec56b826f0e5a228c1ac835306be19a47d881c921c216c42de93b3026a04fc1d5829b1af14e76451835327394ede09f840f00494ed62c18670a76715940fd84db0979228e39688a3264233929d1c66b0e97176c3a5536d8bba4db29c4c1c9076d4cb6209856491474cb439688a321b614ec97983fb2711228e396932d11463fdc86d8a5d123a16549d1532d8e5a14ec996915ca75f)) (q (ReplayFast.packedGroup 6 0x92ac4c7d3052a17d2ac3c29527c5561608181d28993390c2648f04ab07040c10981d2a76f039c98dc041014947362ce9076989f313c98d8c9a9b9f18ec18b850b239931d663a8dcf276e18a43118d14a76f373c9db8d1cab03147476c47598a361d649a453b78bca373c9db42f380460bb417983370d8155fe0cf86b2aafb0ea49ec557b85ca0c5aabcc51f0cb94e862ce93a09d5f04f47575459827a55629acd45925a21f4c8cc9358aaef4fb41bd5575884e15921d2c351074a04dc1bc55738a7643cca1c855f027204a42268c5b0f3555c61a682ccaadf112c929556d88964782ab5c287297d3abe14995589cbf170c9e94e4d804200640a24a21931e288408d8b2c931f047408f89cc92f7263c4bd42fb85f6397c72682f91cb93a267578e8902ee3812ab4d4410b01559e10f81d8aa7f2d6430f8b5e9f8703dc7e14dfb9bf654faab2c53b2991558e2cd90f2aac310642b354a58c7e51b2a39d0cf2949423e1759199210d3ce6172863a9e33468c2098f17804a17841758c7898ff050c966955898f312bc31d473f8526050c1bd4725804a3e8c99646cf89be1394353c0eb0145131e145922c894713bc108872485fb040ca3941b98076423a044c4ef01ae131c0dc86cf0d9a1cfc35384a3000a022217dc2fb1e720bf478c42fb85fe0bec78b433186620d3a63acc7518fe31e4643555f808a3e52aaec09d2835556e25490b2a2c3136c8b0555986a60deaaabc0510d511b9e23095468d430934015954704ee1b9c35053eb8ba617d22b6c19702e215b49f5504b81ee412a763c6311d8d555608781112aa102e605c86e30b69554e1db82f4aaa3182c335554f89e20ca481e4f9186ba3e42825c33120955536003843aaa97457c17a46118bb218c4308507b81e641ea19dc33b0a1e1952897c791225d5526015954781ba019a0b2c16507354c7626b931c98bf02540fe495b98be256c9a885970b2225da478c8ed11e2161c47c554586ea400c0238146a99714eca6555438b1e165466255419862161c60d506599ca161c65f4e2da52a4b0483241dd83ba38b22b5c56b0cd5094e12982d2aa7f3bec6eb817d1d2d54f66118a0902422c2a2c4d4810b1154ee62d839aaa7354e4a9d89b1023e26aaa9dc11b023a296aa9cc90311c2048447d432380fa0c8aa9bc04b08690b5e024814c82bf057c089400d85ae001c006843aaa6b0eec10e83b4aa6703c41664eff9d3e3bfc7795531821e0742359c0f10d6554be01581fe89f3118427c552d84fe433aa95c2b3059954a615782d0aa4f099c6d155258a3e173aa91c26724594a8622592a0aa430fec7bb4771883e3dda191c3230ee1135604284d48d7f119c35f551f858a17caa8ec55d0865534e2ec94d2aa37008c0108362aa330a1c9ec55178252058c2cd81ae9d17109474590eeaa2b00842a494b58b6252d42d552dd81320c5c18c82e101ee4b740125513aa260b849a25513804a073c99855118ba60084172836121a241b41dd850b039e12e2a87c2e50d6a543618b80e90149542e2eb828321dd54261438310a8ff189ca3f5507822e0da2a82c59d21ed1bfe18386ff0bd5417682e876caa0712a431a55018c362682a7fd3c116a2187c5aa54fd888e15f22f6d1110bd953ee1378ea4a9bb126c24e94dd29f3137485c54f781e60c62a7aca4102423332a79c61f133525ee663859512f553c6494826f1339263e2c3858f131d53be516811f13b153b62c3858f132553ae66a8ce10c32336aa29c3a728a553a630f8625294d539e30f8625199d5396669861b19b1538e2c38a2aa9bb03ac072849ca99716042bd859923a524b62ec86368f63176432386368f5b264432385f9299626344c994dd132a1eb4483946912791eb631287ad0f62536448f83a3125a253c1a1866f0f121e3434987230dde3e8432f83d70406038427883bf0c89538618890051fd55376a6e8994a9bf4f4401254dda9ba247c4c886470bb218dca65898d132618944a782d50cde1e0c37b893d05ca3f3448382671f3953764c886470bb218dca65898d13261894a6c890705ca24f2a6dc5b10f5e16aaa6cc26f1f55535e2ec94d58896534e323860ea0bf005c82f54cd84ce3eaaa65d4cb0ba217c4214841511324b4490c893ca9971744a6589910c8e183c85994cd1f795346157918ca997264c4ae94cb0c562652a65c995299625ac4c9895d0a3a3ab2a67c58323fd532e2e889932996253aa66c5d1113217c4a2c84230822152c335932b1279532e1a19133120d5326212855ea87f50fc0125125a24a17b27c0c4af1f01531e16582cd00ea0eaaa62c6470c21037e06d80df01c6376aa61c625148550e629d91f182d215f201cc039287110f629d90f30abe012421e50e38a76438a2d4c0490abd07862d483ba83bb47c40f081dca983040c08385aca97f0e8c84851f183c60772768c07d00f63b427a1c0d100cd3b1e19b82f49d630b540da83b917a138de20185e683bb38f40ee8e3683c307847634ead9e86198a032c02b00c937ee8f8818102f23ac26e1cdc3030205e47564dc39b8605ec6fd54bd803e0512a5dd3d1028952e68af82eca11708741d890a09d1b3a3c2308e8c89e7457c7f1443d8202422a1f2c3e509e610f298ec4ff263952de0428910a9630054a5854b5843e0742a59c04b004a105ca4b4e3580fa01ec71a54b18042) (q (ReplayFast.packedGroup 6 0x587e2a58112ac3b08741d79530ac3702f40658536ac33177c2f093fca6e33f7c9b890e4abbb57747e356178b16161c54a4ea7840a083c74f405380a6015475354df80b200eca6f5615824a07d2b09c5430af53dce63a8f72ac2317642b553d5aa6250a406193d527d950062069400ac1f00a406c817f00c5583607b8536ac1701f403c8e56abb7576ca139198ac130b94a3656078746400a94fc6690a7e15049d690d48f5f101c94f917e8b4b16943d78560a63b4c7486e859f0976393425e56058a16472a71bc61d1c6d580e1718264ac03167cab041d78bc20992088c1d703aa48ec0888021019611442c055ff843e0752afec1152ac557c629d859b0abe43e4af890e2abf7162c33955f98a3e198aafbc0750b3a5272afac169074e0e6aaf9c41b210d57c61f39402abdf14ecab1859b21f24ff41f3855eabdb0f8c37355eb8b3a06aaaf4cb3b0b0e2cb2af3cc5b004a17848d952318c5248c496355e58b0643cc4ad51db8c56476aaddcaeb28a656eaaf1c41b27d5578628584b8abb7576c2f855df82da044aaeed4032455576e3e982970bed409662d9024abab09ec1448024a04b4094a9d4a21944225d4090891cab6704847ba95b2a9df5754a77811d02362ce2aeac98111f2048449455d182261d2a5e5cbcf0c3e2f2aae7ce85213e3a7aae6cb4713a208c458155c9846608b44f855bbab7627b408f88e4ab77048408d8938ab6f56c45e75583ab061a02ad8c9f702422bdaac1c9f502422f32855c5430b7242aaabfcbc9261a27caaa4d4b10ac954fe118883aaa330d2c1a680cea14727546198a3d045a2642508c99312aa08c447b49fb9a22428c52a48e991d227ec1198a10a1574364855857aaa2b53148d654f9948e2d5466991771a3953162b890ab21b143a60da90e8a95b19a4aa55439989e361aa14c10f03ad4ff60948139004913e622f84f8a7ab12aca8a40d381a652b29dbc21904912d4e00f8b52a73311e4aa453358b3e572293ac0f72b610cee306833a8373067c0dc433181ee0cc2900c3a92a313f5e0c58fd6a3571764a624f43804e3d0a87cc59b287142b627f90ac8667017419950138b3243e27ffc1f3276d124e249957e83db07b4ac14e3580f238d210dc21b20253f2607594f896c33d3c9ea403388aa00ca104c05704112d7e2a1942896b313c49cc445d80a611725a9c01527f91a7600a869c87e30d6c971425387ce0fc42b2415b84a60b42073c0e702b52d2e0238ffe966b05140a4804922352c9e02283e909b610c258cc5a71f912c1e9008f6694cb04fc096874a93ab275411782331409275693a8952924b101c2c387a6903304ecab148178b2a14e48064339802e0a3403794bf06720b32340c1a316bd128e3b091aa892f167c87c41a394ca2d845a58b53166a161c5a08af522ca19b408a87830f161d343ae854f07f64cd42e795250a26148c59395cf1632275408e8925034616746ba41a3960e2d2c5328b6116a62cd42c3866d2a7e2d648b28af50f161d745a08115266a549459387830e9a153c1fd85cf0a26573c4ea811d124a148c58c85290b92205c40c859d03450f6e1a086430cbd068e28983fb0cda1e3439187890eca068c24b8d3d08721a04a5086010d320c9c32d84a307b554fe5b08a6516962d4c59a858722ca2bd4336878b0eba2d0408a93352a4a2c9c3c1874d0a9e0fec2e785132b9e275408e89250bf257446bb953f1a7a068e0d18d88aa7f069c0d28d32a66b2c1c5a58229046247ac4ea4a6596c22d2c5a98b350b0e2c1cadb95bb14ca2c9c1a1851f15ea1cb44ea88838462220a5a9cb612b9a54fc99a86250dda2d4aae6d5d5124a166cae68b412bb316e470e95d7a51a4372ae6c53b16c22d2c840855f16321644ae655d596c22d2c58382330b2a19cc3c5875d2a4a2c9c84092691631574e19e85130cc549fe21294370be219942eb856524de49faaddd5bb2a7d57462368b1900c22d6428983fb08961262ae7d1fb0e5957361fd842516a618a43d355bb96be1894add9334ab9714f496755c9827210842b155c785620992ae2c40f0abd48f69888359079248f28a0d1410cdd570e2e890eeab6f2d7ca9f86252b6d570620d913aab7f112c29d8578ab7b04748b2427584ea1a92addd24116a54c7688d931d21b956e610e81d4ab6f131c5a9524fa49e179aadac3391f3e0ed2ad9c12103c956c62828536a14316fc2d7821d0cf918f62d785ab21421994928867d225618f2ad7d429096a033c9fdc5bb27f556b632390b2ab5707249af55a982160d8aa8ec0492a39569e0798248ab4b15f408093c28d770bac132433986720aca111c53b21e6157c024843107da0f9c2bc857d04461aec8d955058266541295bc5b9256d3aee2dc8ebaa31318fc32d9188ab4716e4ad0c54321c946268c4867c830b09bc890405180a601440c24dad82f205ec6d6400189da000211bc179046d567e72685e31fce005c0a2559d8a7a12bca6d8564ab37106c2fb51478af615e40b69146a7e7017c9f95599802e007c0a352bb817e4aeaacbc01f00464d744658432ab2b04f4095874aab270dcc89c559181ce02a283fc04520fd47d65d68233172941be22d906e8dcf1b9c27691f4ab1f07e402081f6a8e3011c02181faa0df41bca38558d842e091c05f83d2a4b70a9c8054107820e496a944c2e52a223dec944558ba01e) (ReplayFast.packedGroup 6 0x36ec2ec88d889eb031402e805f029a002c426861323c6173443287b30b3213d43cf88868b9b160c378805d00be185431f884d029a184c2e687b90b3213d4448879f913216cc11990508b9b189433987830f121d8434985cc8de30534005886b1b76189427a86730b661e2c44c88472001173602f80590c4a179c378865c849708cc2e640c580be017402d8da90189031e14790ce818b0314469805900be002c433849d0936233c0a687b5109a031c06180bb1132092429a82330b2a106c789888d117d03163cf824b029a21343dd88c90f4a03143d4c23311311e9602c805f0e6a002c436849d0a26126c1fd85f9029a01743d282cd050e0eac8f388428f4b0cf446e888d2322198a062c059018a02ec02e87a5069e0b323d2c8c90ff6016402f800b10da126c1fd884d04ce17ac3b487230dde23723cfc0c70176017c02c880524ce092e0a6873500161ea4404861f0cde1e34391879f0f4a219412582c105161f9c426805b00b20d0c6e186ee8f3f21343d488090c3e19bc3c486930f061d3406380bb00be016424d849d0a263e843cf87b70fba106429a47dd80be016424d83fb1022221a3dbc7a91012213430f866f0f121a4c02c805f093a144c7d0879f00be016424d841f109a187c33787890d2612742898fa1018a02ec02e87b7069e1fac166858f04ce0a3c6d187dc8f6f017c02d91e48f3f05343d9879f279a1eda408c58f029a030c05d805b00b222641248dcb23f1202600580c70176017c02c886b118a201624d849d083614d23d4c7a9273a002c435805f00b2126a3d4d2950f061d8402e8059206a099c43192950f121a4c30d814d24463ec431f87a51f32163c8f9885a8497433c434414d8016217c0a682671dce1cd41d4824b0f52221c44a88051122189482147a980be01642cf849b083202ec063945a84971cd41d482670496017c02c88108497017c02e8891112a2014821861f23c2222a0a6cee70e6a017402d80590036004c3d4824b10120ea4166833d1b7244ec20f87c9112a053482d88b09023167c8c5480984961ea4773884d101222443e48887112a189443f882e90131cd41d4805b00b2167c0d581151092202440e88c906d21c243ab85e7114e0fec88d48098cde1e0c3b0870506d220442f383fb22362022424c11500be017402c82cd093a0cf42898849118a237430d88cf24e22352424c05f00ba21241b487090d26198431f8615111a232430f88be911b189430c88d290932074312881084971ea4125482f912a2134337878d105e1c8c1ef833d10921ad444647a9a45622bc77380c70176017c02c8d570f5251442cf938d28b714d424e5451900a2244a28866f0c4a187c44384c711155146426805b00b21e0c3c687050e460da41ef8115045257aa6abcdb91aad212642487eaa4573b9c44a95cb114d47b605083189dcf52e42ce8ee69f63187c02f805908b2517c7564ee780be016c77385b300b6016444c858720a219c411487831f6206aa8f2d22b226522c6426925910ff08c444c47a987521cd23cac587116247e239ac79523ca1cd443f87a88e6b514444c91e526fa030c05d805f00b601642ce8ee723da1cd42d98229048e0454099880506d21c2c3ae849d0a26172aa28d37d018602ec02d80590b3e1cd40d88135048d47b602d80590b3a06c28f2c79526fa016c02c91e5022a51443d5d45b0f554796a5c92a3113121fe8f2937c8f2b52843ca945b10fd1e56a5c879523da045402d805928ba37eaa5cd45b114d52860b980c3017609249be805b00b216646fd545d8b06459a9bec00b10bf516c42f52f58c4a45027ccc05f00ba3e62960c41f210d49c602f805d0c2f17643238616a3ab483c33290e4909b516c4264f8d8c32179a70cc2eb0775371e024937c8eab0b9439cd0eb0772199c33b90d08e6f19ac1d994b889f313e4712945d1f191cd602c805b035d183631a863b066e52e227ccdc709f2386223fc47f174e147c5d9447f8a36148c5e0447da7a2156c5a542bd86ba57d2158c25b0621097e5fd86271769097697a8d1b24e23492030c485007e0f9c15c805900c20ac422880cd0566097412f91b32b2d0ac61588485007e0ae402c83e708fa14ec2cd847f0252562a158c485057a00fc1f382b900b23edc03b91d70182114430582a929be11fc2b782b088ff43cc23e42b187ce114401285470c16183423f82b10c6e486418c8f8e88ff55542d6447da45a10ca158c3e708a20ac49168430856313042714061890a00fc1588077007e121415383e7055e47541ae854708a2500c1fd8439053a018495a90e30b06425c8e192c10e6a33d423e87370e721d343c4854f2486336a23ec47f08fa18ac2918d0a8e6b1d5467e86230e691d56310873588fe1cd43aa8604a58331946348c6b248e4b04a5042b187ce121401f80590182316c22882b10c1650fa006c00d0012553271cc07900fe38e22d1c5a30a12501ab14c3b503b1583e2be922b0cd250fa264c4c91e1957467d18564a87f4104a1f542ba7fa158a925c66b1bfb152c6fe51cda39a15149254dfd8a9200926fcc6652ba10c8e10683229bef37dc16b85f48cb73ce428590d08cb3174c89e41b7836e50acb0746578cae37f432d8e248caf195c32c8df8ac4f120c21b56258bc20b8c31b4f1582fa3c52778c17d1de1588e1728314a8cb142ca325621839e))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc1af92e284f34bfc21b42418b36443a0a5c2410296301a0a8c12701f5052e1de80bb079209045b38c050296300430f866f0f021c3c1c28151003a090e2dc91ac8297052c05d8353003a17649bc42418482052c05d82431f9a0ea405d835306f6052c00e93790bbe174c2f085d900b631d41228d7711d208c4116895c8487000c05d8353003a099c147827d051a01ac9258dfd0042073c2ec949f077631d421886330a62366c7d58d911b2e13146294241829602ec6438241067a0d0c54c82e52a11090605d814b06a60ef41eb871b0e3e1d843498c87003a31cc9bc85d30bb231ec63a85e70cc60fec289851f1fbe315a106c64728d1052e6418c85077a300c05d83c916e2007410689610b72052a106cc6f01760d4c88f83a9142a3fbc118924921ad052e05d814b07ae0f641a1822d152e2854757806682971c74391871322e60e142c181512c2503ee00193b280d7000c13e93ad0bbe492a00ecc6918d609046c5824318ca03ec1068c6117fe319c430885d017601ac54982e521a25894b048639261e199c63184372b6a116400e8faa80d7362c337878d0e461e2434983431f421bbc0a58d850a52080c11982c72a9e01ac69f4243848208345ff8c67017646aca348a9306860aec6c242418006319c05d8c6b0c3e18946328c6329a61764867908725a20f9c0259218841b31ac6338c690c8e319431f861f01f50536137938e803b365400e8d7c8297187c9ab40fb8cde1e243498bff18ce02ec8a0937b067a2a4c17286b52a12099c8218b1081bf0b54a5240bb972a037c05d8ae7029a2ed45d58bad0296160c07d948312b5037e0a68bb501762b9c5d591f5176624d4abe80fb01bd05365d689e9176a02ec5738bab0462052c2ca80fb1269052e0018bb3176a02ec5738bb1175619c492c878b067a0d0c3ae8a710b92173c14395090b66144c23f831905c643947ef80451bf903ee2c18e9d0276443a06fc267051e52345d740c58b9e1dec7d040c38b7215ea05dcbb5175603145d480c30a7a24d45d6859522ea19c408a87830aca1d041fd85b9017503165d88bab0a9a2eb474e91811b4619c44f482670f061d342a783fb27d62ebc20392b9174e29c405091a281872eac5d4853d018645d42c18ff52155030eafe8ba881772eac29e8bb121ba43942508ba708fe133205bcffd0b9d02be17080a1015e0fac1fa84e4815f000ca0d802507625092033c0031efe43841708dfc80bf508c0fe405d8826157a02dc003027a4fba02cc62529b100761f1801c809f16cc99e402984ce368200dc1410de24352009cdd71c121714702400f810a0c1a005c1410ac9001613390ce8007000c0a687aa80072134a5c80c50b062264119805b00ce213444c82330186053405d824900ba00a4a5c937d09ea03142c1800b00be01642cc80031bb637642768ddf0bfa222c21f872f0ea61b8c08f88152162207c0a985b520a1000e42688990466030c0a680bb049200a407d81db001605dc00780030dc21a3c39486c70d363d0c0028e831c7e07c489b8ec8800b03149be8599029a1cd4005805f0036551c002802b00263a04ac98ee2802713b421d400f805205dc062937d0b32213444c82330186053405d824900ba52e42c1800b00be0164027801b00260d940a5922524b24a8c7408e83041a0c9406f879909da1aa2001c02902ee03149be8599109a226411980c3029a02ec124805d0e6a002c00d8321015e003c001824d0dce3a0cac98ee4815f017444c80c3029a02ec124884d0466019c062937d0b3200a40bb83210e6a006c05782412b261e5c05b4241816e17f477440b7818a4df42cc94b909ea1e5444540af9132030c0a680bb049221341198067064252e4015827908b2385c6b94067a6fa017c02c83fb09310176014814d0016213406180bb00be017402c8899049208cc7768dd502ee39f40338eef015e3bac01695ec815f030c0a680bb0492017402c8dd500be3bb4a5c80c50e6a002c00d855d283e3bccac983651dbe00ac9cc8e170dce1a6c30d800f0d1e09e2033c899297203142c1805b8a26437a014c05d00b600a40a680c301760a7c1248e94805321343d482a3015e02dc12184f5048252e407d80c50b06053439a800b0f3a1e2c36181830052019c34c9023054a0dfc1d588390d2e0d4c1de9389113d1e76a5c93b501890a8e12182412972053400580c30176017c02d829f1132092474c82a31f5e4184426429f8f522132121c84d0f52053406180bb00b601641248dc0848321343d4814d018602ec02f805b0482092474c4241829a030c05d85fd0492090a07dd37d09ea03140a6884d018602ec02f805d0036004c1208599028e226407d8231053e234c3dd8895023a39f474087978bfa3a1214fc0c5113203ec4268231018602ec0a682410b06002c92c86710f061e2c3c686d10eba1c8c86192ed0b9e0f6427780e3063a08443cf40fba6fa03142cc8583029a1f243ec80fb0f46459a07dd37d018a1f642cc87c90e6a226427a87d1109a05343ce823320a2160c338878b0eba173c27787970036004c0a380c301760904005805f00ba013c1d187c10f4a054c07d817701ba39f4740829f0d5103ee06180bb029a090407d47a5818602ec0a6824100be017402d8e951d3217f474f479f80be01646b895571a5d1bc633485648b9b0a1c86a44f589ea) (ReplayFast.packedGroup 6 0x8c41a18d6b1b023ec66e18fbe9f4f3d0c30f8fa716a23f041d38fb09f831eac7d8d463132d3e9e7d383a70e5e1a04a3189989f4f3d0c34ec3c92585184e7e6828d2ad60d64157839d0d3a03ec3a5909b0c253e8e0b688149e873d0c5f54f9988924eac157806f00e620741cc839d079e4232224c4490ca2494a7cac075074a3e040b080249f030a9c13e82ce874b0a341d24f19903a2ec2636cc6d0c56340a667cf19199d3dfe15785d923193d0e5f6872f1bd13c8e5238cd323022d5278ccb512302290a78bc1070cd53bde08181468d9f12b43674ef3845e5492777c3fb1ddb04542b24eeb8b1e56f2774c3690d013b9e2ec91b29dcb43642a18ede9dc712dc31a4edf8b42502c2bd4db9814207e2642cc85014236e2764c1211155192e324864b019d141e32491cf0a0e42ca74cc359043e0eda740d23b074139ae0428d429c2f0cf435a4c7b8a7623124afcc7b12be31b2704d4c1166937f60358f229bf308b43774dcb822655d4012479d8b721e726e1c0bf1f813706323867c80673dac7328f7100663d926ddc5c1019d36e688785610a82017e02f81fa990b443c2b085670a8214fc2188c85008a017a6d4c29f102219aa6cbc26722c53656ae991fa9b0b0d9c1b482671afb045463e4d7186a617326abd4af086134be6e18ef6990b371c2184c83895e56b263ed123256247b263bd1b90cf931a615491de98cf4f9c80d4c65859e319416546558caa19f2632c0ef00ed318ea0594aa98b7087499b4c53ab320dea23ec0e90151000e001847c980f000cae84c058006454a600c0032c1d2ffe001924a976b000c6fe4bb3800637e25d8c003287d2ebe001942a974f000c8e64b67800658625afc0032bdd2d2e00195e695cf000c5a54a9980064a7a54bc0032ba929c6001951894cb000c9fe4a0b8006576a4f4c003204924d60018a6491d3000cad748dd800649fa46cc0032ae52356001908e91a7000cac348cf800655da465c0032b1123260019596820f000c083474b80061d2a462c003274522fe00195949167000c8a348b180065572457c0032abd229e001912e913f000c88c48998006412a392c0030e492256001953a9123000ca89488d80064fd23e9c0030fa5222e00192dc910f000c90c487f800652ca436c00328f921ae001934490d3000c81948678006522a432c0032925218e001935890c3000ca0e485f8006506a11ec003047921760018b5e90b7000ca0c484d80064fc2424c00327f1211e0018f949087000c9ef483980064fb2417c00327c9207e00193e2903b000c62d452d800614b240ac00327592046001932a9013000c998480580064bfa3fdc00311951fae001907c8f37000c3cd47e7800646623eec00322611f660019150865f000c19747d1800642ea3e4c00320e51f0600190368f77000c83a40cf8006033a012c00300491ee60018fa28f6f099c27a47b584621bba3d9c5df20811eae1ac83c921d91ea61a983a922391e961ac83c92be91e8e14f90d08f3f101c505479daa2a42aa3ccc6070b011e5e0da8e1a8f2b099c08a90f08ef71764a27475384ce55f239ac0a1062d1cbe15791aa8e534b1485b471da9a63ef4ad64713810a07a2378c6670cf618da373c2e525b63ce2371c003039245ac25b93308d8f10ac8e085648d53000c78c842723451a5e055919500821592316c36102c658822fec00328ae0cc46b445c5824245922dad41101d20d3a27ac3a91f9913167d3917e88ff11fc1d8949e88ff12bc33d8638829743947c0866502950c860428d4e860f45941338279822a5562061c5430185052e2578c79211616ba05dc2310a3e02da00ec279060e3214924801d060e09e462e847f0296174405d90db0a8619ac50a83530d020484190414b860e320c642827918ba300c00e80bb18fa491c30f878b22ca1d7408a814b0b6631bc97685c9142a08a48f5414b860e321413c8c5d190631f430f9165022a007423f80bb21b6150c50a81210d020d4c882814b116511fe64280bb18ee09748b1866d22ca099c3c181152ab24b143408c552572048454b910314290c1e18385d304f200742a185b92b46444c2d5430784f20074183858312b6150c2dc8e1b256e38742d583ef0a0e1144192c6470f6244ac33e4307803a16e413c801d01760c1c2ec86470f6219f41d69378860f31d418385a1235a065c6c5430798ea3672151c0031bfa51ec0124279803a14f413c8565054610ac1838045017631fc19290db0b72091486e847f0756354c6a48d6b03c623a223fd2d90c5a4942151c47f060e007413c82a2860f007413c910f0b063214183867088ff000c00e853d04f202ec23f85d3282e4cac335447f8176007429e82790aca10ec1f4843f8b72437221dc0030862527c0e78f1687eb0a7c335432584f2090400e42a3854602ea183cc77003a14f413c856507f61e0c3b0825d0bcd0a8e001853d0aca43fca0b842b25fa4cac012866b039e0fda14fc00320a509e614f8115003a14f405d85b91c3643740e682790b060a8c63f804700820c1c190957b0f621764174873686431a048ba8c84860f16e48d6901b24a20a96735930e8547000c70d81cd0b724a5c86e90db0a7a05141a993a3238e46b4012901b22be4c3a13cc0030b724a5c86e853d0abe387402483e904f10a7e001801d0a7a02ec09c85b90b36386c70e90dd20fa)) (q (ReplayFast.packedGroup 6 0x46442118411112a20741d082bf05760a9c1b282d7226216e436f831104b647061b2905722e946460d4844906ca0b5c44c9307226325ec30f897ea1eb0b4c1c782cc8a5f05b443142d7874e05a403a94530b3a06c429790f50846104444a89e9065e08f48a882d7225f17bc9f050f58b3a05a42978075074e06c4a29849f01ea14d4acd91c1225e0f441234899a26206a6224919107d606a429d88990856109420b881d23661f4c0b694490486160c8f285b321ea313c67251e5a32211241f581a9113210ac20b881d23661f4c0b68243299649445ec46df8dbe473a87ad33d19c906a644c844907d646440d4895b0b4243d4148827f0bde2ec440e83e7082a479a87ac5a1089247942f985d521e9479e70e91e6a1eb16844ad844907d643d4a02831b23cf14c46728c4f1b31479620a87fb1803151ca2441a9913211240b481a904ce0a4413f85ef176220741f39499180106a60b483a7113211241f59191035210a420a8ebb112a0f245ec41a988920fac0b483a70be650d487a942d009200fc02283cf079206a4169954b062e3efa8f1c35917b147862dc8bd8913311242f885f70baa462c8c88665113251228c8d1910891473e9878bd8a39b4de42eb8860a3830e9c2f8886302c250b28ccc28f297d25fea768ccb0b2a25fa8cbd18114990fae2e990cf210e44dc89992d12316227c45383eb06b218328c8c5d1055e523c9f0922d23174b441488024a25f011c092912ea2f3108c86787e70fa6509c132872d202d234e7d388d29f0350dc2f886651f01454e096856484b70b34169838f10be096a8a8c075074e0b4a8a3c05b2c0d44de2e993e0a2634a84224512f8fa617c288cc59d29f9444e1189348a1cb4a9418a50df804a1f4c86ac4150be11fee2fb84150ff542ee2cd9564a1631754aee508f84fe2ec2806cfe727a125b6479896d010a2422636d1950072127a380cfe727c11b262cf910f18da446a295c5950ce21e34391878b0eba1e0c3688233201a173c92c83d909de038c108831d0e0214ac355808525a61b240f580fd0379263675e940d036a49924bcc98d0b0e25e2846d09b2805422e2078842a0ff07c418b507d8a761602284c8bb0a1241ca83dc54327f541d6a378638a0e714f4a6d506182de089a82dc53d0cd5414e7cc8024a09712ac012503780820c621e2c3c5078e033a819c09f24f10e5633483950b011fae7cc87ea9f4f050c7d350239fca15842af841314c93f9629f87b914ca109c2b34fa389be41fc271460b8cca182c2c04f998b5215827cac58f0b16245a7c0cae70ac93bee025935a9133099ca4c47d98a7a2262309c225019d11262248c750c26186c3128d0918863e0466c859905a226842ca82330fb2293412294551df60e8c9e047d9a76204540a0917527810b462cc853b074e01d487c8ff721c6545c99a949d088e110c0128dc30fb20a9c1684f818c4a186c6218d091f322934118918127820e8c7f783a302d2167403a83a51f2a3e042218c009f33189430d8cf521b62fca24ac40f004911263098629092a160c224801c892b184c314801d092a184c31294d1089217642ce85991f3233747f286809f330abc2258edb291e0e8c1ce8fa31f313f96312917911ee46044c94495892a184c314801c892b3f94a6885d90892160c81986808893534433282af08963b6cab7944b0892194c72f88c5019e01bc24a849b01ee408a819c6130c4a0abc2258edb26d653442ec8d8119ba184c312917913494096334881d10a710844294f99855e3e64167502380960b327cac3a700ea3e041d28f95004a049c8cb4fa7825e0092636c40f14c91a461ae94428c27184c3488d0318da187c67f82af1fca2d1ca688d810cce33149b5917b131921ce1e488728d23184c3488fa706a2581ca5f87c119de40068e3831a9ffb071cb0f4fe5ac0e52fc157948f0f813e9e3488b551f4e31d47f2899b0b2a31d48bc8cd3262a4ec27f2c6910c263f942c38ff719a53f9634886131fee514c9538cd29f4f1a443978d188ca3194c32880ce8d23184c3488fe50c3e581cab594bf0f8205047d38acb12f6265c61c82331f830d0c92c4fa7855e523a4afc12d0049226696690288d233e9c6f48fa71f822e7c309862b12be0074224872f055e3e9c44c83bd07a20f3c0678af500e6368c13382cd067a1a4244cc6130c56257c3978fa711322bd27fac12d180d2266315801d08920abca68844b2ade199433386531cbe0e84067816d00e61d2c0479527059a41ec44c849509321664a0f81fc9f8318ac00e8449055e0e9c03a95291f82160c9ed832f29393f061d382af0c56007403a82cf04ce1cbc6d18af49f4f184c30f8fa7079221cc6754fa78c260d6431582af003a1cbc224930f2622228c9d58fa692bf161c4af859512f236066c094d09f4f1cb4a3a81c5152e033c7a1c0732ae1360649a93b08d3b08cc86b46139e8636046818c6d0c3e33fc3098b470c3e33fc34e83a7131a3e9c2c195430a76112c21e857c9f4f28e4a2a898c9b0336047a18fa7074655ac7e6828d04fa291c61e82311f823fbe1228d6a9f830d647f78cd320a216cc928930f247a3eb45ff4fa79b02291c5aa8fc11e8636045aa8a470f563e9a309c3a30c253f061d38fa7a8c6266a6fec3c91bfa48f26c0cd810c3e290c3978a449b033d0c30f8fa7074655ac3098acb1872) (q (ReplayFast.packedGroup 6 0x1bb4244404f84761224840870d0c4a340442d823b0e1a189402785950e32266242dd15b0e191226340870d0c3e23c442d823b2482122242dc70d0c3e216c478ccd714964604683485b90b61c34027823b144e23c466485832ada1c649b78149227e0afc6a948f1898e160c63685870b2a55b438c936f0b1223c44b382bf1cc5289ea918da290b71c3468984898e1a1894027823b09121c644bc470d8d02216c11d8f23083e1c342c18a26947736ac8a2485b8d02216c51d4cd99a06186c6844a3b9a32186c68f485b9e4608ec7eb870da2ea45cc67c81150e1a2944887916f25f513fe2dc948721b10c4e526861b148d013e34084ff062608ec027858310b6187c689841f223633ca42dc04f0b060c4c11d885b083e289e88d8cf890b7013c2c184ff062608ec840885a809f13fc189823b009e187c689841f1db633ca027c313047642041898513047633e40278d0c89ff0c4c11d90810d0208ec1898a2709fe189437685832bb233b227fca270b0613fc1894a27862608ec51d915b144d28ee20f952726c9289e2898f7c86271a041898d4d1f723364791861f1476161c5134fb99a9a45dc7dc861f14953ee68bc8a2a9a9b08ec1898fb919b23c8c30f8d4d0b0e341a66cc23b248233627dcd1771e46187c7dc517784760c4c92091909f7345dc66b43138d023c8c30f823b23320c4c6a6c583197e47fc66b4313a3323c8c1898eb91f7228a430f823b1b46099c66b8c8f155e4d94042848d1a994666791861f047646642c1858719ca47fc68351999e4645dc7dc861f0ce21e0c3a68a4b1b4646642a74fb9a4123c8e7dc8f2289ff576467c404f809e13fa96dc22f0b9d48263128489a2ea4824668431386261224840823a9db74c548834489862608ec24783130a2612246898f7d0b06216eaec92da89130c4c11d81a9091218948ad85830a76112caec95bf0afa4044281923b0a6a03ac078849b0842103c42d816302024c741d5859503ba28e242dc85b004a0aa476d531d82c604041d581dd11e5456e31286710f16340461d8a4519521d74118952489130c4c289823b1efa160c29d844b2bb215f491d8583047656fc808844b0a7615f40d4848926da126ca6e8421081e00940b181010756077451f859511ed3df6338878b188e3434528875d1ef90c4e11d83132b82336666c915b0c4a08ec8c88979248b112c9d0936d081a10740128163174d456e11d91911faf160c8ff8cf89f7333742c38d0c862708ec0d48fd7098e44ec899828b1f923ee4246831322b6140c9224fd79fae336666c91909faf08ec22591910b0638747eb8cf8a5ff2d342c38b36a3233c8c7ebc625254e068a791d19119b9336697f94e919b2186c791448f883e44ea244c59900e61224247853521f6140c7eb857e86270c4c7cf94c69e473c8c68141b1836604040d84c6985c231a227fd0dd09fe4c7299bc59921f54cc620f85f6a6571ee49958145004a103c603532b8b3e15842cf95c514c94c1e75e8feb038251d406752ffa53e186c977cb470b0e2cc224ec49d093e111421a42b185620b32149c293026e55620b5c3610a8e05ac0e58112a5bb28f41168c32a5b733b430d8cf2a57b15ec2418580a563161c5e452a799a234048c08a44a54b19c43c1874d0a9e32fa8a9c66522a61f4a950c66706aa0d5c3f385f0842b0ea410a529fa57a2cca93fc3612c4125e6aa18978a4e3587410e814f06ed499e7fb9252a4cb10842078838a4a7112c2cc853b2b4a4ec28f9d1f5051a09f48f9524ba0f6150c94592eea48f20449c4522b8a8a4f0a912c3a92a0948663348357278547d61ba837d027a20e28f9c05b10720dda8f3c44b20f147962cc844b26da3f64a05857d1fc215fa10ac0750276167c0d981af042a091a8e8c3531f9a432c1da519782765182629c35518a543962cf911a98db3ae4636423b803a08ec31586231a3d2136147884d0be6199c9c04f81884a43fc2fb812f1f0135060428d408fbb071442f81fb077607dc089809523a21f727b3d0e5062138367e4831899b333648cb8d08850b0a143dc4d3ba0e6443a11dc01d1a76131c3158f670c56343469d823b0ba250f43158e0d0e5a19c45288c47196a1e2c118875d26913d9e2c88d0c9c2b165c2c889929c1b18ac5fb4d3b8c5218ac68c46bf8d7e34ec706846b1c29380e7018e0508ce3d9a8e0c59b204516ee532956282bf072c0af425d8a7616ac2d8905b0b7654c211dc25d098e08ec62e823b0c56337211dc23b0039350608e8d408477470412e828f04ba162c11d51e199f22fdc0e483531fb1470600e862b238218ac3968bf6a333099c8cc51c18d02162c8bc519987f64d9211dd36507f608ea8c8c68122f345d40908a509133162c00e489587520d4c7e6940d04fa0a34093874b1e2d1b7e22688388a5f0ae4162839c807352a401c81fc88930d3403882d282cb0f440b243eba8da41b432684b8872f4f440a3433b8132138a16bc043008e07f212dc23d03f906a62249199035211241f58680835311240d4877103520d94224889907d60b5c89891910846104440e825b2a4e0cec0b6839722f2470219dc4490352464419d85f310c63f1c24192128677112412d83eb0792478212dc449035246442118411103a14bca22844903520fac8c88423082220741d0886304b619f419d921284b711240d4889907d6) (ReplayFast.packedGroup 6 0x181629d902f25fa10ac20b884887bb387421b831a830f045452541538466060c0c385cf0b92054c06e84ef2aae1814300838116b20f728a4c2432816386a8a2d219088620e289fc523193d36ee2e18dba8d671acc898c45b1c1543de200854e84eb3ca48f682750576093479950d9a5761f4286ac28f2b350cb619682b2a16b47b45bb400b9532002a791d2ad1e4540be145895f8bea40bc97285d5027e257a142c28f05090b2618883191f3e0b22858c4250bed4296aac8bbe9d33281c1198a3e8e7f467446585f50cce1cfa469d437284e17dc21588d291e723cc94090b51861194e334865282a30d4c0a8415f86c2057a417c5d121610f1e1e38e98800303640004285905e0a12839c0f5276d2d4e0108b52a0df175486a4e3980f638e26e7c53f26590a866e7863680ab01541504fd786a25512758c3bd1d6123a62a188e8805b00b483748c9802e23227dcc54329b502261058088893b12749f44f7d809e2e34a6c8a6e91e7280c479823314713c8e85289ce9e2f2ca43778a589dbf4ba44dd4a91a46e19b238ccf651ed611547b8449d9522585c2c88aa8818b013c50d87291451006e06284c7050e006c1d4949b0f52463c09b849d10ca1c64226840d27411276062801b098e0ea488e8669231e04dc3d4828729361c6403a9187089616748f3849d055a1eec2bc4c698132411a27fc5430b7213fc76f8e1a97e74c647e348bf8032216e04f804924f1207e0a18c7a80370314143801b2ab20d4c5f99459025622fc78b8c69118914260279165197d125618c831706960bd210ac66906de0852222d0730976032c0a7850884eb130c17b81db014239c4018827501190ab6156834b0595006e062801b2ad6111200dc01b009e16848a48d9c80370314143849500362fca24ac0c5098e207c1fd801d092a122240fc0c5050e55ac8ce885a8ab71084207919d24ca207c2ad879a90b7112c29d859927850316a4880c48f5b027402640c58f5a031442d47ad9efa007406284951f72168479187ac9f7303147dc853b1fae031497193a91f4e55645fb4fd79efa031400e804f092a19cc3c187611fad3fce2d08d9c9faf099c02785e91a313ee61a98bf69efb112c9b680c5009e47843764edb8a862312731c35107460abc1ce816d27522052689c12f01f5341e7fe881493ab0a34024837c8f5b09146ba89d525ba1eb210ad32d0ca503160628895042a031440c8719803a492438c49679f4e20541be40c5842a03144b3895b0b421cb4122804f1aea27543d68a3d1dd633224b3c0c5042a00744ad87188f930084226922a8e332fac5e6923117c5031602780c50e5a1bb2062c215003a125438c8495009e29f45d089f512862f8c116852301891c6629d814112ce1592329c3551f4e55d441c44958b22165c3d641239dba3a4478981231c4d085610a93ab29a217748a382af06a20e8c1ce816907320f2424a4215842a1cb4222911f0cce19a42ce844b0e32489430792af0ca61f22222c4ff17b1085610a844517e533ce1e683cb019d13fe225854309fd11161a983a902a2008c01080190bb611141a98fcd1fb62ffc30781d30ca60f348e84bf3809e1bb210ac21517e63102432c3a910722192620c04f13ea2f34775894297e70ea44cfc04f1b15085610a8141153215842b2872d0b06259e1fd8488842b08549d583a3200652fc0978814842b08541a98ff323c91bb612290a31aed085624a813b0b3e1bb410a80f50e31125602782451aee2e84ae489428913013c33987830ec2179c5f5427997e6186c5f6423b855212220add1eb220208a404d85c90b66019a028c5cd003646741aa84210929013e02886250476056c13c8ced12ce572c8cb804e92cf01440ad8d131cc609e60ad80510c4a33b45f58d1319a234042c382791332259c3969201034645d433881150f1647ac881875d0452549465442799a02161c33882790f061d342a88115023a556452282870e591bb61d490f685331bbc4db415b8476056c376815b04760a643408a27299e4192478c2670be50a66a48815b8476014430f8299009e2fc40ad8cf2853308ec028861f05320a3c76d959b226219c43c58d07133e32bc620875d217d0fde3f388ca8367491466c858729c90146791805082b71cb40e491332b820fda028c05111e2013c028823b035201d41d48f7d0b3e04ec10a81b3017e03cc0ad4f7d809e01447be83a9047601d41898cd9035253942c38d1f0462496419e815b1b8635aa432c865003e03ea7bec23b00a2013c14cc28f25420ea41bc812710c50a160a0801b0aca0a641424c0583f608fc602405180a23c8e67c90db17ed09e68bd868080a308ec027805104f23b6e20f8fba84f30144027828f12fe09e4027405180a2294268fcc3d0c36310a028cd1f19b236ac2ca80509a3f347c731c23b0352494a028c6710f161b0c3c186d10476114c1178051188e430c2954dabaa02266a6a6c5992b7d347e6a68a511a3e33726a6c9a50b1e337213cc27919b9347e33887830e9a154408e89a484f319c43c1874d17ee09e42a84a4b8ce249643c1833d0da24acc18c415187520544a064967809e524402788f10c4a22545f548f1809e216e44a8bf68e1b151c9e4866a86270c4c30f94c289130b84132404f8d021224386861f0476013c42d841f25ee33ca42dc04f1a261c32027c04f0476)))) (q (q (ReplayFast.packedGroup 6 0x44841339559063e3f32426c04f0cde1e0c062815318de1d843d48bcd22fe2faa18fc1a1031a030a062c0c502661a04140804f0cde1e3439187890d261e0c382831f109a1d249868cc9197e3fe42dc83bd0cfa18fcabc8cdc8e9328f451485870e91213650d930d191d0c7e0628281009e19bc3c187050d020da408a904304ce04cc3c5875d02a60c7c8ad801d19ca326451982310b224d2218fc59f083e17d43328562818b04cc1408153009e19bc3c187050d020da408a878d0e461e24349831f018a4c346648cbf1ff216e41de867d0c7e3374abc8c8e818b031451e858714510c7e027866f0f061d842cd824121f60fec2f38cec85030c7c0a9804f18660a0439f8c1f0b0e19b43c1874d1a322e82140cc330266281434091810502307a18fcc111876054c0278c33124a307c40c828182a6013c34088ab022a0904615415b822a3b7a099c153009e0c7c33787830f1a1c14391813302b636143409179224608a43c5875d0f061d84027884d05022fac5f1885524ae442a140d179224608a405081fb009e0a4c0e2955904ce0a04164851310aa17a468048558b0e173a426cff7188e33420adc1532402054c7fb884d1992056c3a4924922923392426c15b02a63fdc5f88587109a1d26027866f0f061d3442a415b8e92328c0a98ff7191e161c027866f0f061c14099815a8e93054c7fb804f0cde1e0c3b087491a0245fc664474982a63fdc3a4858717e11d260a9804f0cde1e0c38281330f161d7477489250e913ba67fb8bf0988f2f348c9955897e332fc86d8bcc90ab1a049b49042826704540998ee882b7328c027866f0f161d745f8815b177d1d265f5815b19d90c7e0a98ff7183e311c42b885503b605cc0278c330b0e19b43c4878b0d261d743a482058a3e55e4a928f510cc6528c18f8205203d1d2660880a10e9118b62a1862d06364bf42558025013e10a4036804ca2f30a541bd9179230f199c9aa4d0d822a04dc0938d0d0aa945e614a837b119e199c8b8448987f612228bbc59b2125456e2cd8241223604a409c8417284e00928a4cb5314151cfe09d873e89eb0a3c27a50e9aab2045409b81270aaa1f4c91a50bf8ba22ffa85ac7a902a5429605f95529fcb4bb487490a89efb027c20e804c9dff04d44c88a649dbf0fec8834d95aa163f94a64486790ce0a3ca4a4d19852a0a4caac8115024e47e4686c3fb119532d621291068e7f0a5439f9105282e10ac41c4c6f82760ea48c7499186be0b844c3c3bb2a6a5612244c2670911258629e93ff1175054e0a98c6f12c225f42c3899092c331bc0a98583132216444b090812bb2261a637c1530b1e165466481530b2a165c2c18c6f210257646724caf8b0e24f2620d10f13092e4e4a58587129d2e4648d8587123d2d6608a88aa934b0fec919499f85c221aa4b7c267022a3a2a4a9c22f150922e645c90c30fad24c61168e9890f316849e14713991a147c66246c3976e147c5e3460594062a1c3898c0e859347ec42393dc830f131c14594770621054e0a98b6f1262061c4f1822d1726013c339878b0eba56f45be94550d02006c5c5952516ee2e0c8409148830f054c5b78931030e006c5c8884d1726013c339878d0e461e2434987830ec22e3481a8f8d04ce0fec0058b7d0e522ddc16484899b2a47b20c3c1531726013c5b789310ce61e343918187059329bc37782331715061e0a9893105922dbc5c9804f0ce61e34391878b0eba0a2c0c342c996de1a045c9804f0ce61e34391878b0eba2e347be8fab04ce061e5c5823307be549419e90b482a7013c33687830f1a1c14391895302a6061c24486810592013c336878d0e461e0c3a690a30c0a154436186ef121a3bac4dd46c3934a047452842c98a76013c336878d0e461e2c3ae90a307b20ef443c86ef059226ec3618ac490f334345fb8a510d874bb41a98feb0b6619ac7d6867c89133b7c24490a30ddd061e0a989530d860a1c0c390a31882013c336878d0e4655641ef83d9067a0ef418c8ebd00823bda0c3c6c3050e234c4a981530d860a1c0c390a3048a006c027866d0f161d743c1876110f22fac5f185e70b9e0fec2918f77003921e6027866d0f1a1c8c1ec83bd1d7a3faca058f9f1dfd061e8518bf714a2061caac46c382a60eac8518fee891326948b78a5082a7254c0a984888c0b25f45578cdd272a3322244c04f0cda1e34391872d17ee0b2653e8943272a2f8a13acbcd22f6250a0a9c99f109a267c1648953050e006c17b804f0cda1e34391815323da0cf413a894326c22f8a13ac28723da0d2c39a80a106ca0d4c7578fcd28260b84012827511461e442d0852d23f5054e027866d0f161d7424481531332346468090bf1951054e027866d0f1a1c8c3c5875d0d861e2434987650f061ca44b78879196a32bc43d8ca307b6469c0a98115214912264be8cdd191e42fc66442c98592006c1428b58859314ec4a9804f0cda1e3439187830e0a0eac340836706d2099c08a93b118c615941fd8489098e10ac164833d069a0f7c03b82291b6e18144a14489809e19b43c187610bce4e2c2444953809e19b43c5875d12a6311c8ad8a052b7a307c61990a32a4a173c60885232102300a8add387174140be90d8bea933f0eac4cf40c5818a2912806d00d028d2fc60278ce519da249464c4b59801635c41fd8beb08b22fc2525c523153d) (ReplayFast.packedGroup 6 0x498a235d5cf02fe05e473b446988d211ac23d846f08ea383a238cb651b990826276820888d311ac23b847108d2389223bce1308ee3e12288c44f0a212dc633286670baa20bc1bd8c672b492dbe010843292c73c1469b8e12904738cc6d68e4088e71cb41758fea88d7208c239846b08da389a239ce2108e63e4a4aecc8718ae147c639477fa13e3732193c3270efd25664b189590a3e25725b2cec108da3ada4b8c6690a7e3e9c1bd496b92e2264c28e896a960f12c40674a6f9352189c4ce4a158a62118a4f1c74900391b2e41c86ca92e3146c2918970931b12b4432445b8a6e1414360886488af115c22d496fa7d6211c83648eb9f3632e467093c71a21232e47b88f92b0223aa45bc33705d9219e14f8636909b13e400e483d9e26389c0bc8ec290473e1c7c184791c21208602483969033012421940d181a2036471e4147804200640a34809a1060df23dbc35317fd1406280960c8d7f02fcaa544f98d7e13e23d7c8b71a51195e32b8e2a8c5b18b43d7847908d638023d7ce0b08da3d923a4ce030e9111565838455242e38123a9c4250a611d267058f7108c23daa39fc66707f11bce33385db0bba1b2e7d3837688b7116c7b146a58a3632e222ad1f708aa380222dce0708b63da2316cf711c0a11cc7b044ab823a18643d744978fa60fde40e91b2863f10948a940a39d161094a0b92790086301ca8580a3018203ac2608726860f14f44b083e90b610be6818874b11190bc68f68735052b0cacaa541538636386c25581c7004904ee6068407183102365c985950b1e3062045c153011a219c045408d811a2e2c0a98b8d011620645be8587009e19cc3c1830716c904ce1fd91b4811704ec261808d171604cc4f18b6f02a61a048c08b7d011616448408b70811746045be82311042208c0278673237a1e2c3c6875d0e46173c97683df09de038c108831d0d561a8cafe808a827702345b7813313c62e2c118815316ee0bc414a82f914de04ec5be85870462013c86391bd25a60ef40da8ebd16c90be6027873f16fa161c339873f16fa1e0c3c5874d0eba34349a4910525422dc214ac08d0266278c5c581530d02460414a8b7c827704ec1208b8285e302340278b7717162e344928b7d02a60a562cd95d9170504ce04681330e5a2d92149c2670609031610186da811719cc3c186d1200e022c0f540b993760484557408d811a02e44338152811b02e40468153009e1a0433788ab0f060454382874106ce099c1498295018a27d453e8be3240a0d0c5fb4295809e19bc3c1870505261a0405c874d06ce099c5f18295063e2f3214ac29317b2013c33787830e0a1a0405c88ab022a0d9c1338e8b220e2d4c21587d305290a4e0a9808d01721a04027866f115604543c187410e0a0d9c133872d018a1b4414982f907ee4c346648cbf0f2e0bc21fbc74901710c7e2c3936685f3013c33787830e0a1a040a9808d017222ac08a836704ce1cb41498e8b05f228cc64c80850bee46546a742f98d02013c45581150482054a178d20505fe430214ac681009e19bc3c1870506ce099c2f980b8818b2a246198a052302307c7458c11010a30ac883849707f64fdc60140b9818a02e4027866f0f1a1c8c3c186d1011a054c14a82f1148a340411883d9077a2fac1d4898c85e30c7c027866f0f1a1c8c3c1912114fa27d45f1823107be0ea417c8d6b1afe370c178431f809e19bc3c18307809e1edc8904295811a1cb45f58153018a013c33787830ea64482062c153011a1a04062804f1156045433787830e0a1cb414a8a45261a558c6684295809e5364149cac513764604ab18aae818b013c33787830e0a40bc53e40b9987602e40278c330526307c2c3866d0f0603145d04293987602e440c815285035334aac40b9811a2a2402794d90d010236046813302a60a4c1408c6f13ea2f8c027866f0f1a1c8c3c5875d0f061b4411890c307be20ec1e083bf179a20f42c385cf20a2038c27780b885272e84140d0b5011903162c383072241023602782930cde1e3439187830da21a0482182671156054c062808d05020a540908cc91ff248141de833d179a0c64040809f218206d41db918710110a5609989f50266054c0628681011a013c45581152086099c3168a328527054c062868102660234140804f052a2812140c04f1b2a160c455896f1b45023609980c502a60a04340804f052619bc3c0870f070e1e3439187830da2410c455803504ce023408b8121111e3344664826d1ff248141de83c1067a2f3418c8081013e43040da880907c21a1436581bc811b27d4027866f0d0229145148a3d11560464821826d0f021c3c1c380350b0e1f54027866f0f061d3426182f702e6153c8d28a3307fe2854341868500ea1a6c35286cb0de61cf4034808d03760b642528d311a4e34b469c82e1013e073c8254281809e0a0434042938d02013c5028293052b3b2460f4293809e0a06afe88aa818b054c02782810cde1e0c3c6874d0e460314637884d052a0c7c6478bbf21d20a4caac94e10b16049c17083f718a90c7e0a981330502013c33787830e9a0314637884d17e2013c337878b0eba0c7c5e68be30462161ca928bf6863f0a54027866f0f1a1c8c14995591f9a538409382e111961f9c1fd9249063e4a925f8ca2913ea346451e484d809e19bc3c180c502a621346548bbf1932)) (q (ReplayFast.packedGroup 6 0x18942c49165154d0d1609d81c903d60d4c09e814112f209c419fc3bd08e60a063d9885e84e3261434e8ce283d7050408a808d02760724746413b86a60eec17587b300b504761a9811d02760ef41db940d020603ec0f3c3530f65060e138895082eb050c3678fa6823b0d4c09d83bd076e0ea4a058245076a0bac08e817503d6060caac8267058a39dc0f3846b0c3618a41898cd90db223320f3d04d1341060e1a983bd076e502c12283b505d606d408a82811262060c0f3897e83070ef48b990c70d8a07940c189e50702359c7cf8a35053316e46e0428191ee264c85490c70b06030c4c441eb86a60edc1d4940b048a06d4479899b1186340c52388c71f5e14ac2ca87830f16114c368875d03ca172408a85b32ab237041628c7508d505d61a9813b077a0edc1da82eb023a0ea40ba862505020d4c1de83b728160ed417581b5022a079c0f582990b0616542c780c319750a6631290c722e645943918299144608b40f24299a15208cc37789b083d707ac2c180c31306161c4ba41eb8c4a45cc8b28723120623b43da897682eb04741d4940b048a23cc0ba9559058a0b0473b8e1312122b2c30f846a82eb0d4c0f38115036a25e4863917303ca1c8c14c411d8752091408e895503d6568c616411d836a0ea4a05811d048a18940ba955904ce0b14235834882eb06d4a05811d02ea0d4c0f3c7b31f4d05d6312808d291a431c33982670f0655643a681150aa2252c60c92e713fd04764798c31140625441388595218e07940f38115023a0204613927f0d52306a09dc35302760e140ba835308b905d624981751fde0cfc1a28930892723cc7f7438582760d4c1c2845d8f6605421c2cfcd281a0d4c6198267069209146ad8d6b02f605e44799163291a34cc68f82b923550d264aa8951092618947d4413b86a60ea409d8175067e0e141a2893121ae160c2ca834919cd0e1647990d70b06165467183499c36502c061433f86920cfc50890d7107625fc7738daa869309144cd88f3121225b41a18d4308fa35a20bac24502ea0d241a289311ada435c737859519cd0d2612288f31ada435c737859519c50d16312903b10764e940f4c22d136905d612281e9067e28440ba8988867f18949d289072a7e23820f4c24511e626140bace6f1ad904ee1d4824502ea07a475b8271027607ae5038a8b186a304c1178595010a431c0f58d43022a4aa4aac413b8c4a19bc7d591b50f16099c3ae9559022a0d1409d808d22ca0cfa1a2c35318fe4674633433f98123bcc4ff4271987a23cc6188c0f0b2a3ebc135c51f069107a64aa894f11fe239c4a8892b1292124c312851f010a3eac3c187890f0246d4756826704e209ac36887410d261c3c1fe8345067e55642689579070a045427b845d03d1124e4aa925512a105d61d4824506a63af41db940b1b1e35b46ae817902ea05ec69a8d551b1a1a34249803b1dee15742734d8f92aa25443128d8e9d7b0ea4737894d1cde091475bcc2d184a2804613822f0c4a35da746cc27182e18948b24e77856e46aa737c6790295399e119822d148139061fd840700162f1a61bcc3712ca08cc5204dbf9d1a36fa71ec53b00ba3e9c8794263930e098c7154e33886e423486e4e2b9fb20bbcac24c67853e416a4b8d19d028625c41fa496592ae30dc50442ef81920bbca9a48239cce208c6338964816f24445648233016d38864ab88231519387e0e3829e8aa7101c2a9917e97172e2c67a861b19dd384e1a18d688477177411d4e11897218ea6f2c37b06ae0d541798de5004a01bc3d64e0f8bb24d8a703c5d91c0b505431b4d2f80b617646974e03886e409c31a4de586ae0d543338d19095e2832697c2a90d7531ce1a985d9050e1ad486882e5069a54d432548239046379417f8d2e98cf267420289808eff31cc47c446b88d61dfc6df4a0d98ce011402f48eb91d631547c1479f941a1e7c509449189220cb2700d40b0ae222ea6e9d28309c9370e970834f01ee139a637c5e30ad5029e053805e98cf0d5c02f8c6726be029e05380bd03b12df61968c6518de2df26d7c1c90a9212dc2d8473f8cd21cfa6d6c3ef23e5367e8eb85a108c50fb6011802107da103468c8287059249d48f64d958bbe0bce1798b929b0b0ba45c94d7f896e0fe269bcccd19c2147c6494d29aa1a0c42686c58320f1315662a8d0d19a9349ea728ce0865b0b4c19682ce9a3318ec45b86349a1b10042028cac98ab100c2028c9292bb3e6c4ae44b19b9e3154a5a84b1097934062218580986f08bc1168c3699a318644d448cd919a14aa639c9950462255a537ca6f0c5618a44cd4c6f817e0aca077c0ef0631319e1a9883905e6300a62bc45123a610dc06690748d9f104c3674c55804212dca5a4c47819202f41a74c33a81640741db4c118c322b52601c667172620e25f8c5990d9645143d9420f841e3b52110c669044a08825c9c4ad0c752e364bd845912f116de25a85b6971718945c1c61f19d52c1e83d8b0710b92df68a5807700760df25bbc4170be9259e84d857c8de71134379418f831e1602379c6f323660d5c1aa8966831f063c2bc49d593aa4fca5b8c5a108d12d962b795d69197482c2d084ed842a0dea0f1c17f08ed03f6465896b1cde3c440f18e8e811336fc7128daf1ba6367c70f80fd011111ee2f9922d16e111de78884611e1511be26d83150c66) (q (ReplayFast.packedGroup 6 0x1dc2218c630b0103f6259864d0c69014600d956b01160a1c02885cd0282002c8ce86671c06318c83e82432ace4d2a044c01b2ad6022c143808901fa078ea8780412af503f607e83a900360a1c044836f093655ac04584d1069a4c6c18b81eb0a8616e433586330c5e048e850863c81fb022400d956b0276022a044c08900360a1c1bd95590752126cab5812309a20b1c1a680fd0b06256c90c849f088e14d207ec24503d642aca62827908d603f46f3893904e224fa091c08900360a1caac83a9093655ac1b283fb085a114c26882c7171a091413c80fd2816048ca6281ea81fb19cc23591b5127d022600d828706f619a42b2801b050e556424d956b06f6022c932801d0cce380c1ab83a918ea134419e82c7069a42e450a85830f3a14c412294291b7e03f4235856d2112032c78491cb03c60222268c01b2ad60a1c18c8a3b2a11126e00d956b01160a1c86743a592d6256200dc3a506a2006c14783a306e90e9600d828f06f3433c04542f3a38e139214cc44318dd060e1f9818e82c32ed46bf412f8802101450c411d853e0bcc012408d853e3b8c012401b823a0d440b0801b023a02340b094890306160c34e827d051a38f409795d90e02156c5ec412f86a213443dc812f0ac106be2f1937882c3126c08e808d275e04741a8808d02c2005400c80fa82c3058424d8183023a0d44046837504fa0a645ec4161823a02341a8925b023a02340c1858302c20e941a881a9004a1e4484d8379035e402a1bcc11d06a202340c1858302c20e94012909b21e2041c8f8416186a2049c0b083788b130f3c1558398893704741a8869d0f6604740c1827d051a160c1a8808d17622054332816d0af619e41cd42998b06256c2dc8543116506be2c182b90f5e126c00e416182c21a4415c81ae830704741a882990306006e773801a83d308cc0f44183853204741a8808d030650342f48d128307060c046811d053252241a28bd88307162408e808d053252240c1469da97e0472268c29f23650a6608e8351011a0dd4731811d06a2023414c837504fa13448a385e98f664eba268c4d10b1304741a8808d06ea099c0d4916317a9134608e8351011a0a641ba827d2c0e04f409584d126f24a7418d44d180d60dd214cc08d023a134414c923d2622073c7eb4299823a02342c481a9053242da2c4c4d1023a02342dc900329823f5a268c11d074a1344046940d024e156e7e683511bf914ae1fd84f78a263f7a14cc7610e9a2f542f4879505311346268811d035219cc3c6872317ee29f45d089f50f6a2f8a268c11d074a0d443d98864823b134404586470bb2047470244d18116047404682791b150bee298943917a509e66f482788307386c2dc834524e23702046c3a3011a0bec0c1808b023a134438e8583011604ec87d83fb17aa11645eb413b8a760dbc097813a89a3160c85e90aa85f7060c04683a30116047417d814100162a6426885d91cee156c335919d20be28342dc87b11fc63702268c08d05f605040c1800b26fe0ea41d18c630116047424993b12962029e02f8045014d124e0e38243001605042079265102a0dea17dc3a30116047404683a905f60d1422ec5d920b60e1670d85b9070358746e043498c4a09e21a2d0ab0b321e7217dc24505f63adc4a64183811a0e8c04583450306160c29d90f31f320dbc09783f4868b047404541838752060c04683a30116420429d801d0c52085433987b30cd61e0c2f087611f4e26942f342fb8ce21e343918bdb13de24ec6fc8a76853315445e242718c4a1ca44f58eeb126d02361d1808b075204740468979030745cc3918298811b02341d1808b023a0ea40c195a305f5060e04683a3011604740c195a317b5060e8b98723011a0e8c1d4808b023a060c312948d0ce6099c3c18271127229d45e39395173109c604591a522ca007408a916d1bc902361d1808b023a0ea4138808d12f225fca40862506863ab4361858f195d09c61d1808b023a0ea48b9872304e20a6649f8b9f17da2f7c9ca8a7a84e30e8c1d4808b023a060c33887830e9a09c45e0917d179d09c6338878b0eba45cc3918625236a0e141d482711c82101ca928233127109c65398bbb272a24da0c1c271068a060c2c190aa8307022c8b9872306920e04479818307b20ef414c4381a2e61c8c86386710f061d341c0894517462f045f289f711722f3c41f90f70a550d268b9872306922e7c4798bed0dde29ea1a4c349070318941c08385973a2e644928b96870318941c08729127229d4ae486ee870329cc4f58bbb126e08bc377434997822f945e7827912490d16138833fab46022a138c27101150bee5e98595127509c60f381eb978a2f6c4f7893b1bd23baa0f3c6471c0d04ee0a183f4823b047409d81e723e504ee08e813b2ab209c40f54281838a4ce2138c28d04fa0d4c3d9884883d704ecaac8e77051a09f41338353023a447c9ba81eb12fe09c4140904d19e90a064cd8d0304660a0486b4271987a413462141eba6ea07ac138904d12f65232138d37512f209c4140c3bd050107ae046948d184d04ee1a987b3023a0d4c88f81eb022a050419f813b03e2072409e812b053e0dcc0128d2f0d760bac23982bb077a0d145c582fb20762b1a1a2c90f1b560bea19fc97f22ce30820f5c11d027a050408a8353223e07ac09d81c9068a0d2419f93a48693) (ReplayFast.packedGroup 6 0xdf433383570c1a12dc40a414f872e031c00d801d085a31d462a8d90827b19942ef84310ac902a631d86350c9e453201cc3eb07d241b2005c3a30752002c14380a906a65564619803928b235c409e95b500b6041c4b3909b0b4216047a185c11b760f2c983413d85c241fc1dd4039874602a41d4800b06a60a1caac8c33007204f42dc85432c2609342c0866b16ca426c62985e2827b00e400d8cfa82774a3492540a980362fe401cc00b050e00e41a99559093e078a01cc00b0062150c01c836f0f6619ac054814e807300c400583a3075204ec631907b0b6e29c401c413b8036002c14390cf00620ea41a280ffa156160c4a38bf517862f445f789f909562fea054c36f050e04f4095827080730a1c1bd86692a120c647cf82df012a026c1668dbb119e34048eb400b87460ea40058353007216e42a190db01524574a0596130b022d9484d85a103be120cacc8fbb053102a60058353074600e486d83a90a8619ac122801b015216e42e985e12b6a058408a8373186604ec07f96130b0208242c185a10916121c73382cd067a0f7c38d874d1ae6154469b416186a61ecc2dc9559252e205201cc00b06a60ea401c81610e5a066613191b302d756647154161803600e41b9813b219e04540a0c16119f900e600583532ab209f4147808f0072002caac828d051e0d4c1d183a900361ecc40a816b028207149924141886a02a4122820903d6399c6b78c9d19e2101c661403980165564147827d06a600e4047c2ef0e5a3f6c05381d28073002c1a9853b0cd65564147828d053e14ec9d8954880170e8c1d4819900160dbc09e812b006216e42a1831b249619ac14f928c8017002c0cc83a3075200c42dc831b20f6492c9458ee518c600e4946844707de584c40a848306f6199c41c804d011e16d406783390c9e19f2053c5471fd9002e0cc83a307520504005828527624dfc63194b10926029a0f5c1eb12ad06661ba839700360e8c05483a904122f742a18bf903320dbc335814f8a8616e470d94db029e087463b41998752006c5ee90ab0b4209141f082c505825314235819917f50f862a185b918a60dec33383570c1a531425b8581004a120c245804c872f006c1a28bdc86eb006c14790cf17f10d565598c93010a28b20b0c16119ee186467843339cea3722126c287075244cc4698fbb0cca012477b947284430b8c6944209935224444b989a3133a23e430c832083d72a345048c151a82308a07fc24501fd077eaac927f102906660ef8619188a066456a41df987e066456840a9a55211f434680a901560b3405f8017056506de80d87330202422406480cb0ca906667338e128317417c3c885e281ff03fc5464167aab20d4c4b84161993a33c42a98cc281ff282460a89651cd5035e2109106810f006400b864f0c9a0bb470840538c6e18e42ef84b880632f7400dc01b2ad60a1c04580310c8e1764ad6962500a60dd48c7808718d21b0425486531072537c024813726c6007429b8b70810f006c143805306ea19a4ab5808b006256b410691ab29a6141c38e8dad25320d3483885bf1b8249c42d64053803655ac04580310c8e58942ec828700a61b048d582bb0632027c4678073a7a20092029c01b2ad6022c01895ad050e46aca6985070e3a0fbc028c05105760c62028c6472c4a1764028836f00822ffa028c647125a0dec467866901220ccc2df8dc1225616b2018c01b2ad6022c14382f70936014463480731f9a0dd48c786690cce0d540b09201026e21944c68c0327aa0f8407e8f9f05be033c0b3830b1c720cb403a81990316067c63a845b00a613844ea8d0d1e523c4c7998edd1ce23b0c7c9824d0062035c0ef808701fe41aa0b0c01b050e01cc1ba83550cce463c028956b011605840b3832d0076537c6019083095a104c18584e482cf059c039c051075201cc0b0c01b2ad6022c1438c69014247b439a957b06960b8c0b0813d00b61b0425683ed01a9058660281fc8287009408381010af501ce00d956b0936022c02883a9050e050cad18073013e55ec0f54073803655ac24d808b00a20ea4143814302c20b1c12295a300e60dbc77b90eb03d501ceaac837b285206dc7be8072836f31d44ad85a11e26389c74881b71db9058600d828718a655ac0288c6901160c64a84809f1f3e0b7c166807700e6041c69583971b763f1c2458580828704ec276407386f6233c33384ad081a4cba028c01b2ad6022c143805106ea199c0a191f501fa463c09e93d906aa19a47e6849b065a2df403984530886451429a84910e7e05840b38a710b8608842c0867d281606247638b8b1dae3bf47b88f6b1eba3cf4070820882cf006cab5828705963e7ca84414389a2006c143805106ea0d54333918f2ad6022c0a1813710ca03f453885c302ce52140cf832c8287006cab5828700a2463c268834b06ea0d541598143101200ec196414380360a1c1ba8355231e55ac045814317e23192044c63f2445014600d956b01160a1c044805106a6556424fd0eb03e255ea028c089003655ac045828700a20dbc09e812b0f6609c614f805b0cd60b8c8ef82bb2a1101461d4808900a2006cab5808b050e0dec334866706ae09c4163834b069a23a402f830b054218ec7de90ad093221e2138c01b050e0dec33386692ad6022c18c9509012a026c7cf82df119e03f406785c3059a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ca1bec16923e215fc221944086e7116c9f5408786f20df422293eb0ba6380c1bc82ed08b6021a176c37927d614c41ac8f7b07920dcc84b803f072a256c2d082ec86e74fac20b842b103a174c7bd847b06e509f6020827c89170d142dc831b25b246e4928444586f211141be826326621bb41d4c59b0751121e29d859b175d0df69f585d308560df2241c2a72c0511ee15386ba88e70374a97445ba26e174c2dc854326f20d6c3f38e0327ad112e2aa898f144223ba222c445219e002c131868120aa22aa222c44b219e002c1bc859d256e4194222444ba19e002c1bc9249088b3aec2848b41242a32fa221c67b0b4618d221ac6350b4619f21cac3a727b643b41ac83950b72021a216c3592be909ae2118411103a09aa1fbc53b082e51241f6c42b082e125a1f0cd3b221e446c1f484448753438c87c8169280620bc5bb43a3802a04fc02f439da7a237da1cbc35b2b8d0e0629d90f31f323934a24814486fb105c1fb437b9fee4cfc48f43779022210c3dc80250aba1f72140c28117b50dd6175884886e710ac20b8843004a15740e2937e85032f4c1408bb886df07dc0fe8c5f038e070c04d81372c4a04aa140c7890d261e0c3a0828086af2ac498689bc8147028c339435387f6135219cce1500390bb6176801c85eb240408d8a5885df14c46cc8c4f17a50bb669e8deb1b250a8617282a085d312bc63c82e3004a2ed42d8810f0cd50a6682e9084814b0304052428faa1e0114abd4087a7d6174c9ae8f4f0476193c04382ed12dd0a063b1957909420a02146ca67137a45bc48742878ba646ca142c1970b010a0631f90e684fb34a498d80bf05e909c674083b684d74de42ea91cc84c7433c027423ba8da439c17680cd2395085627c84990039082617182a083bf1e440a341b78a5a139a0d7c7d317fd0666323946c831f1cac3758f5e82eb10dc8e9863882d719943cc867c82cf166c87d41618952033a0a8c2e9019d051e12c909c82831ec42798dc0827751c49af41378c9e1934067412b854619d404640fb863616e409d40c78b2a377205bce270dba39c2057c58f1279029e11885230b22173a051c22f04d5023e3338bb280b712bca4f85af0cca19d49074051996a028a018cd05149208c461f401ba10e013a005c00b00a200c41a9800b2752023c00d80a7050e08ec02d9558814f002c01883532752023c00d80a72ab234bc39640a7806247cc1a9800b102a39dc9a0408f9c36029c01883530a8619ac2dc800b2816073c047881f17e5006e005803106a6029c00d80af186602dc6398cfa816f00c41a9898700164ea4053801b0332031c2ec8ee70c8e0bac1748887104219aca6f828d0082183c225856b0aea19f41de895b048a05046e184e71c42208c28980b6815f002c01895590036503473b8cfa814f002c44a8030811f00c4aac828d04fa002c3db85db03bd00c6018800b00a30d441d182af073a4ea40b680fa8063002c02880310a8616e40478137024e063c36f88c4811f006c01880510752463c2a1816117f1014600580510062023c85584ff0b72002c3798e0120f9023e2dc800b23e611349254051801600c42a1805106de4ea49718fa709fd014601885b900160144047924b08963b92047c031001601442dc85432156168422594c50b01014601885b90a86002c88791071a9a43740478e01050e1604465844f00a212f2047c0310b72150c005910f220e437470083e90b02113c053808f042a079c25e40a7801600c42dc8543221e38042c0844f220e43746a68e1b0036029c73b8bf8814f232c1bd83810979023e683837a80a3002c1d18647125a1c748598611096a12dc028406b808a1252005c06b06a6002cab583a3011e17a48f9408f80d6002ca5f828d074655ac1a983c92622156c084839a801701ac1a9800b011e447c45180a7050e3abc63480a123da1cd488e95592af6504c1a58a7105c202bc0db8dbb274e3f2a053c08f00d61cb41a9911f0f66029c40a87c10501029eaac94590256016c23982eb0cee219a047c20900d60d4c005808f050e1ea463495591866029c0a88c53028e40342f1866b0a86216a0a8c0a7210214ec121866b1322261c2f182dd213636ec83e40a7ab460b944c3408f80d60d4c04783a902a20ddc3d99041238e0c6c131408f80360824035800b02ce023cad18175185d023e1a980a702d609f440a9001011d05ae1a9955918a6051c0d7816a82eb082400d800b048a568c67b8cfd19e2262c30c8e671aed059e104806b06a6002c840853b18ea19ac0b380a722ba502c121826303a6556413e82ee82cf0d4c29d866b048a006cad185e102ea059ca0682c51ab234fc6bb817f1315093604b84e4841301ac005828f09ea43547c085a108f507ae0678dbb07a241820c1cf6b1eca1acc38c414f885217d2035c00b00362f74ad18bf8801701ac005814f06a644748f987b30e59053e00d8bf9001601ac018831b096e47ca0a0c42d003a14c44ad85a111d503fe28e913e80d7002c07f8fcd051a09f40a08bb5051e50341a9814f0cd616e4035900d0306178a035c5b9051a0d4c94b806a829f050400580ff1f9a0a3413e835320021b2a0a0c00b01fe3f3413e940d051a0d4c88e8e2b022a0a3c00d87b30d96050207fc0ff00362fe207fc01b029e03fc2ce90ab17b903fe1cb80c7003603fc5ee416186ee) (ReplayFast.packedGroup 6 0x10e414e8e2c82b701940b3801103522ba45dc825102b622aa176c45d0915059e005806502ce1a0450d8c8f2302328a0b3c065002206a40b383590792433414082ed15f62c7c5918a591652161c1188fc082cf019400881a913d6059c58f8b2307ee497a176d4d91156048454d428189c227220b3c8ab02422eda08bd0cd200a1ad2032c00b002206a41288403003a0fec7bb80648107147c7564065822e00440d494d900ca0f241ac88ab04a209d40b390cd0105059e0d482ed1155045e0328011035209442038afd0d02272c0d48b37022e059c5974117867a0d0c35a8a5a81b7441c5ec4083822a514c82a406581060a0400881a904a2101c20183fd003a0bbc0d4825107f622ac08a91071f5609b413983490236045c49d8bd3106620d490283a700ea1a0c699869b01b601921a4c8ab022a441c4f742ef803a00440d488ab022a56ea140c011010606a414081a9138609441fd866f15da1e0c3c5853d2236441c368875d0b0604547f28aee85030a0412842ed822a514ca9c41bd93a62d6c53187b51691059e118851f2029020e0088ae513ce06a412888ab0806045408d8b9528a624ca008c08b0022020c3148cb10147535c00e40838022002c04194d90116028c455811504a20fec0b381bd2302481419e82ed220e14e435a8bb885db2a6c35a8bb6837b28744f589af0d6a0cf497a82ef2591059e08a8a17192a04848838c8a814727f4606918104a222ac60483fb022a441c605408381162bec5918b29139208c43378ae90f1a1c8c1ef86ef067a1ad452c40118016022c0d780110c4a186c314801d00ae028c0b38083037a518c176837917b60d244a286c90c8e5892176d4d715a506f631289bd06f227da041c1af0106535c1894167811606bc314801d0c4a015c0518167037a4a4c6938ab1041a2f3a0dec313145626f4951820d2b61059e95c808329c5028e3128a3f2526332c0418ac706f22f92041d2b90b060bdc63684ec80af022ca6b93c080ab16cc1de8dc08023002c04582511f560fec204840708060ff400e80110cde1e243c086930e1e0e1c02a94d9115609b408a80570146020c0b3910713660de44f740838cde1e34391878b0eba1e2434987830e0a1b44a8392050462430c7fc868b0d121a141e083bf0e061b340de90c101061ba4265903d2af213f42e54167936227b41b78a2a8147536433787830e0a13fc051910706f22ad2051cccb1446221455495070d6a1a1419e92f51d5a4b2429083c12a9d015e02b80a3220e2e6c1bc8a82814730845cc836f1501015e60c8b9d06f22a1202ac66f0f1a1c8c045805500ae13d4051816704620f7c19e86b505da43945a186ef14b90bb617686ef06f9059e4e690e51395028e59790e51675015e12283ab1e4635aa02acb0915fe2c0457e89c5223643942c180a3122900461288403003a3eac1fe840708120fec005808b0aaa155c45581150022015408d94d716f6059c4974055a9ae2782008c11504da536404592950f061e243c686d10eca1c8c2ad856d022e430c7fc80551c5a180c02b84fb213200422b6c9dd220e277a2adca6b16f20de427f455780162b8c57089c115ba08c4268858322362b7a2aacadb13b62da4455811b022a059c49545538f1616446da4539a9b22a7229ac40304a114262c8879289ff2f4c8838bc689f3186c31294ff25722b4a091c5bd096a048a27ac3f721ca2bb2279c26f2222480a1a9c51f06a513b61378d4489c353644d744d18a7254921fbc3f715d512f613780851c8d12ae7ca8b0e851b00fc88341858e0a0614146449fa36e22ac59889210b1e459224dc3a72bed12660108c00872f17741cb40fd8bbe03f2249c5df1b0912462ef8b9280bb14fc02e4483803e1f7223fcdcf1b9511ae005902888b7166c46c44459b02499a221c3ad0de1052e23f814a885f161c91844019c12443a1fbcae9124a2c8c20391b485db0bb459443238646340a1cac58b0b890df652f8a59124a296a1bcc2e52a1e0a3c0f180150032441c1b98667250e43aa1b9cf390cb612e21b7ce172bf10c8e523918119a50bbe1de863f0f0d0bb65a68925166d0a062038aea84eb100c00e426baa36471a11bc58b08021a520d7d22d006904ae17690fc806b04ac01a913a810f17045384035835e111401a842306f204ac8678411103a509c04341af888a00d41bc9311038a218a095c5f7088a433c3968bd906f2111401a90cf04d5021e5ec8b53035d00d6222837904ea257c01a858307ed00d61bc8445010e14c4095827512be10ac20b8281103a076c1bf826307ee15742ab866b0bae1f4c24a80f9037e02547fb91d7049205b4158846b067a455c53883a509d23c9c7128ec11e223a3c7a38035046e0364191855885034c3c170837684eb17dc222812b010e0de413a828117b10bb66dd83cf05564f6a140c44502560de4043827526ba125488a831a84eb0d641e488a30f22425c217809b063207f407995f5049104ae222812b010e0de44af872d17b2105c215881d16a61f4c82d412b810e111400583790e5a2f6457a8ebb04e9021e1bc93eb0ba6021c095842b082e207433584830f7104ae222808727d6174c701837905da4d747a7828112b616845b082ef27d604ac1b7809b1b8e084c823824885034fac1bc84450ba6380c1d383730502160c1be4281a7d60bb41fd82630502)) (q (ReplayFast.packedGroup 6 0x22c02b85e5006e031c05080690c8e1ec4ad696250d820b7c254825b024a04c4012406980d201b405b8f73058a0b1c8f640b7a25a067c891406981420bdc0b984c303b602dc0348298818f00dc00e808b2b4619cc3c191a508125364596403782e6015c0ed845300ea168c01b82f701421de4034c1a70342448a01bc07508a605cc0458057006e12bcad685b522c619cc3c48693011601a406383fb1fbe144c52b8ae51f422bda034c08b095e130ca6c827304da094445587e114ea1f8c1ff81190d0a1a0c39e869b094a01a469c403780ea19cc3c18d97006e44820ddc4cb0aaa14aa01bc45302e6015c1a486730f121a4c045858f006e297459d8aff165a4e949bd925d077a18fc04e86c106ad00de045805704a20fec01b84c303b6536413688ab154e1fc43f7811507fe04643d686830d121a2c342869b0d9a1bd439e806903760b642528d2d1a6234e40e286310c6614aa14cce0b053239922dac1c900b5168e2ce8d888b1f2d0ca6c8abc869319cc1a4878285474a2c151457fa10225fa2b6c5e509f218a4922801c8ab7017442145578a7a129a2aac1c5024a07da253c5bd094d1416254850509bd03c60788076841f04fc9cb420b8f720fd2103c207041e3a4a103c20704163aca078c0f1201114e6067852d268d14ae360863705d6009227ac64b02c1132e098939687fb2e442c78595165d058631b863528ea0582063c45915e5017e1b9805f061a18ec31b850b280d02be06380af178d0df609b8786840b1e2c3ae87890d261e0c3a090c904090d5e1fe885e837b0724371813f1b8e441a0c2d4d914e904ce09b950280af002c02b808b06fa015c04581bd099613d4337904304ce13840c281330cde1e2c3ae88ab0236048408a94d904a20fec5418aa7120a159cb008583003a49ac55a41338f121a4c099418580ae022c26581bd2086099c270866f0f061c14455811529b217940c283572c022af427ecdcf0a7a441caba843a89eb19bca6c90430f061e2413387610d2613844de89b3095e0544ad683fb1f1a26e2265c4f5037a022c02b84cb2b462e6c455866f0f161d7408d8121022a094449d83fb178a58042b3801d0b0649ac5e944cb89962f6a27ac08b00ae568c4f741bd80ae022c27a81bd2b462d0c337878d0e463eac13384e115fe29743778231167513ee1b08a96826704cc0a8c4af1fbe468c28980eb0cba18fc8ea90a10c7216f40a841bd89ea19bc3c687230f121a4c02b808b138a27344eb84af029656b44d581bd1f4214ac22c44f58116015c4e18aed0cde1e2c3ae825107f62bbc572959d1fbe08c4575851310a91386172957b013e0264248881110d654d46798137095218e2265c33f00ad127e43b84de89170cf435a845d84ce410a21cd57b022e027c40844098ce61e0c8d28aa687fb0bac43543f7a34a00721c3c04f06fb18a400e837d29ae0dba1bed5a3009d0dbe30d862519e90d4e840801c8693448457682f584de29da176c09f083a468a0a5c4af1e721b9c332814a80af1794005805705da00441338fab0c52028c04542ed8022099c7d586290c4a41346d1801d149a33648c0859529ca36ac29d82590d9233d202bc16700ae49ea120d33508d5088602390390289059ea668011801604bc0d78011195204bc0d78011164a059c50c8c9f230232341768c9682cf06bc008812f02ce022c65583491fa9059e09781af0022303c50c8c9f28c6022c8c08c8d046222ac08a8bbd06f20dbc550412f801600440d7812f02ce013c11088ab022a0bd408d8ced0482266217ac011035e2912110c68102cf04bc17a8011035e059c1bc89f304422fb413c83498c56028a191c64705df4d8c00e422186f200440d788ab02362f54110893e82cf059c00881af06460bbc1a48ac128c624241a98acf0c56187c00e94d715950d4e455811504822ada177c323002206bc479823106a6340c315861f05de00721a9c8ab022a09046714349810a4c2408a811b06de0d24315861f0dde007438d82ef266e1d041a9436fa0b21bbc1a4c99b048233ba191c011035e26dc1a488ab06460454479824114610d260d78011148e0c4c31585d90c8e4d8c5094323a0b21bbc52342f582ce04bc00881af2b9a0bd4530832329fe2d542ec86470c564d8c58a4323a0b21bbc5aa42f5835e00441bc8af0825f04bc00881af04fb4a9c340412f835e0044097827d064618ac30f801d05de535c66742efa9ae33fa13ecb472b9a4bbc5aa88d12a4904be09781af0022059c13e88ab064604843898ead067a0d0c5e486b5155509f65a395cd25de13445aa412f835e004413e8a39144a161c3388783040228c4097879f0a8616e42ce92af06263672140c359022d09f600881af236e052413e81a90756354a13ec1af0022127a0b3c00b035e004461d8167035e004413e8379173d08861bc859b0a76443c88d8fb91f3204a4110884684fb06bc008827d1606059c1408f750c0a06d470d8c268503166c08a910f184d09f60d780111606280c4a894631861059e00581af0022280c60d8b03024255048b3415b84fa1252032c2af0bc50046005816700ca00441a4815b0352094445583fb022a441c64c415b802206a4032834929b2056c1ac816706f20a0445582f507920bba1a4c15b00ca059c00881a915f62724591823120b21a041bc8f1685df3b9c87c873b1546) (ReplayFast.packedGroup 6 0x448c081828b0ff503d69e680f5034e028414594270dbe1254092927c834f10542ea913c81eb028411f80f520de13040d39143284e1b7c5da81c725164fec0fd86792b4e092408290a52335069e11f80f509ae44ea07ad3dd01ea4f7406a841b0a6d02ee6228bf50cc2293c27680bb19b6342c0058b5d0d22348498692110e160cf436b96230102487205dccf700162d742768c450cc2293c5fa86970176160c887911b022a342c7ba90a9036a1d5418340bb8d2e13b45fa8661034e02ec96683791a41069e691869719661984622800b16ba293c88781151a163dd485482310a3e06d46ba8d99202222ea05dc6610d2e32cc6918a4f188a069c1de80bb1a15069e2768bf51a461a5c659800b0cc2293c6228891004600849958c810a3a342c29882311b0e35cc0d382448d2f13b45fa814b1a4113b60058b5d15aa19842768691188a198452783690e0a1c6c34b82311a151a5e62286ef1a4513b656a8c4509da0d0c69144ed80162d743548661149e2b54659808519ee348429e86971a8e352416084ed219e345a354cc450cc2293c5fa8cf71a4212bc29e85b11a1606d40e782310d520f7c04092848cc31f745fa87630e5a33dc6d781c910122b543308d171a4609bc40c83bd037a491c6de94711b8e35ea3b1cbf51a4233dc38fc1c90ea919866908d231a162fd46228f7b0ba62b541a1871f20da51b4250863f0fc232cc28f86610ee61df438287410e461d8c1eb83fb077a17d47f5826706ce2d7238fc2d500162d746918bf51ef62b5462285d30f0e1c2438f86ef045233dca3583688f0f1bec3c3481986ca311456a93bd20cd205604a94f718bd06ce29681b30591202669087e197ea16d467b47dd80162d72325c53b0c9615ea309c6ef14c1140e28186128227199433381128fa72c045a6834314bd1f063088b5689a31654268424b8a26092a23bc0172979119e005868088bf11dc3e0846708be376a3e0cf0708f2376206ec0d901ba3a6a3dbc025103a4eea3d7c13f0f711eb68738fbd247d0dee1bd8b1c8f3f0f24988930f10e607143d4879f05d60b8439647a988524fac9a6479f8fa64d5442f428f8ba63dec17293eb054231e414744619b4a395c2308e5a8f330a5c141802488ef11dc6ef47958cce50bca16425784ae56a2117ce99045e24c461a406b809601aa0bec1a91f5505ee0bd817d1bbd115e22b801c8f2743ac3338f388f0f23c47ce457f8ba6421c9e68863219e10442ce841b02c602a4061857e8ef7052c2e982e522e2124440890eb2a6a3e9433547798cb20ba620a82e88ea3583418c43af875e0d8a39fc3af0d0d1cf616f83168d9b07f436681fa8e6700545b7472b9e06376a389c23f245d1c0e381851b0a3a2b1a381ca4b15491bce5439385158100d6acd80348de342c401a46ed9d1600d2375d4f112211ba608983f48dc70ad418a46dfa84e009414b87fa8dbb388c7978f0f1eaa1dbc75f46cf8b0e1342366c2132b4d0ba62e9917105d10f961ae83e48d971a3423e92a905a51b2684390cf226e10448c545db8a86176a362d2d12876437a361c4af2969176e2e985da886b18fc21a86bb8ba6483a359cb0304662482356c5f10be6012c5d846a5882a10a440e469d8b063f92348ccdb0242293a345cab3024226fa344cdd30a611a162ef81c5053e2a5c04d957a8d0726fc08d89108cb7304456c465586ba511a329c16f043255a225fd1c7097d19362cc885305b112b609f8dc70ac90a3609f828c83af0d6c153825922be075a06bc13f01ad0fe62ec844d095a104c1fc45cd880a1732325c16d169518f602e8843084e04fc2b3461196c618645ae460f8a3a4492302c3592199082610485e68bd3177caee45db895e18322e6c01d0b974b1c313924e841308243b345bd92ba34443528c868b47457c694458f86b20f24866457f9f7a3ecc7f8456d8b7a033a1bdc37b0b2a4cea2aac4af1fbe468c68c80170d4d13e6023829a894b0d6c92d447b86b211ea206c35905f1102617182a287cb151caef436f8a8a0092104c751258d04d64748b0710c1017e09a93172b964b3c210840f0cca15043dc805f04110d2604d83a285db124420984ad061a1392037c09b051201bc210813f00990b66845886c858f00540e3812526bd06ee0dd9475095208f2161c43310324e5a11cc09d236106ce04e91ae834b1784104405b85c61cd201bc2c30bca015c045800b006e18a400e862500b6160c0d281b312fd016e02b82c30142022c00580370c52007430d84c300b60eac16384af23464f7424684811ed23db411c86ad07c90b1e045800b006e0b1c1b7405b80ae0b0c050808b001600dc314801d05b20bb48d1840d00b6387c17442d9801600dc314801d248a0dba161c00b006e18a400e8625058615fc16c4323895a009216cc08b0bca002c01b84f9058f176431483228587179402b800b006e18a400e8625271a06cc005856d006d069602e84190e2a5584063813f0e6a0b8c3dc41a19b8e10ca063c27b05123fd454b40b78c8e05042b7877a806f00dc1d58d8a80d3067c0d29122806f05cc261808b00ae179401b858300d2028406380b7026a4e3464240b78116568c05b40c785ee588cabd82c105860a6205bc0570142022c7d582672af602845e2925d17a501a602b8ff7006e022cad1806929b257a2034caa70b0e2ad201bc0571fee))) (q (q (ReplayFast.packedGroup 6 0x4140b9935280e7068c2e98b3b00be16d40d78b3b00be36bc0e4813b1fba51c403943bf8c9a2d1c2bb8b01006e2c8c5708a5f0bf220344078b4d0fa618949d28ead22820efc1e085150a4219122bbc681055e017c323861707920d642bb92508cdb0204273464d8d02191c3268e0f2665193634087b105aa297c3268267035e320c59d464d969a2c047ce92f10cdd15fe32386c08a9b3f7c07591a28a0f14ec32644ffa9961316a8d87b2855b208c1474125989627ec0058cfd17f634945b1814b07be049438d802906f1017e0058aef0f4215fc02f8bdf17ce022ca9390ce80bf017c2628be680bf15fc5f2800b15de1e84336854d110a4b045ef8be70c4a015c01b84ff25720fec53c922708b2017c8ba826717a62f841d581150a7a0ab4283881527f6033a27fc57f00162bbc8ba811509fd22163d0808b17cd15fe5f1866d0afe22149608bde910b2f9c5f285830afe002c577862510ef4bac455457f97ce19b405784c50afe2f7a262cbe50f420c043128037098a2eea3d0cbe703521e840058aef10ee0454180917b127a514c33648778cda04549d847a1801622ac577466d8cda1e845f38e9d0016368c57747a184ce1e848678be28cdb2f9c43b87a1175a002c577888517c2188c33687830e0a4a6c96a86ec910b002c5138aee90ef2f9c2c187a1175a165c49e90bb0a7606bcab1855f025220823d0cbdf17ce1e84442893d10ee3a7422dc45b2be121de0058aef17ce45d40058bdf15de21dc5f38bad0c52221449e889513e204540909563060122565488115173a53643398a790f1a1c8c9148c7c910b002c5ef8be7175a18a443b8aef0b2e2e74a6c867314f21e0c3c687050e463eac133888525aa31f2442d45513e121de5f38bad17762f7c3d1c4030c5209423d0cbad0c5200dc29a8bba8ef307bc86c44ab8c460072225c1370f450ff687781ae86f7107c00d42878016410c102423b916e08ea102c205124e130c48a89291196248444284ab122e490c44a878d0e460a1c79183de850f081449389151252130c4658921110a12ac44a82870346246c48b92430f061d34459834327d623ec3bc844a850f08144658921084a21da102c20511962482102c9271252230c1fe8919123e147c0d787a1050e076c1bd8917118a19cc76c88b304092316027861f0ba623122d6c53d0b5a441c966926c9187230c143444b87f6112a465c681123a249c46595a31231232e49488cb1246116496f83fb080e245c7bb891a919724a43128915123e147c0d189131d5a08341a188fa864310444434287835e0a2c143801b1232238c0d792a9064223ea143c1af0bde0a1c315804f0c3e245c462d4d512450a1e1fd891f050e246c1fe8694850f24640d788c311c60a1c48b859124861e2c3ae911312290a1e8098371050e1a02461c37b0ee2245a1bdc37b0f121a4c461437b88a60dec92148c39232147431581af0cc62454459c343051623ea44ac9170956490c3c48693112a18fc34086bb1239225607a88fb0c564dec48a44ab8b06559425548859232106c43bd0870d0116364c58cc30b1a31aa432d40f0be509c61ac827090c325cca5b88f890b70104021955890ab15c4853483f80ba414a41cc0f5098108d611a94670b9d206607a854a90130a2c147474fabc606ba28dcb430d02111628d8809035e099c2228b3716524bfc57b882314ce20e483682d504aa20fc5da93bf13ae021418286f90f0a1d3c33688190a9d20fe53388090a3606bc1338b290096011c021801b220219b44eb8783010a461241cc51b101206bc14884b70a362bdc2e9883390224de2411c5d31e720a0c14b9511096e009240cc3fb0035146e5a6851b16aa1a042228b372782249459495a31685146e5aa851b009e535c93d451b888a2cdc2c38b550ce61e0c3a692c70d02111459b8b55124a2ca401b8f7f0039111640c84450022099c28d88231f562d52411c819088a0044145844513ae20645948a67010a00449548d4f0a372064222801113ae2d3459481a900ae2d5400d841f163614c428d828b14ce465497c444595ee11143968b430a7a438433c81bc888b11145aa88190a95111640c8b29169a2c247fb89270466165422286730f161d749e785c9003a16cc7bb8d4d07f611645ad44458bca49ec22294fe9043105c8c5481f8e2e0f0a40ccb431013568c34047fb8082040c0f881448f8353fc3e047e181360c523eec267207d0c060058b2f199a0c045548cc9178e083466387dd198a0a3c1338ccb086b187c8214301983210d4666808b00162cbc66583430fc20c0402c8cc48fc318fc32391410c3e331a180c435199a022ca3682d519761aec0d78267060110d666681a9178e0d6466483c900162cbc66594d9068633142e9866b197610d48a047dd999633245e38cbb0ebe2aa42c78ccd0e3e015a3c3cef11ba91df67518de302f23b82089c21f0226009219ac3b1066911d623a801c8e630fa43988fbc8ec7581411d46df80160512354c6a929e62672354c61b19a11a860058148825f130c09742fda38a07c417e83c523864c6a34bd6112c4d02f605e80bf102220741e94691aa46410a330c04f2085152e14581ae89db071c2a5949e898316d4396440986320c4404d8408860f099c13141a79cf63a0c73e8db31d0a11e4350412599c2312c5b18a552422344207ac0f51b72) (ReplayFast.packedGroup 6 0x16642c1837f21d619dc33c88bb242651347de909502ea31d41868089020e0074753847102ba1ae435180d1045e05e432b40d19c86377c264876c805700445ee4027a9de39fa009c35d02da151c0158013257a19e4a2240138016009c0158013029210640088062804f00ac0b680d128f212142a392bd0026040c1fd800b0292106420f816d002a007c1b7854720ee09140698225002243d405d833d14e219ec06e838f024e009c3c385fb10ed049e4ce88610dd61bfc48840dd9dc237ec37540d38022386c8ee8bdc81a300ac00985990d41018e61b877e8057004c00581490aba0d740058149070205b415783a11dce040c1e4802a80c329bc00e402b9c362f62013c83d02f60602009c01f004229940158f4f0e6601840098173020605b407c837f245a0e9c24c8ea31d96066c0cf81591dc2378c35e80d903fe3c7c34f802720c6391423c8fc91e39018600a801f0acd00ae1ae936b005644bc0b6801f002a2e9c015859d28f212142a391191cf2004c0108a65024e05cc08a83fb292e54dc15b82bd09360aac17b84c3044a1f4414c81a90f821b94a75402b8b3a0e9c0154013874e099c009802b86ba05b41cd8655004200544f4801f28f2050c2868061044a06c406780f305a5004e1ae816d0736007c0108a6502e6040c2a380f906fe1674a8e819b033e3d3c261802b1b8a375c6e881590d721a8c0698da71f92136c2d88679002500ae261810302da03e41bf802b01ba034403186990d361adc35181591d2e3a4c0698e3081bb099c1ae816d073643d42f2810301f20dfc7e492e106160bdc2398679049e081c06e40139c16004c0d48ce881bb00ac13b86e10d1e1adc34d815501ba018a239c37f1e763b346f784731d51159e35285ef1761108e2dc800b259a47040a985ac820f0dfc36e85bd0352041c7628f351c521dbc7ab4411a95a0c52057c4110bee09fc05741078ce61e2c3ae85c90f4102be00584110ee2041ca2980af0be1041e2118047020e159c2ce86792569159e3b88411001602bc9f09138884710447bb85670846104400580af8ba6099c89d8681015e1cb412281490d9253bc8518d508d9306a482b88aa815f2fe40578da28acf108c33381692889108e2f884118d92159c3d78423082220743f3816d0a8e0e8495e82ab1b751ebe00f88628d93106c20886c9018212ec18d886327c217bc0d78cfa8acf108c208881d0792159c9f08bb12862282c36490168acf0f2420d85d30bde06bc5fc44478ace157c8ef87ae86df111ca3c836f0af9233e7f08f9924da15820c0cdcd03023a7a466c5d90f9214ec8798ee71f3211dc9e8881106c51dae085876a9197007c00a8fe7110d231608095dd27a1230e31f86368e2b1c54a5848b79a4e539ca7546a98d5226844cb88b38c4a02ea442c53b2b491e1e3c38e9490ef378478a8ea083d307a447088ff0462241a0f4c1e912a626b23c2c04b08d51de6960808a8e2b007c81187328c8b0714248829f10d619dc31b43ab8ef207bc7e9428780160eaa044c94700160814143893f0c8a536447e878504ce1c54044893710ee19cc3c18885258a24e2442c64500be14241289521003921de2c18877015d022632291ed0e6a31a44a2833d065624cc6dd808900be02bc2c88352811319cc2ac8789077a1a4c044867c8e2b1e14133871500211e167d586458c4a25122edc1a90cdd0a1e4a3800b040a1e14143805f0c8a24e48c088e501ea022c2ed893a8c8b10943228884850f251c143804f0ba62514027862b0c3e0074a6a8940850f251c0d78267050d1e164a3800b040a06a449d8715035e099c4558da3022a160c88780ae8e2b24ecad18942860f3fa43c28367060e19ba1f0c53d0e2a0f82307c6270806183a44ad43710851e9e2c587a6910b10942b384658b3211923aac2672625130629e916b21c2072426083e926ee1d549bf44c1a20613023bcc2130ef10ebe08783ae87f314ec1fc4653842e194a2f4c5d90bd111ee2f0847a896314f425845938b264f3a01ad22d006912961d384a4901f146c5b1473f843a1cfa324c6492ab50a1614285a082570e9c095418388a6060a406c4531b3d04f62e9813c8fa715144b34111abfe0442258c02109611b6e08d92e68c9b0b547ce464580362d6231cc267022a48b43764521822a56aa1dfc5d31e723dec44f877b2a210e561ca830080e71a0402f83bf1692083403944cf8a7a155c988930f251e073c0e682dd1116033a1dfc3bf0a422d3a1dfcb4d00be0efc58980730c8a2d1c2678b230d0201cc0a58b3a899f14742018e3728fe1d9c3b0863f0e8e1dcc340866305ca0cf431c962309420204267464580e64f34340461781ea1dea1dfc073169e0efc5a386172b822c8a30bc0730986152a1dfc07300be2d3c22c9295209a0fec3c182670ec20efc591917f0aef3ddc18043bf89c21a02039cb4f0d0201cc2bb8b47077e2d2430d8b4d08b241343e983fb04ce3ab459d84f7002115de34083bf169215dc5a687d30c3e19bc3c486930cbe18fc35d8b3a8aef01cc4e78a5f164606bc95480851a9e0efc5a485218c3e2d3228ac61f037b19bc3c187890dee1a4c06fcf9d01be4dea039cb4d03b60efc5a48a5f101a203c30f866f0f121e343498723034601cc5a38b0100be0f6c9bd93a51f421bbc32083bd0452080c0708b3b23d61b6c0e49389037a)) (q (ReplayFast.packedGroup 6 0x34c06dc0d50a620852069c0470056034c05084be81a705b4064802b0a760c5c18c829525b21034170929c80cf04fc0b7816d0192011c015853b20b6019c76d85ab11764a748e280d1a2be0c5a064c28b019205b41f685f68193011c8d9848f01a20a2c06485d70a7645a42f2802b05ee034c87f86ed01b610ac1f680ef07ca039c1c78335043a43d469495a7038a14c42de810706660222083c1a71d36376c0bb89a681cf011c29d91692366123c068828b01a6036c1f6842b01de1bb40158795056249fc67d40db808e14ec8b4828b01a61bb4015910719f5034e02391b3091e20bc14580c9241617da068c1690b3620ba064c48f2866011c29d9169236617541458497093205b41d480ef005617dc37890b10aba16f42988e89134d0296009814480d7005c2d1404780d63ddc0359177008e034c09f835b06ba029405f8077019a01ac4368359005614dc1648bd916ca2132052c0a5008e034c09f835b06ba009406480d106b200aca5693c5008e00ac069813f06b20d6c1ae8025160e2f62068c35905820ad4187834b069a07e4583873f04360e7a064c0d3008e04fc1ad835d004a03241a5834d160e0342064c0c923ae0c62064c2cd07160b4a023c0d306a20d741ad8359005605141b880470191034e03583590056036a035c35d00d60d6c423843f01a300ac8f1406b86b60d64015806a819300445fc40a586b60d6401580a500d60294064859b01a204fc12240d1814a03242cd8464808f14ec04f9575008e1252064c53b1f31029640e835b16be02941ac802b048a034407381f301a603240b78217295a1b8c1cf40e786b62d7c12280a506b200ac29d8dcf04a6044432980e701a70924ad380bf082103461ad8b5f048a0d64015853b01a102961ae835b06b200ac29d802516be029412280d1892a0bc47ff83ab04a60442052c38d06b60d64015853b16be091405280d11b9e094c2c081110582086407383150d7e0922068c35b16be0914283835d01a2104c1f6855d044503461ac835b16be09140f983890cce00ac29d91ef0abe15bc16090af062902961ad8b5f048a141c162838d06ba14ec42383ef0b0241cc426402b801602941ad835d01a200ac09380d3108e00941f784b321f2051428381071f9e05663c78214820f029429d80d300560d6c1ae802507de12dc083800b01a243e40a281f9024e141c42384b3012a14cc8eb884c81a702941ad835d01a200ac29d802502b215741f385790cce034a0acc0a506b62d7c01580a506b60d74333802523de1134997800b01a204541ac853b23b2160c2b790dd0cb231d45ee86730f061c141b48aec824f0c8c01291c11c9a104c06a402b81a2012402380410056420427284e709521d42015c0a506b203440248047027e00ac7bb83850f390346052835d06b60d64333853b01a20064aba80dd024e056412e910f220e4b34457856f062e22ec8aa94650cf90566052835901a2037429d957502b2012c0154159824e0294333853b01a255d47de86350a1e006499b871d08a1049e0688289024d055631b95e10c75049e068853b2aea02941ac80dd00222f74052835901a2037488794c52341037604d83a3259a205439e88e881a302941ae835b0cce14ec06880252466211c1f3863b21f20b7c06e881510ba041c088d34b27a64c92083c35d06b2559c9e981d881bb02941ad835d01a2009491983e721f2199c423863501ba373c1ac8011096209146358063020e03bc22f4107a4ea3832077d1d701de01da068c0a506b6199c78c80d101bb103c99b40d18a761594052866706b60d7442380d101a719d431a40d1814a0d6c1ae802505da034445d835901a60e3417d40d3814a0d6c1ae80250a76094c2c040d1814a0d741ad853b004a034410f93d307ce1592068c0a506b60d741ac81d103b216e415140a58b1e034c06e859901a202948d985df0bc23b9c29d8565009604f4ad180eb02220f9401240eb8a76159405091230e4a06fc82295a708de138a069c0dd0b32034405291b30bbe174c773853b01a60fd41f292330862163cad18111224647b40df95a681a7037406880a523663b9c29d85650a7655d42cc80452af61cf418b863301d614c406940eb902a21741d140d38ba60914008806301a5037605290f281a731d406e40d1814a46cc0b4859b28a617a2052d1b30bbe174c2f08ee70016029406880d30b32166ca8e80e58bbe17840128047008204fc18b82450c66139400880630ba60d3463a868901bb16f478840d3a36617842ef80a5004a14ec2d440d18a7629941fa813f01f1029629d812d0026157c2cc80d10cf246cc2ef8ee7242602940ba40d180163b9c8d9812d02da1e5406940a5802a46cc2ef864b24263b9c2cc8451018206e409680130bc229947e990950c660294272816d0c5e174c33e801d0c5a034416080110b7a018c39540a5825a004c00a91b30bbe3b9c06e864b24261664228944d01490376096801301ba039407590930b3215bc42640dd861604b400991b30c660b7c773800b0a764c6c2af84df0a06034e29d859b01f205b43339445062218bc06980dc81f33934573903702890376333855d210e166c2cc8c75003a19f40c185710742511415f82ab063208540758dba81a715bc33e40d18016034402390f481a30e3c2cd814521ea1c0408180f90b3639342ae82f7048a) (q (ReplayFast.packedGroup 6 0xdf41f48fbd012a00ca068c0c9003e14ec342866a8193007c172820d008e004c1bc80c90b360a1c068853101aa03643d99535251205d40e9801d18ea52c438c40d98a76096400f866706c20dc479c889f0ac90356009801f0192166c023820d01a2034c17290eb0f260ee47de844320f9034e172923b21d60ee41b083cd02e103462cd8e010485032629d801f06f209640648e1b0fd60c6a064c01f05ca011c29d85610abe261c01c92d70cce0fa479c401f8026022c00f40878512004200fc0130a76007c7fb8cfb01f6436c93782f104b2054a022c5c3010d007e064859b17f2007c8118044803f166c0238017003e008c1af90f31dfe31ec1ee40c980260322023c013008e494c00580470b324204009853b01a2034c02b808b0ac2141c096962500d619d483d871f02e213fa069c0d10176002c023859901a62d1457c90db0b721002069cf770842103c1fd85990a7603541b487090e0a1d5c38d85eb1f1a099c6258bfb1a4a204408b40d1808e3ddc20f800b0842103c2cc9081002614ec0688b57187e26746828bef01aa3fec1de889119e1034606880d31a0633fc30f88ab01ab04542b040d3850e36242ca86a91156045462040d1840a01cc40787c10d66134459240c9848a0a1c0318d6a808f011c7bb408f811633ea035c02300cb17840324047808e103c29d93351fee42042dd82e304f634a2033c31506320954012406585c60552023c047081e14ec99a8065133e3fdc2cc83e117b1019620785ba808f011c20f853b04b201d42078ff70b32004c54b8a6502c641dc0d588cb2b19011e7fb908100221664022d5d919f500b60b180248027004c0158047019201147bb85990a7609640ef907702da229a009c013008a0324023802b0a76077c0338047008a00b406382c5213621340338047008a031c8e380d50a6100b6033801300ca01140648047005614ec8d98259028e077c94e83f30aca03540168fcf047e0562016c067008a032429d92cb008e019412c802b0026077c8d9929d10da051c1f9870100d631d4016406ba3ae14bc15c81f9073221541e4940880cf004c03280450192011c015853b2366077c005959f0ac900b677e8e0b1ed63dbc0168f648027011414482af0a76011c818804504b246cc06880d301b2019c009806b089e1704909406b808e05b41d08065048a011429d810320620964022802b08460f3c93c809903d5019e02391b3008a14ec12c903101a2034c157816d0742195406c80c900561594047806b00ce0c6c59382c10629019e10e806681b305b403280470a7604b42ad84831ffa03aa069c04718f5034629d80472062011406484310aca2b9c29d8047206200ac081896126222f62033d30f03a9019602382d100ca43e429d955126d50196871908d21f10116032806705a20112033c06700ca166c7fb8169008e14ec87d81391a521f4c8af8a64808b019c03290e321f214342cd81690192011c29d905f29620f9c532802528065544022803f0e760c6419781aa80cf01942cd81690a7642048bb8561084e039a032c02b0a76019484085992762019c09688531eee103c01295d922be473a033c0652762166429d855f1f32034a032c0652466019c0238065005614ec0688311063201148af879b055e01aa068c53b00ca1584068806706160e5c0648b27008a03a402380650a7646cc818879b086205b41f284dd0142036c08380d9022615bc838861481b3011c8d990dd0c160364adc83a0820f170428840db8c0e18248fe858081a314ec032856100ce011c0158317065646cc818954b01a24c441e48b1902d649440b6816f2372222c32840d18656552c1f880d1055e036630a857301b10346303860900d6397c3289311063620540e9406b82da0f9419a83a080cf0074033853b00ca373c01580c9008e46cc2f1915f0e6a1c040358e3308a2032c0e983bb17b101ae03380650a76373c01580c9008e46cc2f1915f0e6a091403380652466373c29d957501de448c035802b214501ae0648047005614ec22f91b31f9203442f140678192011c01591b3031648cc032c0c9008e00ac29d806700ca005c00c80410632125496c85e300d6554406cc44f07420d341e2406b80ca005c0158041092a0c6418b82dd00760124033907d078e1eec10a40658192011c015853b23660364035900f00c901ae06c804700ce03bc07383a101b6041c02391b3005603242f1844f004a04b4081811100d60072088c501059901ae015853b08d215bc8ac84df079201aa083c0db00ce011c1d091b301b203bc07380c906fe14ec17b85dd22be114421b91d3212a0c5c06080cb09d2137c7ff82fd003a31d42388ed10222041c4b183a51f0904466fa818f1bd9041e2368f271e223cc41938f9681b7019c02383a10cf241f206cc04700ce03bc8d983f3238e039c00580db1c9900b606c802c81cf011c29d855d0afa15ec1f39403002714ec8d982f9126a004a033c0c9008e14ec0b6806700921e44218802522be1cd4069c00b0149019e033816d005614ec069806b0abe531445f86de80d701ac0ad40d3808e46cc033816d019200ac069909108ee0514acf8041062e00ac29d855f0ae248f445d83352585034e02391b302da0324015853b0726412413883b5223621548af8573238e4a7430a84cf28c9019e29d855f027e15cc2b880ef00ce) (ReplayFast.packedGroup 6 0x49e7bd8828823f041c045805710521c7c427411380161f7a088c00b100d042e41682ad10e9041e42c88df020e1f6c03c807d02221ff418186fd0dae042a088c8db1152237c03f807902221b543a28845029621f486288bc8223216408387db0217430c45e4107915221140838873104d041e08387fd11b6211438f88a8820f211417b872d020e16d4454410791520bdc396837f00f601fc03e81c91ac6357c6b084b50c6251d41758287047a0b1cac7808c82073d6477c83d51e9103ee26c911681f343ac172836107720f3422540ef80162002072c0e7005a03bc03280d501ca1e8c54a40e581ca03be032805701ce00dc0778a7301f216cc7a08a9c81f3019401b80ef01aa2a3c54f85910e064cf2077c02d01cd03ae33285410a7a14fc035837306920092073c03701ce0c0406a8c51003a18a43d340e781aa007421780e501aa00dc6268629192214c42918d9a81cb0394314850881cb035400e40dd80162bf206dc40905be02542df856c81b3102416b82a281ab00dc045805729ae035402380db060203742038ca1209a099c06c8c9481bb1164684862504a1036e04580d5008e535c06d805701ba1794492861b0c4a09e486d8cf481bb022c01b80570bca22dc7d5866f04ce1e2434980dd1982436c5e740dd810655e419e863f06321ad41889625013602545e282df0269036e01b80570016036c57490db1641036e06a808b29ae00dc02b80db16ea413413380d916e5036e01b805701b62e5c86d8c0a81b7179404594d7006e03547ea866f0f1a1c8c3c5875d0f021c3c02387830e0a015c821836904a2099c06c8c8910e209b4139845322f6161c08c823507fe25a40ab867f0b3a01d469e40d98b7241ec2db8a710811035606a8065006e015c54e90db14e5035604594d701aa019402b80d901b62ab4492862515a5036e7fb859912160a1c2ca8d8881b3015c30d8459124a0fec7bb8a7521b62a9a06ac03700ca2a7c561845907f6101c2bb40d381ae36bc0e4837510220eea064c4c1220d01962f2808700ca09bca6c804f0c5200746d185870192535c45b40c9810e01941378da30b2a53640d485e50c52007402b86251fee499c6d5406580160194312880e818f19749cd85c6817b137c273809d0645019604380bd0ce61e0c03287890d261bdc005825107f6031c5768aff01922c8401b930f101e0b547d083030a2619b2064c6730f1a1c8c3c1800b0e52128c596801d262e08149ca880e818f002c05e868104a20fec339878300ca568c0638ae515f636bc39484a315fa007429e910701ae04b46d440c7810e02f433987890d26019400586812b461e34391851b274a3e8437783bd0a3e08a41198ae923d608146d7813106ad019604380bd0ce61e2c3ae87890d26002c03282f700ae2734128817d07f6099c3408067002102f6043800b00ca0bdc2f285870b22165400e8205017a272c840853b0482004205ec00b010e165410285871fee2bac86d8b2c810f002c03994d9257e013c312862901463422032c1db00ae06a4a6c806504ce004400580730352416434095a3101e1ed457f4067a6e2203c33281510aa901960ed817d00ad01864a3811f17a1016e50f8c1504623292022c3e725ad00ce050868923f500b60238013003e00cc064802d1fee011402d940b00c21b3406e80a1061604f43d8824302a9018602d802d1fee007c00980330192002c29d813f025a1fec0128ae705c60c5a02dc02d003e004c01980c90a7612b470d8061025a0094573805b00c901867fb800b00cd01160168ff7003e004c01980c9001614ec0228061095a386c0358025025a019e63193252696316c6e084ff0cf9018600f802d1fee004c01980c9001614ec03380610ac9019e09f812d0ff6019a030c045005a007c00980330192002c02380dd027a355c8d9810f06c61e641718310808b00b47fb801f002600cc064853b2b4647b493780a104b2031c42180250aba07ec08780eb0cd500b6009801f0066032404380450c8e3b9cb128025020a48cc00f80451dce021c00980470066032401685d90c8e5894012876b021e386ca69800b216604140698fbd119a15bc6e080bd0b060914143842509b60c640ee8267229636dc1028061244e23e2069c0250b3603642434045803e004c01980c90a760d1402291772ac6036c5324045805a004c0238287030e0392016c0130066007c00580470a76034c06a834501b600b407391b3008a0d8a073c5d301cb31d40684045803e011c8d98e03021601146d8402d8a76007c069803301aa0d1406d808700260324023859b2ac6231401640db84b20692016c0c900160d8c01685e90cd5035606980870026007c01980c9008e191c3d890b30bb2589418480250ed64f4406a859b01b34704398870c81ab0a1c12280ef1b6e0222069c013008e007c01980c901a6021c005853b22ee52ec2b240d38ba617642f08c75090e034614382451dfa018c02b88f2810f00cc00f800b008e004c29d8017002a0d8c3358ee7010e55d421391c101ca03e2043c01f002600cc0058017002a0d8c7738345010e2f72064c00b098900ce00f82e5041a011c009853b0066568c270849104b24b2c43581752382212433c80d320f900ce00f82e50e72007c06490db00d6011c298820d1ef631d40098ff7050e002c17b81c101a2199c1d783731e72))))) (q (q (q (ReplayFast.packedGroup 6 0xacabd828f00520004083804100221c7c04d806b0cde19c42c1820d18ea0b6445b404189c20562015c00704ce00a4006802d1061001e382800702ba00b40064007801a00a4015817b000d00ae38283671015001e0148159001a010400385d3052e0a0c01582a30cea51b4873808d061a169c9e881fa800f000438281070bb6001a020c029001a1c140ac858f1046001a015c1590ba604d2014c029001a1d040ac8107002205b40a98170805300a4006815909c204c441a4029801a0564083828f27d606bc1748834801b1bdc005800d001600a40ac826700561fb4403826f219e2222015c159020e099c015874f04c60004afd801c8057002c01487410dee04440a980410fe500a6005802900021bdc083802b00821fe492a87f2808303bc03c807d0606206c13788c680571bdc00640298dee056408385d307fa099c005800d824e1c140b74007820e03940a340018016001c00086f701de01e403e87df0606206a003c02d0215000608586f702b2041c03c807d0002001c3f18f4d106e174c09e83fc800f001c000810b02b23684133800d106e10949f5400d8216001c0ac8107005600da003c70506ce0004085882d000e1f8c083874102b201fc03c8267002203ac88692f3020d001e37b8159020e01e403e8f4d024e20dc13385d307f90006382929b001a0004089810702161bdc03c807d035e00440038159220e07246d7813f025a204470c8024801b000408981070e821bdc03f807900fa0fec01481af001a3d3426987e8801b1d0403f807909a621d2000c70525360002004c4a90a0a18d2000c10b02b2044c000842727d6002425786f700f201f40034009884e1bdc03c807d09ca01048838007913a3d343f840018e0a042c0a581590002008c010820a8003044c08587050dee05641b481151d1600043dc847b01de041c03c807d006e05da000c10b0e0a0da408a8e8b0296044c36881590ac2159400082eb004a002426d800d000e11fc0cb83e5050d001e0ac82eb004a136c077810700fe47241d881c50a4a001c0d48f531ef20f54786400d81de01ec03f8ed323920ec40e28525020500260ac8705029601fc03c80091cc218cc8d9400982b20bac012870506d204542b0814b001211fc71c81970c663e44143400982b20bac0128705020e052c368807f00f2071400381a90cd618cc736400781de041c01b87cf218622b2000c10b0e0a0da408a85650832044c0ac80011c6a19140ac807900fe01f472c870501de0da408a85610aca052c34b8e8b083210ec7da8e351ca6001c14f802503a6099410e82130576395471d83d51ca1001e03e80791c6a48ec717960b0396001c71d824701da118400e40078e0a413c08380ad001202d405880b300f201f4003800d0882188c72e400182b201ec03f807d09b64064767863b1e8a47242ec829f1dea05d40e281091e7e1a3475580011be5052e3348369022a373caba8810822703bc3c687230e0a0564172811309224a6c21c411382b21c1408381130e3e4a6c008411381de042c3c687230e0a05646d08267022e19a4333836905423bb2085c15902b6044c085886f1062052c440810b82b6044c3c687230da20564083807b00f201f4085816b02f205ec44e800b101620d486982e5006e1f2c0d480a11cb905ee13381590296368400587fe82f301ec368815900f221c4005880321a620b438f87c682d70564083816b002205c6438871f105905ae098889d02b2041c0778835050200da098c159020e01fc03c84af0296002c41b87ff026200dc05081a91cd9042e089816b0bca0564085887082d703d400581590ba6185c09a4113822205c40b5811300f601e407786f700fa0c0c133800b0e0a1b441488179100621c4869813d06da14843e3417984fe0a4403d81590ba61b4403c88a5103612bc5da90d31a324efc3eb416b8dee03bc03c807d0fda0c0c44941118dee01e403e816b022205ac083806502271fa4089807b0fe21b440ac807921a61f8c2da87bc82e3433c0ac416b8dee03bc03c807d02ed056e37b810701de01e403e84c302b605ac0b881af02ef1fcc18188c682e31c1437b8267024e002c0b7c3670fbd05ae261816d04ce05aa0b6c159020e06bc008889d0e3e20da0b5c4c30e0a002c1b381591026202c41187fe82bb0d9c403415b820e056c07341118fda3d34088415b8e82054c0ac810703520444a6c88310b1e1fb20acc15902ba21ec083808b009e019445a87f7124a056a0aec8b5020e013c045815900161a04a6c87f702ba1f548c0815a82bb041c027815901de3eac13390591afa22aa0adc013111d056646081590f061d0437b86d101de01e403e88d706061fdc45a90c321921f5407a887a82b3041c2ed808a82af01e403e8f2c82a701fc03c910882631b4403d80790261051e1b38812828b00141b3413d8fc61bdc03c807d052504d63ff87050da2041c03d80790f860d9c869826707fa20c2098d0d30f85049e03c807d0609047e44c820081df03bc08f882906b2049c3f28107035201e403e94d910a204c43c186f7060a099c0d788570ba64fac23d8429176104c608f85db020d049e08f88290b1e215a08fc0ef020e022c03d807900fa047c3f28f3710a2174c18386d30df20c144148267035e0ff442590d30f8a20e4427411f820e022c08f8851024e20a43bd82ad109d) (ReplayFast.packedGroup 6 0x306c00581af08ba2bf20a2cc21028a306c09e8bfd1846051e31580370a6a30220a2c0dd1846308409e8bfd0c561a4209ecc23027a3084045874f04ce002c0588863052209fc57e90430c3e305c60e81e706c242fa09ecc2301ca306a09dd24d10ca221a09ad43714ca175c2f880030be504c60a781ae825f16441804127894a2ec208bc3c302271c5c082411197920614575410d84b21e1427c85628217099c084c1a92085041e0838bd121b6330a083c301184628b41188cdf020e002c6118b390e0e099c13790cf19a9041e6118301145a08c417b8ce10dde1c6c66186d10dee568c649835525a63ac4181400180024082082c0010d61040e00985a081f73d948988f6a81df07a403288f281db2c349e540eb880a082206ac4050b9501ae002806b19f902d6042921e816732f47648a30810f2a9c0328cbc8107338c0438ab480d72f6c041806b0166570400e40b3810601ac005801d168633bc01b81a90b1e02ca041c06b0016020c051ccef070e01ba041c06b003a57cc67c406b80d6007404181af04ce002c5a1904306f6368c660858719cd020e55e806519dd01be5a18abd29b233ba035c01d00d601bc0d48cef19ce326c492802d198101be0728cee80d702bc0d7828304ce002c04583bf0036410c5a14005800a01ac03780a30a9603d40588c61141e46040168c5880df001403580a300de338c5ea80b5192e33b41068ceb0c3e122c04140b597aa33b4270820d04ce10d4675406f803a028c31280d5016a01bc2c78b9b1f564164455825104ce04541fd80eb178a24948c08bb918fa27ba075c115001a03b4075856480df2f6406a8625016603b41e488ab04a204541fd806f01de161c2ca842d12e903be3128c990e5232fa037d30f05c201bc60340ed8c4a059a059d30f05ba0b849888359001602cc91e88ab04a20fec08a80ed180e373c81940ed874e415a05ac05f0b1e3392035cc6b000a028c67d8c2f016a099c5ee93cd19e20b9410686b5261e138405d833d069601ac30c82b301da1da43b087230ee6045c32f8667118503b610680bb0c32138464e82e51f1a45fc1fd8cc30b32111c1bc40b586ce4f3467887090eae40d4a6b80ba8167228c0e281b280eb0abc1384005814601d46358c2f016602d467d8abf000a51b205acc2f016a33ec2e9906d210e4d3cb0240e18e0a051205acabf000b0b5467d80051e563e72059cabf185e02cc0518cf104de486c3af87090e0a02ec37d871b1f3a1bbc16a8ce90f6208c43968a3680eb02cc051807500b20074070863f016a309c1a180ed03524502076c059184e022c5c08647170600ba05ac03504ce03b404585d3210e191c9a7803905aa02d2076c359079251149878fad066e19ac865810d11a90386062835907924c44070803510c60424a2240e1835201646138ce3068641649b087a51309031602c808b018a309c5c0802f0c3e535c675402f80020d0c02c889b20864b24455866f22823ab4134832907821e0c3c684f10dee1c8c37780e10d621aac37a86a305b60c0c017808319c5031604580350ba6439ca368267269e3ef416a94d3016b0c1c82186f90c3e3e74614407581462a4c03a8ab7016a013c30f801b1572106c32387ac816b117401a4075950602cc05a80e500020f241ac8625152619bc3c5875d0f121a4c1a0834701463eac136827304ce2ad40628ab908b20fec55d847b01da0edc0e280ef0c8246241ea822b046641a44828075074e37fa077d5790cba2a7428980bc81db000455a866f0f161d743c487650f061c143f780a3136604bc11895072302462420583e30c0103163978aba816b189482c83df07ae000410186250fde4504756832909e20384358871707860dfc07240b397ba028c5d580b314ee01645ea40b397ba00d45ec80ad84fe174c84380a908361d8a051c00b168a2c440568aff01460d0c52e80b1167a039400580b30d0102c61458034815b002c02786250c3e02b459e8b3f24821eb2051c00b0d02002c5a2866f0f061bdc5888ead228218fc57f80b1167a019452e80a3164200dc059c58f15d9028e28f80a2816300d49e6946d04ce193452e40ad8016013c30f8647167d028e005807280ff09ac25c407d874e362a03dc00106864c9c7d086ef07b615640708517018901e60d787a9063e0ff2030c2330a4647a42e74043808603ea020d40b071a4de2015cda315e100a68df81ae804f255c4c589a7011200a44ce800b0ba600ac9bc8359050e436c013402b811200a44ce85d3001614f43638833282e36bc7264029801608142f2802912e600ac4c0840725220454a7780610016269c43981c90e3e0a1c375813b26fe3c6a015c02b21b60222015c02912e62654031802b0b06166400e831b080612843ac402b91f200a44ca800b040a269c8878401119e045459a8f75243a041443090eb011100a6ad189a6804f05241228063004d00362cc9560800f2cac4ec808514d1000608380010f06176c003810700021e0c337861f0db218ac0518158800f209408380010f06001c36c92950cde056400584ab118e146c9e6874f0ff2099c0ab4007820e03bc00080070e220564005820d0c8e46ac28d87f9053a0aa479b8383118e0ef4916829121ce4934183885f0da622e2003c841020e00043c1866f02b2189430f88370db2131c0f34001801605640038267001a)) (q (ReplayFast.packedGroup 6 0x12e04e81c1038a0724025823905ae13949a18869026e51d41e58161012b199cb14408d805607040e2800101160a7c04a808d0002022c01581c5039203348c590870f220ecc01c40cd80020362046c02b03920004045808d019a036606c806b01ce18ac67740d98002039c0358cbd046e325a066c0010056022c0e2829f038202562958137012e025204dc09706460acc27183312a6502560e2864505d60ecc0ac8024811b071414f81af0bea191420a82eb0762217a043c08b00a70b9404383172c460d341448052810f025404d805381f207140e0844a805700ac00080e7010e033404580530ce21e2402f8bbd0d262fb40c395f903ce09e2029c00101ce021c0ab402b8002039c04381570002022c02980ff01ce002c04386710f061c1406c808d0216193c0158267062e0254474402b81ce00aa085d28b0cfa18dc43386650fc24fec89a408da51618c416f82e30cfa02341e9821d042e563a06cc08b001616bc2d581c30cca18d409b8af11b4603641b440ff8b72014a06cc267022a2052066c001067e014a043c0530002022cad1800100a6206404585d3035e02a425b918b0b724a2a029c0531032021a03fd4a7116e187c2c38d0280a700040738bd500a604bc03540538002022c2e9800b00a601fc131801b03ce099c8a694af07d64d3c25580a39b46051a03fc05f0ce61e24349800100fe0374660806b264e2a9a03fc0010116174c029807f0bea020e1fd869480ff002c0458267229a410c0cc816f101d014e000808b001602fc066864f0106014c04385d328da439c173807f22860c8c9e885470cd6043c0fd9161210d021e00080e717a9014e066962505be467c029919b23f61cd40258df08107033405f815b0a6d00d62c3805e8003000406c8873006a163c043803500020f242c7887301b203fc2ed878b0eba1e2434981a90016020c051806b0b0e062a07fc5db0f161d743c486930f0606a40058083010e01bc0358587234a03fc063404d83de07b4026806d2951036601a930f05d651d498881c506b203640d788a7210d03662e9930f05d64c440e2835911460f24005879f114e0024067809726860564a1084cb06ad000601a85db0f06000406c80f50ba6042c0ae80290bea0fec08f415d800200d406c80f50016174c0d4826701520446257817082172f3c08283010bb61e2434981a914ea4c9caf98ba881b300042ed87890d2606a400580d902222f3c0858bc8822306a408840d98002002c0ae80d915e2019452b40d980160364039415d835245ec03e808881b306a493040018016060c000826700be161c06c8da315d103660c1800b0002099c02f8587006a06a449280db04ce176c3c5875d0f121a4c0d4800b01b204666d1851a81b3147c7a895252af257e406385b3045218fc19e83cf07a251b48a68255061a03640ae40db8352410c5784001830600d40d7800b00be161c0c7811901b60cf40cd8001178252345de411983522ee44928bd48003161c2ed878d0e461e2c3ae87890d2606a40cd8bc1172e2ba44158bbd0cbe08d42ac83df115609b4139825107fe198c278832904060464000419b8bb61e2434981a92bf224945f6418f80be176c3c486930352063c5de8bed030e57e20c7c5db0f061d840d4806522fe29ca0c3ca7b17da0d0c5cf4183806a176c3c486930f061c140d4800b06022f145e78aeb176e0d9cafc8267067a06bc08880db8622036c18c40358306206401a4183806a061c439818f19da32fc0d4818304a1063e01a8187261e0b84a3a8873262207141ac88a30792176c3c5875d0f121a4c3c181a9036600740c7812f032e33e2097c58b025d065e8d2818b0601063e01a818710e633b20c5c523018d061e5f581870bb61e2434981a902162fda0c3c1a917d609445e68407177d00d6396803514fa01945f540358bb61cb40c287890d2606a45fb8ba114fa410c3d0932704ce00d400e418580162bd20c0c1a90301060e2038c98830305c457682f517a905ee315806a82f3015c0058b3c82ef549c008417584ce19820b8d04315d905be57f8b3f0a2a29720b6d04301bf296c06f880e82d71c143a6854f24720d9a0b3c06b157e30bc51b85230686220a075c61d01d504ce5f7826f15f101fe005807e8197032c099415d83f246ec0fe415b88a601aa0acc79105e500ae0158157a562017a0a9c00b04d6142c25d91b928ca191c9bc817504ae46820a7c5910b0a330a0a3c07314c62d6c0a38b3f029e19c43c187890e9a1a4c0a98b330a9e0fec9f5801b04ce06f4582415396b6298c9608b170c564c9c582414f80e6160c2c8929f2236107c58b414783462d6a0a2c1b52b65042e7d5848904a10416611814700162bf431f81451836307c09e810b035e1aec60b40e381c613bc08241479846051460d813d1842176c0d487890d2619740a78267006a051a0a7c13d0352002c8218afc828f055c5fe414580162bf4610813d184601645408c1f0b1e2e6209ecc2301bb04f406e8c1a827b04f45fe81471841037606e808b10122e6206ec0dd027a2ff46108145183a18840a781571d59053e045814f006e306c09e8bfd1842051460e86212086099c9f58a810cde1e2434982ff02a6055e291830082a7174c701865d0c7e439ca36911509ae3e7c72785ff1cd1053e09e8bfd1842051460e86210cde1e0c3b08c091c6e) (q (ReplayFast.packedGroup 6 0xa40088267003100a601482672b46002c0d48170805300a45e795a300422f5401ac03f00d500a6000800b005219a41ae86c303522bb476489ee805300a4332803b006a176c3c5875d035201b4229869507f601ac9b8805e80db06a47f9403b8052177c3328021035200ac1d381650b1200ec03680c1094e056c09590951f4501b62ef8665098606a4067807100da01c41d3817322a20b3c22480e91f1e39cc14c406d874e00ac00e84510e920b4c7e190fc80770e9c2c481650bbe12a425780cf00e2056c00e84510e923ed407d4029806a176c3c1874d0aa204542a783fb03520004010802b0016568c01491b7080a01aa014d04127c20e9ca2981691ee600743db856b00da03ea010c0010016174c01081a90bb61e0c3a6808d005200ec04195f3010e17d41fd86a50a9e049c9a840878016000401081a90076020c2e9826704fe0a2c0888d1881070044133828b2086203c57281bd14ad00ee2e9808d000200841ac803b211e004201dc5d300420d641e4803b07423e44362403b8ba6023401082a7176100a62e988f10042002c014810915d500a608280210bb61e2434987830dee06a4005858f0212037a010c0210ba600ac005803b00520a2c054826b2316020c2c185d318ae1c32041c029051600ec2c18021000242ac05640298076174c01080291d3900ee000800b004200ac01d830101ba19c43c187890f161a4c3ae80830ba600a457591752b6e27b49358ba881071bdc133828b179605b201dc00b0ba600ac01d82632266099c051861f023100ee0419086804354b42e98021027641b2010c5d30042219419085f08043000400582e50ba60e7486788650be2221c1f38021082a49343c885450a624aa487383b310f219d42bc8db10b060a140c8819503ba05dc3a489c6805700ac2e8803b0c8e0664873923f07de021c1758887011b0a4409840878076079c263802a80ef08c402ad1bd00aa481a01dc00b0d0200ac04580af003a04bc045802b0bb61e2c3ae804f000200ec1ca9181020a08c42e7852319b900ee5288a3d140a28a495185db0f121a4c0279327098e02e2015c00100120074015808b009e176c3c5875d007601dc5228075801600040978395230201d408240778016068c28d403b8056022c004801d007600fc66e403b8056022c2ed8783009e00241fb402b8012007401581a90bb61e0c01d91a500ca00fc558858f179d00fe08283010bb61e2c3ae87890d261e0c0d4812f0002148c0cb85cf079208c44f6403b8056176c3c5875d001200740978001001601dc01d80732b9a00fa03bc12f0002002c1808105144a01d6118803f8b9e148ca7c403b80560004004801d025e459c090803b136e163c4f9403b8002280c51c85db0f121a4c0d4812f00164c9ca7c402b8076002c000805700120074097802a8077002c00080570012007409780732b9a2cc458190d700aa414201cc7830e0a55fa015d4f90c5619cc3c1870506ce099c0088c8301650026a6b8008803305f406d40098002002400882670016022c00bc1090d01002622980010016535c04585db0f061c1400a806b07920d640048543263e55ba00acaf52b060da2004c00129ae022c1e4835926220ed416e8017002a0004a6b808b002e00241e48359076a0b749889251078e3f84296903109c6027c4488cec802f0f241ac83b505c20b749888453002e49442d3806a802f005c2968651013249cca0081cf235e009200bc1cd24410026a6b808b07920d641da82dd262200040048015802a073403a40158a5a0cec328400981160f241ac83b505ba176c3c18761009e49441e3852d093d00060158001011600642da806b0002022c2298039219e114c00c80170056000404580090afe06842bf86490bb200fc04684f50a6e0f3445884e68013114c01c8001011600ac00b803f0032021c01d8009002a4e44ac7871301790026046803f001200841b0835711460eecada83cb00960d3c0b082cd0596199403b8193033a1ba2046c097268607e2025c1370c620932004c29f0a56193c004403f86be3862004c29f0012026c29b80bc8077114c01c8001011600ac00b8019219e021c6e384331fa223241f4873301fa124c360809b056614dc1a784e3101a0b34165823d0d5d00e600c80010116005c015808700163f74a38829b007200ec01080fd082a48bc05e403b8056005c7ee8001010e002ca38829b0116174c44340398ba607e40fb809727a2032c29b8025082a02f200cc017000200ac043808b001600641338fdd0076174c148803f0096008404688470072439c16a806b0c7e04bc08c862b0ce61e0c3c486f70d26460c60592271f3a2962046c0010116421c01d404b8002022c0158019002e3f7401d85d30522221a01fcdaf10222ffa01dc017005600647ee8001010e002c7c584f92202033200cc02b035e436c0664017811a005c00c8291035d006600b802b0392033200bc08d0032005c01581c1038a072400080870116012c3d4803b007e107416180d9013a51d41e58094813b006420e82c3009200fc04e8fbf01ce192412d828705a5039e00b82b31df50366045864f0c8e3efca95403b8392022c025809d002e07040269397099600ec14380e701b2191c19640e7a2521ec419640d9811613940e081c5039219f404a94750c661cdc0db85690aea115a04ac0950c6d) (ReplayFast.packedGroup 6 0xd0c01f88dd19e100fe313814d264100e60168abe8037002c00d802700d6114c2c68cc3168a33f4617806119d1006e661806b08a600246748cfd003603d42e68cf0803733f40358ce91986006c06a8cf080372f74004872d007219dc33a801a8073174c31a81bb28d9006e5ee80090e5a174c035800b19d2053c67e8c2f157e0d0c2918cc3168a370401c866302d61dca006c4a5204500260048bdb00122e6c006800913de08c4035807717b9003602f8009801200fc04740098016015401f8009170a33f4673851b000a46044048307001a518c6608abd0e86006c1bd898921760fec64d8c4f09a90026005806715fe30bc5b58c252302001409e80090041019e035806716fe01d45c340778a4616448ed406780d601dc033800519e233a431382310a46405419e8343157e083435a87dd017501de0058b4500e601d6315866f0462148c2a9406780d601b403380e10e3501b600a862b0041019e674823110121bbc55f4055807e002c4e68a0113be28bc51a8a37011600141838775101226cc035862b264d00fe01f8cfd007e33a401f8c2f00d6148c1e48359146e08c467d8605157e059c1a1814f202a3b9c01c403f802a004c03583c9002a176c3c5875d0352002c01f8c2d19ce28d403785910462444c2e485cf19f2326c2d9851300aa49441528726807f01ac2ed878b0eba00fc5418ab5014e26ca01fc06b0bb61e2c3ae87890d2606a401d8c250b22062a01dc06b0bb61e3439187890d2606a41bf8fa126f61bbc991932709e2149c19482030786225c089400f94ba019459e40098c560022006c0211d923302004c37b0039001601d837f00ae00140068011001e30f4133837f01160d948218da30c3e18ac2c18c39003a309c004820d0a7a043201dc00506fe015c5cf400d86fe015c0028a03001a04140058b03230230c2006cc3d21020074315866f0f061c14006800f80162c0a006c8ab22de0454ab18950800b0dfc02b800500160054006800f0cde1e34391802d00ea22acafe80d0801f00543118352801b0054016801104ce0dfc0458015001600142fc805700da003430f86230f823f5456783671b46021438585830dae01ac8878d03022a4872006c01104ce002c1bf80570cde410c3c18a61164a05e422286f70686003a002c00d06fe022c00294d3235600542ec87b12b5a0aa401691b30a76079c1b083b3075a386c6e08fbd0ade20fa002c37f00ae002c5a880151486345463a862b2102329c00882671b460d9c2c187090e8a001488d8cff07f6147c26a802d159500361bf8057011600ec82188ab04ce0454008803f002a00345f484fd19d500fe1bf808b2086099c00880570cde1e0c382801519062f542ec814b236500ee1bf800b00ae27445a8808b0c8e176403980770b220bba01cc6210c5602ea01ac619116500ae0798246805303b40394021a08618e445540198032005466f401980161a0400a8d0f1892294c11895b30f2e33ea00ac00b0032013c01480151d921a0200ac0010052008403280190116176c3c187050ec2013c0058015002e28cc8bf825113764c4498782dd04ce286c1fd8405039a00746348538805300640008a290032022c2ed878d0e46002c0008105060208c41ec83bd07be1e2c3ae87890eca1e0c382804f0056005466e8cd706b24624301829d0346518c39d897c80430064000800b04fa006404585db0f1a1c8c3c5875d00020084180810519ba28a411886ef155e02c462e924924d1008600c80010042294400c800b000200840d1917b11ea006404583a70bb61e0c382800100161eac00a40218032002c0148035004201ca01ac019009e3b22014c08b009e002c28d85c5015e31c2010d18103450066000802b0016006401481a90bb6163c3c187890f161a4c3ae802100ca00d4039880f14c6296c96291a708b2161c52c806b07f6019a01ac03b0042019401485db0f121a4c00c858f03520004015803923022ac4556845902fa00d41fd826702a2004201dc02100ca00a42ed878b0eba1e2434987830ec200642c783c90352000401589b1137226d44de89250b0e3e3407589af018e0fec27b806a804300a42ed878d0e461e2434980190b1e06a41bf8001004200ac00580750076290c51c8a030f9a291c4db803f26f64c8c37785290a32190c101811680eb01d4407403b807246040828cd30f6a2aaa01ccec9060100a600080210056002c01c80210002015c0158019001600a401d807f0b0e55046698a2516624814821834304ce1384555403b8002015c014800b004200ac00c86710f061c1401d84e105120b94133849110d60ef41b387c12b9a20ec581406d80ae0c4c82189d0807700840008057001600ac338878d0e461e2434987830e9a00a4a7c8019007601ec0368a250626280c4db937b0c7e153c06283fb02a101ee02b8075ab9a184c581406d80da460406e86ef155501b68c0823101b900fe5018fa1136d00ee010800100ae002c01586710f1a1c8c3c5875d0f121a4ca7c801d18ea148c06885cf02e6573403a8a4314061f3403d89b68053002c01080010056015c0148b310f82203c59295cd0d9d00a600882670076410a00cc001004200ac0058019005200e602b80730602340c51c8cff02424c12014c029007200ee1899181116d00e60148057007219ba014c05715e1006600080210016)))) (q (q (ReplayFast.packedGroup 6 0xd6408e40418a7a000200bc0150046000c00b8041103201142e9808d04fe1ee4025866b0152207402bc4b7000101060078017002a008c001853b03ae3fdc016801d0a62015c2dc8e1b063605041518437235a0a343a4839118ee010202cc015002e008c001913707da421a00bc017000200540118003004221cc5f54017802a011400582670046005c001404b86b219aa011c015008e008c010805900ca2f52011c04b002a008c283404b802a572c29e80590096409401782870b323ddc9d88507110a018680780608097005406b853d00964ec400a812d07e90196025801501a60002030c485059d012e396804b00b3002c00a92c101160114133801680af002c0c04055802a0154023800280ab004c00a4053839a0ee2027cf3905ca0782026d0810005012e0108bea808b06bcae186f0807f56840004021802a00b401040338016005a004d1ed0e6a0b8400491fb01ee00ca004c413001100f627680008077128401cc5ab00010086032800b004203940d485db0f061d84382801514ae000429e85e71dde0da2010c02101ca176c0d485e500ca00e48da8fab07f6099c0008873000203bc122801123463f7c2a686a70eee216c88395391aa1008607285db0f1a1c8c3c5875d03520dfc2f2806500721cb407789bb121a2a243fa8ac507b20f7c2ca881711420c741088020807300e402b81a900f900e67fb80148043207c071401b8042009c0058b570036292408d8c3f045a00de7ba81e5036a00a670d8000804300847fb80288063160c2cf9113003900a668e8031149200846828029195a147c01b8531005a2b446b980852b22352a01bc0210b3e29240148cad001600b429d8ad1266a021405580011a9210f406140219a0a002c5ab8c3f19aa008400d8a4902423dd490e8bef0102346cb11833d24210086010800b16ae04840148cad1a0a30fc5688f75016900a66828001005200dc840853d0aae00e42c1911b00ba3e6438a90ab1c3a20142284039a10200740148a49187e34742918883068600b4568403799aa00a40188a4900162d5c0a28e1a8053436c5f740219492006e5f7800fa1b60002004c42706ed00163408d2515ae48346244003800a000c04585d3287a00dc0104003807200140458003001250dc532828b0016174c843887f001e01c4a8f90bb007a1ee40148583221e006c0af824702c606b2014c00b000a002404590bb0a62174c001951f04ce368c0148d868073002413f80048037174c01c40038006006c01bc00b000a00742cb833900da081200dc01b004314c40048267001600746d1880f005218ac6cd401b800a022c21290868007001485d859b000a022c298800922ee105c2f7801b003a118c70180030e6256b200dc00905220012007cff70042001400d800f0012421c968842b082e0a1c2e98849006e41b4a36815302a900de8a7914d1f1e02fc9dc40219032001200dc00b0036068c0ba80088037002c407804f00420012007c8dd0009002604590cf000b039400e8015001600245b68b03000a30c42c89175022a00040648b9e8013002400a801d171200b45368b8f0b224c2a004c009000a005400e802d1fee2b0456786f300ed002600280151fee0054002800b24ee00241029175022a48cc04484c10001002693b86710f161d7414382f7002a0014045801d0a7600bc01b926f0012003c879901d203606247ad8c471e95003e29d828705ee003c63a8c65201e3e7c19691d71ce50026143801b001100de3c48693006e327c681851d26e500de3c687230f161d742c99395195500be965846a803714ec937800f003646cc3d985e11092315c2c085b32706017a00dc53b24de003c333801b20fa380c21b923309ca18d431d860d03e240ac1d682270095006e29d926f2b4616cc2e1856f0036204433a86c08037199c937860d0d0e006c9198b271f6a07d47e289e2803700742ae805f01e2092c22a400f8a760fe47738811016d002629d90f30abe22142f4857b025a0f9c022866b280620fc13087b0800300bc000800f006e002455d801b00b233b2004c00f0002002400d808b0bb61e3439187830dee30ac55d8bd926463e741ac91268013006c0308008806f0004233400f99f2000600d800b007e0004677800f00de18a4035400f8002003c2c78bda801f000401f8cef01ca006a000c01b007e002c000800f005f002401d801a8003006c017805529b201ac0048001006e00ec53b80e50bb60d6423d93110f06228c0e284a304162a74213804d041d00ee0168000805f015401f8bd500162cf4613801b0012014c55b802f00762e0202ac17b003500de00d817b04ce019c133801b007e002c03a80370bb601543c4407580162bfc01f8b3d00ea2c84035860f068600b452e4075802a006a02ad1a9167900de00d803720862cf201fc00b00360154616803f15fd019e821801a80c3099c03c801480ab006c2e9808d00122064005806b000201e4133827f00aa18ac0de904314b90156004801b00f2099c5a18da30b06225201fc06d00d500e60aa823b05ce453200dc01b001233ec0298bdc8037002c5a2803919e22afc137801b193a33f403584030c4e17b201cc03900122f747bd8cfa807333ec55f8cfd185e0d0c00d8c9d00d6147422985d319d214c4a1c84eb1b05006e00d803900d6002467e8ce90a4630bc005801b168a) (ReplayFast.packedGroup 6 0x1c04b812106ca3dd40368045005200e400281b5014a434c042805a801b01c409080688003002c02a80450001001e003859b001a004c00b801b014e004429d800b005a022401782871af1001e29d800707f6157a003c02d001a004c00b8c750a760014773800700ba3e6440881e6800f002c29d800d005a004c00b810d003a006c05380250d96203c0358089009a019425e8085000e392423a8e4a804b0034009801718ea00447fb87c90065007629d801d1f3201742af90f3001a004c00b8c7500220a1c7fb8129031a20142bd85a500510076009800d0445005e016800d002e002c00e804700260124040401d805a004400680250036011c0098053050e00ec1228063003a02247704053801a0094023801b0026003c01d801d00410096023800d0036004c1fd9233022a00b4012801d009653ec03940478016366c02980610022011c6cd8013050e1c4c0318d6a80c345dc26b91c12ac600145b3863b04c246ca023c53b00a649bc7fb8d9b0026011c7db80f0808f00447fb8287002600346cd802d004e003c00d961b0e26011c7708de30efa05fc80d8e8680a7004c2988d9a809300340169563022a004c2cd91770e2a0fec29d8f99003600148e083f506be021a023c02304de014201dc07309e6012a019c00d0026022a006c00d2ac600441438013001a43fc01d400d808e012401990870e5a0032019c049025a20840194049826a00cc1b880490bde46ca024d0870009011e1458032807714c40408d868067433c00240138ee2166429d855f2762011c29d802f081e01242cc80110a7600a4022857b0af2050c816806080230044a198013002244dc002401380220014a1b8b4a8023002c008803300a604b409f803b000a004c6ca8b4a8077014c008813f025a00cc0468f77081e00ea046c053002204fc29d808d18ea24d4157948f1119023600980330036004408a803104ea021e0288eb50045014e01980110026014c110824500c6359404c802280a700cc008812922ee43e41f3813900772d2c0064033801e0044019803b22ee014c63a824500c635da029c3591dce001201dc45b00a500ce29d8013005e003c0088f7700a645447d8849a802b00ec26640118066004c9d8956300165794008804b003a00540078022802b00540138059010e1efc96d40118a7615941fd93b12ac65794013801b0066029c005808d00e60074028800f0022179c3ad92da811b14ec2b283fb003600cc9d880a709e500ce01480330026006c0da800b101e0224ab18f25004e1b4c36d8065001e0082045c53b1f323e22015c0ab012e1272012c04d06d6203a003c045000e14c429d84d70071001e003848d0842103c240853b0afa43cc080874b004a403c8c6400787f600ac003406f867a0252015c41f0ea5001e00d800b01164aac016808c800302b4008807304620144003802b002a1a0400080a5101e027c05080390686199404e863b0c6a0cdc17581370bfa009404984e2805700440398231015a005403792d30dae1c84057400780e602b400a81b50d02203c1a1800100de001c28f802b1b063ae46a34001814a0002057c6ef101d02b60278050803b148c00e40ab8b0a0072053c627003900062d78000814b12bc00040a3896a0002050c1cd0001027e0e78000813b1524000406d8a860002029c0490149013e40781a3009e0002015cc47001600440038055046211f401593291c7d013e172804f0d6a55ec074871f00a60df409b83cb0246033a029c3cd00a5013e0368f39009e12dc27d406d85ca199c2ef83bb039e2a5a02dc06f00da016c1b48705272601aa04dc1c70001000e00194f48037000c00d4099800604ca04bc003020d001e0018006804f000c013405b8006016a031c00300c502560018124811f000c05d408d8006196a045c0030c2102260018f20810f000c341408380061a2a040c0030b7901fe001825e80fb000c4fd407b800653ba03cc0032a7901de0018ba480eb000c62540718006324a037c003165501b60018c1480d7000c65c40698006287a033c003148101960018a5480b3000c4df405580062c2a028c00315f101360018ad88097000c564403d80062a32019c0031a2100c60018bc28047000c53f402180062fea00fc00317a1006600189f8802b000c534401180062762004c003145900160018c49001200640018d0f003e000c00586810012294c56b801100062b5c0048a530462002c3408cfb1a4a0014377811502361c84028910f004e1d740188cb68023000c00d826f243633ec384870b0a7a1d5c36b875d0bd60fec883911b022a1a72006c00317f100260018bf9273e000e00a8009000600448588021001a166c00a400d8042002400a8003002200340264021802a00240018011048a0084479804d035235da001c02304ce000c01e9087006500f600a85ef000650dc13f9433103a1ab2001c0150ef2000a011c055002a005e00587d90001002602c8021007a005c00a804b0826109c0118065159a2fac424827b0011019602c8021007a0bdc3968bea808b16e4000403d802a010400b80150986008c00181a903ae00f417b80a10c7a040c0b983a700d20a6201ec0150046000c00b804b084e00f4022404b802e00540118003005a48cc29d813f025a011400a80230006176c3c187052466045401683690e5a0612022c1d707ea)) (q (ReplayFast.packedGroup 3 0xc4004800d000e007a006c05f0042147c8bf84070ece01b4022874700290026010807f29ae00d2001c01b0016003c027820d05ca000c01a806f00fa01d47b396230d6a1d5400840038016013c00d8ea504ce1ad41bc81e3067a01bc6ac800300f20034afc851f0ee640543b0823122fe0022008c2e5076a1b9c0488057102100060078013000201340088064802700041b2800700261e940a4807b00c64c0a009c001000e004c02c8083009600f411880368027004c00bc045007e0012009c0010022019c034851f000e01b402280290072001404f83250146015c047875f0036218c015853108a2361c1428d988023) (q (ReplayFast.packedGroup 2 0x147c0048233004e08a41a18005000e006c2e9800d1b0613ac6c3400d8ba614c486788630152010c04d9614800f01dc010805f0a3e008c0058051000e4c040f3803480130014377871b0e0a0d9c133826f219e006a000c0030001001e203801f0082001a001c005279a000a003c3fb1e0209d2001c01b0006) (ReplayFast.packedGroup 1 0xb80030016000401080510046017c03b8009000a08c400c4005800201dc02f800b00a2008400180230062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32948 : (runProg 6 (evenMask 217) (s32948,get4 s32948 0) p32948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 30] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h69 h84 h107 h116 h118 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s32948 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4263 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),(R (R Z4983 u45 45) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,(R Z5593 u96 96),Z1723,Z1723⟩,⟨(R (R Z2634 u49 49) u59 59),(R Z6840 u28 28),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩⟩,⟨⟨Z247,(R Z4559 u45 45),Z247,Z247⟩,⟨Z895,(R Z5237 u96 96),Z895,Z895⟩,⟨Z1845,(R Z5700 u124 124),Z1845,Z1845⟩,⟨Z3318,Z7075,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z415 65),Z4773,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5345 u96 96) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R (R Z5839 u53 53) u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3545,Z7461,Z3545,Z3545⟩⟩,⟨⟨Z564,(R Z4866 u124 124),Z564,Z564⟩,⟨Z1358,(R Z5482 u45 45),Z1358,Z1358⟩,⟨(R (R u107 Z2241 107) u123 123),(R u61 (R Z6495 u28 28) 61),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3858,(R Z7801 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4353 u53 53),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z748 71),(R Z5013 u45 45),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,(R (R Z5614 u96 96) u120 120),Z1753,Z1753⟩,⟨Z2672,Z6874,Z2672,Z2672⟩⟩,⟨⟨Z293,(R Z4631 u45 45),Z293,Z293⟩,⟨(R Z938 u20 20),Z5262,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,(R Z5733 u112 112),Z1871,Z1871⟩,⟨Z3357,Z7201,Z3357,Z3357⟩⟩,⟨⟨Z459,Z4793,Z459,Z459⟩,⟨(R u7 Z1141 7),(R Z5365 u45 45),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2046,(R (R Z5864 u53 53) u124 124),Z2046,Z2046⟩,⟨Z3618,Z7542,Z3618,Z3618⟩⟩,⟨⟨Z588,(R Z4895 u120 120),Z588,Z588⟩,⟨(R Z1393 u123 123),(R (R (R Z5517 u29 29) u53 53) u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6715,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3985⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4411 u29 29) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z805 u96 96),(R (R Z5040 u112 112) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R Z1791 u43 43),(R (R Z5643 u53 53) u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2831,Z6942,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z322 71),(R Z4679 u53 53),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1007 84),(R Z5292 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1923 u69 69),(R (R Z5765 u45 45) u120 120),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z3430,(R Z7285 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z485,(R Z4821 u29 29),Z485,Z485⟩,⟨Z1191,(R (R Z5393 u45 45) u53 53),Z1191,Z1191⟩,⟨(R u121 Z2119 121),(R u61 Z6031 61),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3672,Z7668,Z3672,Z3672⟩⟩,⟨⟨Z628,Z4937,Z628,Z628⟩,⟨Z1559,(R (R Z5539 u29 29) u120 120),Z1559,Z1559⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6749,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z4062⟩⟩,⟨⟨⟨Z141,(R Z4483 u45 45),Z141,Z141⟩,⟨(R u65 Z854 65),Z5202,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,(R (R Z5680 u45 45) u112 112),Z1825,Z1825⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6995 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4734,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1054,(R Z5320 u112 112),Z1054,Z1054⟩,⟨(R Z1973 u118 118),(R (R Z5786 u120 120) u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3488,(R Z7401 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z522,(R Z4845 u53 53),Z522,Z522⟩,⟨(R u121 Z1280 121),(R (R Z5413 u53 53) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2185 u110 110) u122 122),(R u61 (R Z6255 u28 28) 61),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3776,(R Z7743 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z657,Z4961,Z657,Z657⟩,⟨Z1659,(R (R Z5567 u29 29) u112 112),Z1659,Z1659⟩,⟨(R u121 Z2551 121),Z6792,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4197 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4282 u45 45),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z719 7),(R (R Z4989 u96 96) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1731,(R Z5598 u96 96),Z1731,Z1731⟩,⟨Z2652,(R Z6845 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z269,Z4567,Z269,Z269⟩,⟨(R u84 Z902 84),(R (R Z5243 u53 53) u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1851,(R Z5709 u45 45),Z1851,Z1851⟩,⟨Z3323,(R Z7132 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),Z4778,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1103,(R (R Z5349 u96 96) u120 120),Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R (R Z5844 u112 112) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3568,Z7470,Z3568,Z3568⟩⟩,⟨⟨Z573,(R (R Z4880 u45 45) u120 120),Z573,Z573⟩,⟨Z1368,(R Z5488 u112 112),Z1368,Z1368⟩,⟨Z2255,(R u61 (R Z6555 u28 28) 61),Z2255,Z2255⟩,⟨Z3862,(R Z7821 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4371 u29 29) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z758,(R Z5017 u53 53),Z758,Z758⟩,⟨Z1757,(R (R Z5627 u45 45) u96 96),Z1757,Z1757⟩,⟨Z2680,(R Z6881 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4643 u45 45) u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z947 84),(R Z5270 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1900,(R Z5739 u53 53),Z1900,Z1900⟩,⟨Z3382,(R Z7228 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z470,(R Z4797 u124 124),Z470,Z470⟩,⟨(R u7 Z1149 7),(R Z5370 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2050,(R u61 Z5959 61),Z2050,Z2050⟩,⟨Z3642,(R Z7562 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z593,(R (R Z4901 u120 120) u124 124),Z593,Z593⟩,⟨(R u84 Z1434 84),(R Z5522 u29 29),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2339,Z6724,Z2339,Z2339⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4430 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5045 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1797,(R (R (R Z5648 u53 53) u96 96) u124 124),Z1797,Z1797⟩,⟨Z2863,Z6954,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z330 71),(R Z4686 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1017 84),(R (R Z5296 u112 112) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1931,(R (R Z5770 u53 53) u112 112),Z1931,Z1931⟩,⟨Z3443,Z7302,Z3443,Z3443⟩⟩,⟨⟨Z489,(R Z4827 u96 96),Z489,Z489⟩,⟨(R Z1205 u20 20),(R Z5398 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2126 121),(R u61 (R Z6063 u28 28) 61),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3679,(R Z7691 u28 28),Z3679,Z3679⟩⟩,⟨⟨Z635,Z4941,Z635,Z635⟩,⟨(R u127 Z1592 127),(R Z5545 u29 29),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6759,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z4082⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4498 u53 53),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z869,(R Z5206 u124 124),Z869,Z869⟩,⟨Z1829,(R (R Z5684 u45 45) u120 120),Z1829,Z1829⟩,⟨(R u121 Z2963 121),Z7017,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4739,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1064,(R Z5329 u29 29),Z1064,Z1064⟩,⟨Z1977,(R (R (R Z5821 u45 45) u112 112) u124 124),Z1977,Z1977⟩,⟨Z3498,(R Z7409 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u107 Z529 107),(R Z4851 u45 45),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5433 u96 96),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2216 107),(R u61 Z6307 61),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3783,(R Z7750 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4967 u29 29),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5572 u29 29),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),Z6813,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4290,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z725 7),(R Z4995 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1741,(R (R Z5604 u53 53) u96 96),Z1741,Z1741⟩,⟨(R (R Z2661 u116 116) u123 123),Z6859,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z285,(R Z4578 u120 120),Z285,Z285⟩,⟨(R u84 Z906 84),Z5248,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1859,(R Z5714 u120 120),Z1859,Z1859⟩,⟨Z3333,(R Z7168 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z431 65),(R Z4782 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5355 u45 45),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2024,(R (R (R Z5850 u112 112) u120 120) u124 124),Z2024,Z2024⟩,⟨Z3574,(R Z7481 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z579,(R (R Z4885 u53 53) u112 112),Z579,Z579⟩,⟨Z1373,(R Z5499 u53 53),Z1373,Z1373⟩,⟨Z2259,(R (R u61 Z6623 61) u116 116),Z2259,Z2259⟩,⟨Z3868,(R Z7830 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4383 u29 29),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z774,(R Z5030 u45 45),Z774,Z774⟩,⟨Z1761,(R (R Z5632 u96 96) u112 112),Z1761,Z1761⟩,⟨Z2761,(R Z6907 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z308 7),(R Z4655 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z958,(R Z5274 u120 120),Z958,Z958⟩,⟨Z1908,(R Z5744 u120 120),Z1908,Z1908⟩,⟨Z3388,(R Z7253 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z477,(R Z4809 u53 53),Z477,Z477⟩,⟨(R u71 Z1165 71),Z5376,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2077 u112 112) u120 120),(R u61 Z5983 61),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3649,(R Z7625 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z597,Z4927,Z597,Z597⟩,⟨Z1487,(R (R Z5528 u29 29) u53 53),Z1487,Z1487⟩,⟨(R (R Z2346 u110 110) u125 125),Z6732,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R Z4023 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4447 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z823 1),(R (R Z5051 u53 53) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,(R Z5656 u112 112),Z1814,Z1814⟩,⟨(R u127 Z2868 127),Z6971,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4699 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5301 u124 124),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5775 u53 53),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3452,(R Z7341 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z493,(R Z4832 u96 96),Z493,Z493⟩,⟨(R u121 Z1265 121),Z5403,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R u61 Z6111 61),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3713,Z7713,Z3713,Z3713⟩⟩,⟨⟨(R Z646 u69 69),Z4946,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u127 Z1598 127),(R (R Z5549 u29 29) u124 124),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2535 121),(R Z6769 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4102⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4523 u45 45),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z883,(R Z5223 u29 29),Z883,Z883⟩,⟨Z1833,(R (R Z5690 u112 112) u120 120),Z1833,Z1833⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z7032 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4744 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1073 u69 69),(R Z5334 u29 29),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1987 7),(R (R Z5826 u45 45) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3519,Z7419,Z3519,Z3519⟩⟩,⟨⟨Z540,(R Z4856 u120 120),Z540,Z540⟩,⟨Z1322,(R Z5450 u53 53),Z1322,Z1322⟩,⟨(R u107 Z2222 107),(R u61 Z6323 61),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3825,(R (R Z7761 u28 28) u116 116),Z3825,Z3825⟩⟩,⟨⟨Z683,(R (R Z4972 u29 29) u112 112),Z683,Z683⟩,⟨(R u65 Z1700 65),(R (R Z5577 u29 29) u53 53),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6822,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,(R Z4223 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4299 u53 53),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z740 71),Z5006,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1749,(R (R Z5610 u96 96) u112 112),Z1749,Z1749⟩,⟨Z2667,(R Z6867 u116 116),Z2667,Z2667⟩⟩,⟨⟨Z289,(R (R Z4622 u45 45) u112 112),Z289,Z289⟩,⟨Z910,(R Z5256 u124 124),Z910,Z910⟩,⟨(R Z1867 u116 116),(R (R Z5728 u45 45) u53 53),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z3351,Z7195,Z3351,Z3351⟩⟩,⟨⟨Z450,Z4788,Z450,Z450⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5359 u53 53),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2038,(R (R Z5857 u53 53) u120 120),Z2038,Z2038⟩,⟨Z3613,(R Z7520 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z583,(R Z4890 u53 53),Z583,Z583⟩,⟨(R Z1389 u123 123),(R (R Z5511 u29 29) u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u107 Z2270 107),(R u61 Z6675 61),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3935,(R Z7851 u116 116),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4402 u29 29),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z780,(R Z5036 u112 112),Z780,Z780⟩,⟨Z1765,(R Z5638 u96 96),Z1765,Z1765⟩,⟨(R (R Z2769 u118 118) u125 125),Z6926,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4663 u112 112) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z999 84),(R Z5287 u45 45),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1919 u69 69),(R (R Z5750 u120 120) u124 124),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z3424,Z7273,Z3424,Z3424⟩⟩,⟨⟨Z481,(R Z4816 u29 29),Z481,Z481⟩,⟨(R u71 Z1172 71),(R Z5380 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2082 u112 112) u120 120),(R u61 Z6007 61),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3656,(R Z7641 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R Z621 u45 45),Z4932,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5534 u29 29) u45 45),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6741,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4463 u96 96) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z847 65),Z5197,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,(R Z5664 u45 45),Z1821,Z1821⟩,⟨Z2885,Z6976,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4714 u53 53) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1048 u29 29) u53 53),(R (R Z5310 u120 120) u124 124),(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨Z1954,(R Z5780 u120 120),Z1954,Z1954⟩,⟨Z3458,Z7378,Z3458,Z3458⟩⟩,⟨⟨(R Z517 u43 43),Z4838,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u121 Z1274 121),(R Z5408 u53 53),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2166,(R (R u61 Z6163 61) u116 116),Z2166,Z2166⟩,⟨Z3759,(R Z7735 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R Z651 u69 69),(R Z4950 u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5562 u29 29) u45 45) u53 53),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z6786,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4537 u53 53),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z888 u20 20),(R (R Z5228 u29 29) u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1837,(R Z5695 u120 120),Z1837,Z1837⟩,⟨(R u128 (R u127 Z3247 127) 128),(R Z7058 u28 28),(R u128 (R u127 Z3247 127) 128),(R u128 (R u127 Z3247 127) 128)⟩⟩,⟨⟨Z387,(R Z4749 u124 124),Z387,Z387⟩,⟨Z1077,(R (R Z5338 u29 29) u124 124),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R (R (R Z5832 u45 45) u53 53) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3530,(R Z7447 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z551,Z4862,Z551,Z551⟩,⟨(R Z1338 u122 122),(R Z5466 u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R u107 Z2236 107) u123 123),(R u61 (R Z6363 u28 28) 61),(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,⟨Z3830,(R Z7785 u116 116),Z3830,Z3830⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4977 u29 29) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1706,(R (R (R Z5582 u29 29) u53 53) u124 124),Z1706,Z1706⟩,⟨Z2613,Z6834,Z2613,Z2613⟩,(R Z4243 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4271,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z713 7),(R Z4985 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,(R (R Z5594 u53 53) u96 96),Z1724,Z1724⟩,⟨(R (R Z2635 u49 49) u59 59),(R Z6841 u28 28),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩⟩,⟨⟨Z262,(R Z4562 u112 112),Z262,Z262⟩,⟨Z897,(R (R Z5239 u45 45) u96 96),Z897,Z897⟩,⟨Z1846,(R (R Z5702 u53 53) u120 120),Z1846,Z1846⟩,⟨Z3319,Z7077,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),Z4774,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5346 u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R (R Z5840 u112 112) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3550,Z7463,Z3550,Z3550⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4876 u45 45) u112 112),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z5484 u45 45) u53 53),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2242,(R u61 Z6515 61),Z2242,Z2242⟩,⟨Z3859,Z7808,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4355 u53 53),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z749 71),(R Z5014 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,(R (R Z5615 u96 96) u124 124),Z1754,Z1754⟩,⟨Z2674,Z6875,Z2674,Z2674⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4634 u45 45) u53 53),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z940 u20 20),Z5263,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1893 u45 45),(R (R Z5734 u53 53) u112 112),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z3373,(R Z7205 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z461,Z4794,Z461,Z461⟩,⟨(R u7 Z1143 7),(R Z5366 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2047,(R (R Z5866 u120 120) u124 124),Z2047,Z2047⟩,⟨Z3619,Z7547,Z3619,Z3619⟩⟩,⟨⟨Z589,(R Z4896 u124 124),Z589,Z589⟩,⟨(R u84 Z1422 84),(R (R (R Z5518 u29 29) u96 96) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2332,Z6716,Z2332,Z2332⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4414 u29 29) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z806 u112 112),Z5042,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u107 Z1793 107),(R (R Z5644 u96 96) u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2832,(R Z6944 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z327 71),(R Z4681 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1008 84),(R Z5293 u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1924,(R (R Z5766 u45 45) u124 124),Z1924,Z1924⟩,⟨Z3437,(R Z7288 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z486,(R (R Z4822 u29 29) u53 53),Z486,Z486⟩,⟨Z1197,(R (R Z5394 u45 45) u120 120),Z1197,Z1197⟩,⟨(R u121 (R u107 Z2121 107) 121),(R u61 Z6043 61),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3674,(R Z7671 u116 116),Z3674,Z3674⟩⟩,⟨⟨Z629,(R Z4938 u29 29),Z629,Z629⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5540 u29 29) u124 124),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6753,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,(R Z4067 u29 29)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4486 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z856 65),Z5203,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,(R Z5681 u45 45),Z1826,Z1826⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6996 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4735,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1056,(R Z5324 u120 120),Z1056,Z1056⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5817 u45 45) u112 112),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3489,Z7404,Z3489,Z3489⟩⟩,⟨⟨(R u107 Z523 107),(R Z4846 u120 120),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1282,(R (R Z5415 u120 120) u124 124),Z1282,Z1282⟩,⟨(R Z2186 u122 122),(R u61 Z6271 61),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3778,(R Z7744 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z663,(R Z4962 u53 53),Z663,Z663⟩,⟨(R u1 Z1663 1),(R (R (R Z5568 u29 29) u53 53) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,(R Z6796 u28 28),Z2556,Z2556⟩,(R Z4199 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4283 u45 45),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z720 7),Z4991,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,(R (R Z5600 u45 45) u96 96),Z1734,Z1734⟩,⟨Z2655,(R (R Z6846 u28 28) u116 116),Z2655,Z2655⟩⟩,⟨⟨Z270,Z4570,Z270,Z270⟩,⟨(R u84 Z903 84),(R (R Z5244 u96 96) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1853,(R Z5710 u112 112),Z1853,Z1853⟩,⟨Z3325,Z7153,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z427 65),Z4779,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1105,(R (R Z5350 u96 96) u124 124),Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R (R Z5845 u112 112) u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3569,(R Z7472 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z574,(R (R Z4881 u45 45) u124 124),Z574,Z574⟩,⟨Z1369,(R (R Z5490 u53 53) u112 112),Z1369,Z1369⟩,⟨Z2256,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z2256,Z2256⟩,⟨Z3863,Z7823,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4377 u29 29),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z768,(R Z5018 u120 120),Z768,Z768⟩,⟨Z1758,(R (R (R Z5628 u45 45) u53 53) u96 96),Z1758,Z1758⟩,⟨Z2683,(R Z6883 u116 116),Z2683,Z2683⟩⟩,⟨⟨(R Z298 u69 69),(R Z4650 u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z948 84),Z5271,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1902,(R Z5740 u120 120),Z1902,Z1902⟩,⟨Z3384,Z7232,Z3384,Z3384⟩⟩,⟨⟨Z472,(R Z4800 u96 96),Z472,Z472⟩,⟨(R u71 Z1158 71),(R Z5371 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2053,(R u61 Z5963 61),Z2053,Z2053⟩,⟨Z3644,Z7613,Z3644,Z3644⟩⟩,⟨⟨Z594,Z4921,Z594,Z594⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5524 u29 29) u45 45),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6726,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R Z4018 u45 45)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4431 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5047 u53 53),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u107 Z1799 107),(R (R (R Z5650 u96 96) u120 120) u124 124),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2864,Z6955,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z331 71),(R Z4695 u53 53),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5298,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1937,(R (R Z5771 u112 112) u120 120),Z1937,Z1937⟩,⟨Z3445,(R Z7310 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z490,(R Z4828 u96 96),Z490,Z490⟩,⟨(R u84 Z1209 84),(R (R Z5399 u53 53) u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2128 121),(R u61 Z6083 61),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3689,(R Z7693 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z637,Z4942,Z637,Z637⟩,⟨(R u127 Z1594 127),(R Z5546 u29 29),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6760,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,(R Z4091 u45 45)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4502 u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z871,(R Z5215 u112 112),Z871,Z871⟩,⟨Z1830,(R (R Z5685 u45 45) u124 124),Z1830,Z1830⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7020 u116 116),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4740,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1067,(R Z5330 u29 29),Z1067,Z1067⟩,⟨(R u7 Z1981 7),(R Z5823 u45 45),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3500,Z7415,Z3500,Z3500⟩⟩,⟨⟨(R u107 Z532 107),(R Z4852 u112 112),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z5435 u45 45) u96 96),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u107 Z2217 107),(R u61 (R Z6311 u28 28) 61),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3784,(R (R Z7752 u28 28) u116 116),Z3784,Z3784⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4968 u29 29),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R (R Z5573 u29 29) u53 53),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6814,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4291,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z733 71),Z4996,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,(R (R Z5605 u96 96) u120 120),Z1743,Z1743⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z6861 u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨Z286,(R Z4579 u120 120),Z286,Z286⟩,⟨Z907,(R Z5250 u45 45),Z907,Z907⟩,⟨Z1862,(R Z5715 u124 124),Z1862,Z1862⟩,⟨Z3335,(R Z7178 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z436,(R Z4785 u29 29),Z436,Z436⟩,⟨(R Z1125 u118 118),(R Z5356 u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2030,(R Z5853 u53 53),Z2030,Z2030⟩,⟨Z3575,(R Z7484 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z580,(R (R Z4886 u112 112) u120 120),Z580,Z580⟩,⟨Z1375,(R (R Z5503 u53 53) u120 120),Z1375,Z1375⟩,⟨Z2260,(R u61 Z6639 61),Z2260,Z2260⟩,⟨Z3875,(R Z7844 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4389 u29 29) u45 45),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z777,(R (R Z5032 u45 45) u53 53),Z777,Z777⟩,⟨Z1762,(R (R (R Z5634 u53 53) u96 96) u112 112),Z1762,Z1762⟩,⟨Z2764,Z6913,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4658 u53 53) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z969,(R Z5275 u124 124),Z969,Z969⟩,⟨Z1909,(R Z5745 u124 124),Z1909,Z1909⟩,⟨Z3390,(R Z7254 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z478,(R (R Z4813 u29 29) u96 96),Z478,Z478⟩,⟨(R u71 Z1167 71),Z5377,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2078 u112 112),(R u61 (R Z5991 u28 28) 61),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3651,(R Z7628 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z598,(R Z4929 u45 45),Z598,Z598⟩,⟨Z1490,(R (R Z5529 u29 29) u120 120),Z1490,Z1490⟩,⟨Z2401,Z6733,Z2401,Z2401⟩,Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4451 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z840 65),(R (R Z5052 u53 53) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z5657,Z1818,Z1818⟩,⟨(R u127 Z2869 127),(R Z6972 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4702 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5304 u120 120),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5776 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3454,(R Z7356 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z499,(R (R Z4834 u53 53) u96 96),Z499,Z499⟩,⟨(R u121 Z1268 121),(R Z5404 u53 53),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R u61 (R Z6131 u28 28) 61),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3715,(R Z7721 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R Z647 u69 69),Z4947,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1600 u96 96),(R (R (R Z5559 u29 29) u45 45) u112 112),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2538 121),(R Z6777 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4103⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4526 u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z884,(R Z5224 u29 29),Z884,Z884⟩,⟨Z1834,(R (R Z5691 u112 112) u124 124),Z1834,Z1834⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7043 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4745,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1074 u69 69),(R Z5335 u29 29),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1990 7),(R (R Z5828 u45 45) u53 53),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3521,(R Z7421 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z546,(R Z4857 u124 124),Z546,Z546⟩,⟨Z1328,(R Z5456 u45 45),Z1328,Z1328⟩,⟨(R u107 Z2224 107),(R u61 Z6331 61),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3827,(R (R Z7764 u28 28) u116 116),Z3827,Z3827⟩⟩,⟨⟨Z689,(R Z4973 u29 29),Z689,Z689⟩,⟨(R u65 Z1701 65),(R (R Z5578 u29 29) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6823,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4303 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z742 71),(R Z5008 u53 53),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1750,(R Z5611 u96 96),Z1750,Z1750⟩,⟨Z2668,Z6869,Z2668,Z2668⟩⟩,⟨⟨Z290,(R Z4625 u45 45),Z290,Z290⟩,⟨Z915,Z5258,Z915,Z915⟩,⟨(R Z1868 u116 116),(R (R Z5729 u45 45) u120 120),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3352,Z7197,Z3352,Z3352⟩⟩,⟨⟨Z452,Z4789,Z452,Z452⟩,⟨(R u7 Z1135 7),(R Z5360 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,(R (R Z5858 u53 53) u124 124),Z2041,Z2041⟩,⟨Z3615,(R Z7523 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z585,(R Z4891 u120 120),Z585,Z585⟩,⟨(R Z1390 u123 123),(R (R (R Z5513 u29 29) u45 45) u96 96),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u107 Z2272 107),(R (R u61 Z6683 61) u116 116),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4403 u29 29),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z783,(R Z5037 u112 112),Z783,Z783⟩,⟨(R Z1787 u43 43),(R (R Z5639 u53 53) u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6934,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4666 u112 112) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1001 84),(R (R Z5288 u45 45) u53 53),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1920 u69 69),(R (R Z5761 u45 45) u112 112),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z3425,Z7274,Z3425,Z3425⟩⟩,⟨⟨Z482,(R (R Z4818 u29 29) u45 45),Z482,Z482⟩,⟨(R u71 Z1174 71),(R (R Z5390 u45 45) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R u61 Z6011 61),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3663,(R Z7647 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R Z624 u29 29) u45 45),(R Z4933 u53 53),(R (R Z624 u29 29) u45 45),(R (R Z624 u29 29) u45 45)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5535 u29 29) u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u107 Z2440 107),Z6742,(R u107 Z2440 107),(R u107 Z2440 107)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4474,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z849 65),Z5198,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z5665 u112 112),Z1822,Z1822⟩,⟨Z2888,Z6977,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4715 u53 53) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5314 u96 96),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1957,(R Z5781 u124 124),Z1957,Z1957⟩,⟨Z3469,(R Z7381 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R Z518 u43 43),Z4839,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 Z1276 121),(R Z5409 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,(R u61 (R Z6195 u28 28) 61),Z2171,Z2171⟩,⟨Z3760,(R Z7737 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z652,(R Z4953 u96 96),Z652,Z652⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5563 u29 29) u45 45) u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6788,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4539 u53 53),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z891 84),(R Z5229 u29 29),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1838,(R Z5696 u124 124),Z1838,Z1838⟩,⟨(R u127 Z3257 127),Z7068,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4768,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1079,(R Z5341 u96 96),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R (R (R Z5833 u45 45) u53 53) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3531,(R Z7449 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z553,Z4863,Z553,Z553⟩,⟨(R (R Z1339 u94 94) u122 122),Z5468,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R u107 Z2238 107) u123 123),(R u61 Z6371 61),(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,⟨Z3831,Z7798,Z3831,Z3831⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4979 u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1712,(R (R (R Z5584 u29 29) u120 120) u124 124),Z1712,Z1712⟩,⟨Z2620,Z6835,Z2620,Z2620⟩,(R Z4246 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4274,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z714 7),(R (R Z4987 u53 53) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R (R Z5595 u96 96) u120 120),Z1726,Z1726⟩,⟨(R (R Z2637 u49 49) u59 59),(R Z6843 u28 28),(R (R Z2637 u49 49) u59 59),(R (R Z2637 u49 49) u59 59)⟩⟩,⟨⟨Z267,(R Z4563 u112 112),Z267,Z267⟩,⟨Z899,(R (R Z5240 u96 96) u112 112),Z899,Z899⟩,⟨Z1848,(R (R Z5703 u53 53) u124 124),Z1848,Z1848⟩,⟨Z3321,(R Z7080 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),(R Z4776 u45 45),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5347 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R (R Z5841 u112 112) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3564,(R Z7466 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R Z571 u28 28),(R Z4877 u45 45),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5485 u45 45) u120 120),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2253,(R (R u61 Z6527 61) u116 116),Z2253,Z2253⟩,⟨Z3860,(R Z7810 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4359 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z751 71),Z5015,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,(R (R (R Z5625 u45 45) u96 96) u112 112),Z1755,Z1755⟩,⟨Z2677,(R Z6876 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4639 u45 45) u120 120),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z942 u20 20),(R Z5265 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1896 u45 45) u53 53),(R (R Z5736 u112 112) u124 124),(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨Z3375,Z7211,Z3375,Z3375⟩⟩,⟨⟨Z467,(R Z4795 u53 53),Z467,Z467⟩,⟨(R u7 Z1146 7),Z5367,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2048,(R (R (R Z5869 u53 53) u120 120) u124 124),Z2048,Z2048⟩,⟨Z3620,(R Z7550 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z590,(R (R Z4898 u53 53) u120 120),Z590,Z590⟩,⟨Z1423,(R (R (R Z5519 u29 29) u96 96) u124 124),Z1423,Z1423⟩,⟨Z2334,Z6719,Z2334,Z2334⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4415 u29 29) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z5043 u53 53),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1794,(R (R Z5645 u96 96) u124 124),Z1794,Z1794⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z6949 u28 28),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4682 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1010 84),(R (R Z5294 u53 53) u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1925,(R Z5768 u112 112),Z1925,Z1925⟩,⟨Z3439,(R Z7290 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z487,(R (R Z4823 u29 29) u120 120),Z487,Z487⟩,⟨Z1198,(R (R Z5395 u45 45) u124 124),Z1198,Z1198⟩,⟨(R u121 (R u107 Z2123 107) 121),(R u61 Z6047 61),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3675,Z7673,Z3675,Z3675⟩⟩,⟨⟨Z631,(R Z4939 u96 96),Z631,Z631⟩,⟨Z1590,(R (R Z5543 u29 29) u45 45),Z1590,Z1590⟩,⟨Z2463,(R Z6754 u28 28),Z2463,Z2463⟩,(R Z4071 u96 96)⟩⟩,⟨⟨⟨Z163,Z4490,Z163,Z163⟩,⟨Z859,(R Z5204 u53 53),Z859,Z859⟩,⟨Z1827,(R Z5682 u45 45),Z1827,Z1827⟩,⟨(R u121 Z2961 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4737 u29 29),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1058,(R (R Z5327 u29 29) u96 96),Z1058,Z1058⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R Z5819 u45 45) u53 53) u112 112),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3491,Z7406,Z3491,Z3491⟩⟩,⟨⟨Z525,(R Z4847 u124 124),Z525,Z525⟩,⟨Z1288,(R (R Z5427 u29 29) u53 53),Z1288,Z1288⟩,⟨(R (R Z2187 u110 110) u122 122),(R u61 Z6295 61),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3780,(R (R Z7746 u28 28) u116 116),Z3780,Z3780⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4963 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R (R (R Z5569 u29 29) u112 112) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6802,Z2560,Z2560⟩,(R Z4203 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4285 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z722 7),Z4992,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1739,(R (R Z5601 u96 96) u112 112),Z1739,Z1739⟩,⟨Z2658,Z6856,Z2658,Z2658⟩⟩,⟨⟨Z272,(R Z4574 u53 53),Z272,Z272⟩,⟨(R u84 Z904 84),(R (R Z5245 u96 96) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1855,Z5711,Z1855,Z1855⟩,⟨Z3326,(R Z7156 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z428 65),(R Z4780 u53 53),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1108,Z5352,Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R (R (R Z5847 u53 53) u112 112) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3570,(R Z7477 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z575,(R Z4883 u112 112),Z575,Z575⟩,⟨Z1370,(R Z5495 u53 53),Z1370,Z1370⟩,⟨Z2257,(R u61 Z6587 61),Z2257,Z2257⟩,⟨Z3864,(R Z7825 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4379 u29 29),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z770,(R Z5019 u124 124),Z770,Z770⟩,⟨Z1759,(R (R (R Z5629 u45 45) u96 96) u120 120),Z1759,Z1759⟩,⟨Z2757,(R Z6891 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z302 7),(R Z4651 u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z950 84),Z5272,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1903,(R Z5741 u124 124),Z1903,Z1903⟩,⟨Z3385,Z7244,Z3385,Z3385⟩⟩,⟨⟨Z473,(R Z4806 u112 112),Z473,Z473⟩,⟨(R u71 Z1161 71),(R Z5374 u45 45),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2057,(R u61 Z5967 61),Z2057,Z2057⟩,⟨Z3645,(R Z7616 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z595,(R Z4924 u96 96),Z595,Z595⟩,⟨Z1484,(R (R Z5525 u29 29) u112 112),Z1484,Z1484⟩,⟨(R (R Z2344 u110 110) u125 125),Z6727,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R Z4021 u112 112)⟩⟩,⟨⟨⟨Z87,(R (R Z4438 u45 45) u96 96),Z87,Z87⟩,⟨(R u1 Z814 1),(R Z5048 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1805 107),Z5653,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u127 Z2865 127),(R Z6957 u116 116),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4697 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5299 u53 53),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5772 u112 112) u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3446,(R Z7333 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z491,(R (R Z4830 u45 45) u96 96),Z491,Z491⟩,⟨(R u84 Z1220 84),(R (R Z5400 u112 112) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2136,(R u61 Z6087 61),Z2136,Z2136⟩,⟨Z3708,Z7698,Z3708,Z3708⟩⟩,⟨⟨Z641,(R Z4944 u45 45),Z641,Z641⟩,⟨(R u127 Z1595 127),(R (R Z5547 u29 29) u53 53),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2479 u64 64),(R Z6762 u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z4097⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4506 u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z873,Z5216,Z873,Z873⟩,⟨Z1831,(R Z5687 u112 112),Z1831,Z1831⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z7025 u116 116),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4741,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1070 u69 69),(R (R Z5332 u29 29) u45 45),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1984 7),(R (R Z5824 u45 45) u53 53),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3505,Z7416,Z3505,Z3505⟩⟩,⟨⟨(R u107 Z535 107),Z4853,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5437 u96 96),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2219 107),(R u61 Z6315 61),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3789,(R Z7755 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z679,(R Z4969 u29 29),Z679,Z679⟩,⟨(R u65 Z1695 65),(R (R Z5574 u29 29) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6816 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4294,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z736 71),(R Z4998 u53 53),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,(R (R Z5606 u96 96) u124 124),Z1744,Z1744⟩,⟨(R (R Z2664 u116 116) u123 123),Z6864,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨Z287,(R Z4582 u124 124),Z287,Z287⟩,⟨Z908,(R Z5251 u112 112),Z908,Z908⟩,⟨(R Z1865 u116 116),(R (R Z5725 u45 45) u112 112),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z3337,Z7189,Z3337,Z3337⟩⟩,⟨⟨Z440,(R Z4786 u96 96),Z440,Z440⟩,⟨(R (R Z1126 u94 94) u118 118),Z5357,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2033,(R Z5854 u120 120),Z2033,Z2033⟩,⟨Z3579,Z7485,Z3579,Z3579⟩⟩,⟨⟨Z581,(R (R Z4887 u112 112) u124 124),Z581,Z581⟩,⟨Z1381,(R (R Z5509 u29 29) u96 96),Z1381,Z1381⟩,⟨Z2261,(R (R u61 Z6647 61) u116 116),Z2261,Z2261⟩,⟨Z3881,(R Z7846 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4391 u29 29) u45 45),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z778,(R (R Z5033 u45 45) u120 120),Z778,Z778⟩,⟨Z1763,(R (R (R Z5635 u96 96) u112 112) u120 120),Z1763,Z1763⟩,⟨(R (R Z2766 u118 118) u125 125),Z6920,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4659 u53 53) u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z997 84),(R (R Z5285 u45 45) u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1911,(R (R Z5747 u53 53) u120 120),Z1911,Z1911⟩,⟨Z3413,Z7265,Z3413,Z3413⟩⟩,⟨⟨Z479,(R Z4814 u29 29),Z479,Z479⟩,⟨(R u71 Z1169 71),(R Z5378 u53 53),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2080 u112 112) u120 120),(R u61 Z5995 61),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3652,(R Z7630 u116 116),Z3652,Z3652⟩⟩,⟨⟨Z599,(R Z4930 u112 112),Z599,Z599⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5530 u29 29) u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),Z6735,(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩,Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4453 u53 53) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z843 65),(R (R Z5054 u120 120) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,(R Z5659 u53 53),Z1819,Z1819⟩,⟨(R Z2874 u120 120),Z6973,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4710 u53 53) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1023,(R Z5305 u124 124),Z1023,Z1023⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5777 u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3455,(R Z7359 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z514,(R (R Z4835 u96 96) u120 120),Z514,Z514⟩,⟨(R u121 Z1270 121),(R Z5405 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R u61 Z6135 61),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3754,Z7724,Z3754,Z3754⟩⟩,⟨⟨(R Z649 u69 69),(R Z4948 u53 53),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1614,(R (R Z5560 u29 29) u45 45),Z1614,Z1614⟩,⟨(R u121 Z2541 121),Z6780,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4107 u53 53)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4531,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z885 u20 20),(R Z5225 u29 29),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1835,Z5693,Z1835,Z1835⟩,⟨(R u128 (R u127 Z3245 127) 128),Z7048,(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4747 u53 53),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1075 u69 69),(R (R Z5336 u29 29) u53 53),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1992 7),(R (R Z5829 u45 45) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3524,Z7428,Z3524,Z3524⟩⟩,⟨⟨Z547,(R Z4860 u45 45),Z547,Z547⟩,⟨(R (R Z1336 u94 94) u122 122),Z5459,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u107 Z2226 107),(R u61 Z6335 61),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3828,Z7776,Z3828,Z3828⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4975 u29 29) u53 53),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1703 65),(R (R Z5579 u29 29) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6827 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R Z4237 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4306 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z745 71),(R Z5009 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1751,(R Z5612 u96 96),Z1751,Z1751⟩,⟨Z2669,Z6870,Z2669,Z2669⟩⟩,⟨⟨Z291,(R Z4627 u45 45),Z291,Z291⟩,⟨Z917,(R Z5260 u45 45),Z917,Z917⟩,⟨(R Z1869 u116 116),(R (R Z5730 u45 45) u124 124),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z3353,Z7198,Z3353,Z3353⟩⟩,⟨⟨Z453,(R Z4791 u45 45),Z453,Z453⟩,⟨(R u7 Z1137 7),(R Z5361 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2042,(R (R Z5860 u120 120) u124 124),Z2042,Z2042⟩,⟨Z3616,(R Z7526 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z586,(R Z4892 u124 124),Z586,Z586⟩,⟨(R Z1391 u123 123),(R (R (R Z5514 u29 29) u96 96) u112 112),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u107 Z2277 107),(R (R u61 Z6695 61) u116 116),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4405 u29 29) u53 53),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z785,(R (R Z5038 u53 53) u112 112),Z785,Z785⟩,⟨Z1788,(R (R Z5640 u96 96) u120 120),Z1788,Z1788⟩,⟨(R Z2771 u125 125),(R Z6936 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4667 u112 112) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1002 84),(R (R Z5289 u45 45) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1921 u69 69),(R Z5762 u45 45),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z3427,(R Z7276 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z483,(R (R Z4819 u29 29) u112 112),Z483,Z483⟩,⟨Z1182,(R Z5391 u45 45),Z1182,Z1182⟩,⟨(R u121 Z2115 121),(R u61 Z6015 61),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3665,(R (R Z7650 u28 28) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4934 u120 120),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1553,(R Z5536 u29 29),Z1553,Z1553⟩,⟨(R u127 Z2441 127),Z6743,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z4055⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4481 u45 45),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z851 65),(R Z5200 u45 45),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,(R Z5668 u53 53),Z1823,Z1823⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6980 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4722 u120 120) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1051,Z5317,Z1051,Z1051⟩,⟨Z1963,(R (R Z5783 u53 53) u120 120),Z1963,Z1963⟩,⟨Z3470,(R Z7393 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z519 u43 43),(R Z4842 u112 112),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1277 121),(R Z5410 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,(R u61 Z6199 61),Z2177,Z2177⟩,⟨Z3762,(R (R Z7739 u28 28) u116 116),Z3762,Z3762⟩⟩,⟨⟨Z653,Z4956,Z653,Z653⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5564 u29 29) u45 45) u124 124),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2548 121),Z6789,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4190⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4547 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z892 84),(R (R Z5231 u29 29) u53 53),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1840,(R Z5698 u53 53),Z1840,Z1840⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7069,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4770 u29 29),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1082,(R Z5342 u96 96),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R (R (R Z5835 u45 45) u120 120) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3533,(R (R Z7451 u28 28) u116 116),Z3533,Z3533⟩⟩,⟨⟨Z555,(R Z4864 u53 53),Z555,Z555⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5469 u53 53),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R u107 Z2239 107) u123 123),(R (R u61 Z6443 61) u116 116),(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,⟨Z3832,Z7799,Z3832,Z3832⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4980 u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1718,(R Z5588 u96 96),Z1718,Z1718⟩,⟨Z2623,(R Z6837 u116 116),Z2623,Z2623⟩,(R Z4247 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4275,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z716 7),(R (R Z4988 u96 96) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R (R Z5596 u96 96) u124 124),Z1729,Z1729⟩,⟨Z2651,(R Z6844 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z268,Z4566,Z268,Z268⟩,⟨(R u84 Z901 84),(R Z5241 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1849,(R (R Z5705 u120 120) u124 124),Z1849,Z1849⟩,⟨Z3322,(R Z7085 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R Z4777 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5348 u53 53) u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R (R Z5843 u53 53) u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3566,Z7469,Z3566,Z3566⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4879 u45 45) u53 53),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z5486 u45 45) u124 124),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2254,(R u61 (R Z6551 u28 28) 61),Z2254,Z2254⟩,⟨Z3861,(R Z7813 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4363 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z754,Z5016,Z754,Z754⟩,⟨Z1756,(R (R Z5626 u45 45) u96 96),Z1756,Z1756⟩,⟨Z2678,(R Z6879 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4642 u45 45) u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z945 84),(R Z5269 u45 45),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1899,Z5738,Z1899,Z1899⟩,⟨Z3376,(R Z7225 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z469,(R Z4796 u120 120),Z469,Z469⟩,⟨(R u7 Z1148 7),(R Z5369 u53 53),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2049,(R u61 Z5955 61),Z2049,Z2049⟩,⟨Z3632,(R Z7559 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z591,(R (R Z4899 u53 53) u124 124),Z591,Z591⟩,⟨(R u84 Z1428 84),(R Z5521 u29 29),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2336,(R Z6721 u28 28),Z2336,Z2336⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4422 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z5044 u120 120),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u107 Z1796 107),(R (R (R Z5647 u53 53) u96 96) u120 120),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u127 Z2862 127),Z6951,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4683 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1013 84),(R (R Z5295 u112 112) u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1928,(R Z5769 u112 112),Z1928,Z1928⟩,⟨Z3441,(R Z7297 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z488,(R (R Z4824 u29 29) u124 124),Z488,Z488⟩,⟨Z1202,(R Z5397 u112 112),Z1202,Z1202⟩,⟨(R u121 (R u107 Z2125 107) 121),(R u61 Z6059 61),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3677,(R Z7680 u116 116),Z3677,Z3677⟩⟩,⟨⟨Z632,Z4940,Z632,Z632⟩,⟨Z1591,(R (R Z5544 u29 29) u112 112),Z1591,Z1591⟩,⟨(R (R Z2475 u46 46) u64 64),Z6757,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z4079⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4494,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z864,(R Z5205 u120 120),Z864,Z864⟩,⟨Z1828,(R (R Z5683 u45 45) u53 53),Z1828,Z1828⟩,⟨(R u121 Z2962 121),Z7012,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4738 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1062,(R Z5328 u29 29),Z1062,Z1062⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R (R Z5820 u45 45) u112 112) u120 120),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3495,Z7407,Z3495,Z3495⟩⟩,⟨⟨(R u107 Z526 107),Z4849,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5431 u96 96),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2188 u110 110) u122 122),(R u61 Z6299 61),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3782,(R Z7749 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4966 u29 29) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R (R (R Z5570 u29 29) u112 112) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),Z6811,(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4287 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z723 7),(R Z4994 u45 45),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,(R Z5602 u96 96),Z1740,Z1740⟩,⟨(R (R Z2660 u116 116) u123 123),Z6858,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z284,(R Z4575 u53 53),Z284,Z284⟩,⟨(R u84 Z905 84),Z5247,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1857,(R Z5713 u53 53),Z1857,Z1857⟩,⟨Z3327,(R Z7165 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z430 65),(R Z4781 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1114,Z5353,Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R (R (R Z5848 u53 53) u112 112) u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3572,Z7480,Z3572,Z3572⟩⟩,⟨⟨Z576,(R Z4884 u112 112),Z576,Z576⟩,⟨Z1372,(R Z5496 u120 120),Z1372,Z1372⟩,⟨Z2258,(R (R u61 Z6595 61) u116 116),Z2258,Z2258⟩,⟨Z3866,(R Z7828 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4382 u29 29),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z771,(R (R Z5029 u45 45) u112 112),Z771,Z771⟩,⟨Z1760,(R (R (R Z5630 u45 45) u96 96) u124 124),Z1760,Z1760⟩,⟨Z2758,Z6905,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z306 7),(R Z4654 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z952 84),(R Z5273 u53 53),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1905,(R Z5743 u53 53),Z1905,Z1905⟩,⟨Z3386,(R Z7252 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z476,Z4808,Z476,Z476⟩,⟨(R u71 Z1163 71),(R Z5375 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2069,(R u61 Z5971 61),Z2069,Z2069⟩,⟨Z3647,Z7624,Z3647,Z3647⟩⟩,⟨⟨Z596,Z4926,Z596,Z596⟩,⟨Z1485,(R Z5526 u29 29),Z1485,Z1485⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6729 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R Z4022 u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z4439 u45 45) u96 96),Z88,Z88⟩,⟨(R u1 Z817 1),(R Z5049 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1808 107),(R Z5655 u45 45),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u127 Z2866 127),Z6966,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4698 u120 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5300 u120 120),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1947 u54 54),Z5774,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z3449,Z7337,Z3449,Z3449⟩⟩,⟨⟨Z492,(R (R Z4831 u96 96) u112 112),Z492,Z492⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5401 u112 112) u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R u61 Z6095 61) u116 116),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3710,Z7708,Z3710,Z3710⟩⟩,⟨⟨Z644,(R Z4945 u112 112),Z644,Z644⟩,⟨(R u127 Z1597 127),(R (R Z5548 u29 29) u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6764,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z4099⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4515,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z882,(R Z5218 u53 53),Z882,Z882⟩,⟨Z1832,(R (R Z5689 u53 53) u112 112),Z1832,Z1832⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z7029 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4743 u45 45),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1072 u69 69),(R (R Z5333 u29 29) u112 112),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1986 7),(R (R Z5825 u45 45) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3517,Z7418,Z3517,Z3517⟩⟩,⟨⟨(R u107 Z538 107),(R Z4855 u53 53),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1317,(R (R Z5439 u53 53) u96 96),Z1317,Z1317⟩,⟨(R u107 Z2220 107),(R u61 Z6319 61),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3823,(R (R Z7757 u28 28) u116 116),Z3823,Z3823⟩⟩,⟨⟨Z680,(R (R Z4971 u29 29) u45 45),Z680,Z680⟩,⟨(R u65 Z1698 65),(R (R Z5575 u29 29) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,(R Z6819 u28 28),Z2596,Z2596⟩,(R Z4221 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4297 u53 53),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z739 71),(R Z5005 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,(R (R Z5609 u45 45) u96 96),Z1746,Z1746⟩,⟨(R Z2665 u123 123),Z6865,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z288,(R (R Z4621 u45 45) u112 112),Z288,Z288⟩,⟨Z909,(R Z5254 u53 53),Z909,Z909⟩,⟨Z1866,(R Z5726 u45 45),Z1866,Z1866⟩,⟨Z3339,(R Z7192 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z446,Z4787,Z446,Z446⟩,⟨(R (R Z1127 u94 94) u118 118),Z5358,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2036,(R Z5855 u124 124),Z2036,Z2036⟩,⟨Z3611,(R Z7510 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z582,Z4889,Z582,Z582⟩,⟨Z1384,(R (R Z5510 u29 29) u96 96),Z1384,Z1384⟩,⟨Z2262,(R (R u61 Z6667 61) u116 116),Z2262,Z2262⟩,⟨Z3899,(R Z7848 u116 116),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4399 u29 29),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z779,(R (R Z5034 u45 45) u124 124),Z779,Z779⟩,⟨Z1764,(R (R (R Z5636 u96 96) u112 112) u124 124),Z1764,Z1764⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6922 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4662 u112 112) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z998 84),(R Z5286 u45 45),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1914,(R (R Z5748 u53 53) u124 124),Z1914,Z1914⟩,⟨Z3422,(R Z7270 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z480,(R Z4815 u29 29),Z480,Z480⟩,⟨(R u71 Z1171 71),(R Z5379 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2081 u112 112) u120 120),(R u61 Z6003 61),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3653,Z7636,Z3653,Z3653⟩⟩,⟨⟨(R Z620 u29 29),Z4931,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5532 u29 29),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u107 Z2438 107),(R Z6738 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,(R Z4034 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4455 u53 53) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z845 65),(R Z5194 u29 29),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,(R Z5661 u124 124),Z1820,Z1820⟩,⟨Z2884,Z6975,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4711 u53 53) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1044 u29 29),(R (R Z5308 u53 53) u124 124),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1951,(R Z5779 u53 53),Z1951,Z1951⟩,⟨Z3456,(R (R Z7360 u28 28) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4836 u96 96) u124 124),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1271 121),(R Z5406 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,(R u61 Z6143 61),Z2164,Z2164⟩,⟨Z3756,(R Z7730 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R Z650 u69 69),(R Z4949 u120 120),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5561 u29 29) u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6783 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4111 u120 120)⟩⟩,⟨⟨⟨Z189,Z4535,Z189,Z189⟩,⟨(R Z887 u20 20),(R (R Z5227 u29 29) u45 45),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1836,(R Z5694 u53 53),Z1836,Z1836⟩,⟨(R u128 (R u127 Z3246 127) 128),(R Z7051 u116 116),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4748 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1076,(R (R Z5337 u29 29) u120 120),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R (R Z5830 u45 45) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3528,Z7440,Z3528,Z3528⟩⟩,⟨⟨Z548,(R Z4861 u112 112),Z548,Z548⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5460 u53 53),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u107 Z2233 107),(R (R u61 Z6343 61) u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3829,Z7777,Z3829,Z3829⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4976 u29 29) u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R (R (R Z5581 u29 29) u53 53) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6832,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,(R Z4239 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4350,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z746 71),(R Z5010 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,(R (R Z5613 u53 53) u96 96),Z1752,Z1752⟩,⟨Z2671,(R Z6872 u116 116),Z2671,Z2671⟩⟩,⟨⟨Z292,(R Z4630 u45 45),Z292,Z292⟩,⟨Z935,(R Z5261 u112 112),Z935,Z935⟩,⟨(R Z1870 u116 116),(R Z5732 u112 112),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z3355,(R Z7200 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z456,(R Z4792 u112 112),Z456,Z456⟩,⟨(R u7 Z1139 7),Z5363,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,(R (R Z5863 u53 53) u120 120),Z2044,Z2044⟩,⟨Z3617,(R (R Z7529 u28 28) u116 116),Z3617,Z3617⟩⟩,⟨⟨Z587,(R Z4894 u53 53),Z587,Z587⟩,⟨(R Z1392 u123 123),(R (R Z5515 u29 29) u96 96),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2283,Z6713,Z2283,Z2283⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4409 u29 29) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z795,(R (R Z5039 u112 112) u120 120),Z795,Z795⟩,⟨(R Z1790 u43 43),(R (R Z5641 u96 96) u124 124),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2825,Z6941,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),Z4674,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1004 84),(R (R Z5290 u45 45) u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1922 u69 69),(R (R Z5764 u45 45) u53 53),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z3428,Z7284,Z3428,Z3428⟩⟩,⟨⟨Z484,(R Z4820 u29 29),Z484,Z484⟩,⟨Z1186,(R Z5392 u45 45),Z1186,Z1186⟩,⟨(R u121 Z2117 121),(R (R u61 Z6023 61) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3670,Z7667,Z3670,Z3670⟩⟩,⟨⟨Z626,(R Z4935 u124 124),Z626,Z626⟩,⟨Z1558,(R (R Z5538 u29 29) u53 53),Z1558,Z1558⟩,⟨(R u127 Z2443 127),(R Z6746 u116 116),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z4058⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4482 u45 45),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z853 65),(R Z5201 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,(R Z5670 u124 124),Z1824,Z1824⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6990 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4723 u120 120) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1053,(R Z5319 u45 45),Z1053,Z1053⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5784 u53 53) u124 124),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3471,Z7398,Z3471,Z3471⟩⟩,⟨⟨Z520,Z4843,Z520,Z520⟩,⟨(R u121 Z1279 121),(R (R Z5412 u53 53) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2183 u110 110) u122 122),(R u61 Z6247 61),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3763,(R Z7741 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z654,(R Z4958 u45 45),Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5566 u29 29) u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z6791 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4191⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4558 u45 45),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z894 84),(R (R Z5233 u29 29) u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1842,(R Z5699 u120 120),Z1842,Z1842⟩,⟨Z3317,(R Z7072 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),(R Z4771 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1088,(R (R Z5344 u45 45) u96 96),Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R Z5838 u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3534,(R Z7459 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z557,(R Z4865 u120 120),Z557,Z557⟩,⟨Z1341,(R (R Z5481 u45 45) u112 112),Z1341,Z1341⟩,⟨(R (R u107 Z2240 107) u123 123),(R u61 (R Z6455 u28 28) 61),(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,⟨Z3854,Z7800,Z3854,Z3854⟩⟩,⟨⟨(R u7 Z707 7),(R Z4981 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1720,(R (R Z5590 u45 45) u96 96),Z1720,Z1720⟩,⟨Z2632,(R Z6839 u28 28),Z2632,Z2632⟩,(R Z4259 u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32948 ok32948)
