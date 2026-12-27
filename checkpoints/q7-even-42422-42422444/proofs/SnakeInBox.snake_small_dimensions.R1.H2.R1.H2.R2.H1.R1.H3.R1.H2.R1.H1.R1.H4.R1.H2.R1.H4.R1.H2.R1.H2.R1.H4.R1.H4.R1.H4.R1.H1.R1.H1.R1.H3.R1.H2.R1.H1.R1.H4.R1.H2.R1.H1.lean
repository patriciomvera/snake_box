import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s39349 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195163) (lf 7453250299084138692628) (lf 57349)) (node (lf 15101075601) (lf 105559827677195) (lf 15101075601) (lf 15101075601)) (node (lf 12953575599) (lf 9150548925446248644652) (lf 12953575599) (lf 12953575599)) (node (lf 999920078253867162) (lf 1117021358502264932) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 13490004101) (lf 3211601) (lf 6494019617145101828134) (lf 13490004101)) (node (lf 15637815433) (lf 128651921014884) (lf 15637815433) (lf 15637815433)) (node (lf 98531217785703672605851654) (lf 7896161326730020814902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65428391780423) (lf 1103496268921569316) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 9731940489) (lf 116557561364504) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 963875879145439256) (lf 16040468655) (lf 16040468655)) (node (lf 121509793849541) (lf 981890279399964736) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943847) (lf 6124985639985762959368) (lf 16040943847) (lf 16040943847))) (node (node (lf 1677893641) (lf 94567329038380) (lf 1677893641) (lf 1677893641)) (node (lf 105015642841255) (lf 819740901605031964) (lf 105015642841255) (lf 105015642841255)) (node (lf 8043744303020015894674) (lf 8043744303011894837332) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007229) (lf 7231790286609372577804) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1335429) (lf 3309863) (lf 828753600967917590) (lf 1335429)) (node (lf 12013887651) (lf 963882479503720524) (lf 12013887651) (lf 12013887651)) (node (lf 12953575613) (lf 819754094939258932) (lf 12953575613) (lf 12953575613)) (node (lf 12913153249393756520526) (lf 1103492968507588616) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 81000834017446539126980612) (lf 3211615) (lf 7010555475006696325162) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 1117021359777448042) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729796874309) (lf 1035927976699265078) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454243941) (lf 134702523826218) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013707411) (lf 774704900767711243) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 1053954470104891416) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449747535) (lf 9150539933640156676168) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 8559964864919107715080) (lf 974899) (lf 974899))) (node (node (lf 6862900449933387776138) (lf 98965107114036) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136902151184567) (lf 954848889621086236) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232641470535) (lf 1053958868151599188) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105593) (lf 828747003226963980) (lf 2105593) (lf 2105593)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 828752501724708890) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 116557561495636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5570617411) (lf 8043735278220454035508) (lf 5570617411) (lf 5570617411)) (node (lf 14967070879) (lf 1103496267310956556) (lf 14967070879) (lf 14967070879))) (node (node (lf 253969) (lf 3309935) (lf 1044942878038360132) (lf 253969)) (node (lf 3288703013) (lf 900814488306286616) (lf 3288703013) (lf 3288703013)) (node (lf 127556839309448) (lf 954865383100809274) (lf 127556839309448) (lf 127556839309448)) (node (lf 136355080093896) (lf 16443179078) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 83418980840614172431630340) (lf 1008892084880637963) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550856883) (lf 117655261069336) (lf 12550856883) (lf 12550856883)) (node (lf 101553310987325458780586000) (lf 1117002666804543560) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 7231916385199915925512) (lf 2040053) (lf 2040053))) (node (node (lf 103914386186381) (lf 100062269456395) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911276715) (lf 1053928082228723740) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120967255) (lf 1035945568885309526) (lf 8120967255) (lf 8120967255)) (node (lf 3449251) (lf 765688907164893196) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 6272640672762163413028) (lf 13221798021)) (node (lf 11208532105) (lf 119856096378970) (lf 11208532105) (lf 11208532105)) (node (lf 112713432342723) (lf 1035926877858742324) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007363) (lf 1103472078725873686) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433739) (lf 3383707) (lf 1044946171204288582) (lf 1433739)) (node (lf 846771849111306380) (lf 1116991671687872536) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8634004080183119200394) (lf 1116994970223247418) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 925803) (lf 1103509465611436106) (lf 925803) (lf 925803))) (node (node (lf 30238650343447) (lf 918828887084204043) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 128650377510936) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008921229187940496) (lf 8634058123372137234508) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023607) (lf 936823494653034504) (lf 2023607) (lf 2023607))) (node (node (lf 1302683) (lf 981886979388424203) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 900814490185564204) (lf 12685058221) (lf 12685058221)) (node (lf 12691900401952093700120) (lf 1117012562409193562) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3244303) (lf 8560199054298754662412) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548869) (lf 3375389) (lf 936849887495585812) (lf 548869)) (node (lf 1008911880251736208) (lf 954873081225707592) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12819325111) (lf 1008900882047959084) (lf 12819325111) (lf 12819325111)) (node (lf 15101305051) (lf 1117021358502314090) (lf 15101305051) (lf 15101305051))) (node (node (lf 106507) (lf 3391829) (lf 855785095410728998) (lf 106507)) (node (lf 1044931881714614408) (lf 7517011979) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1646665) (lf 9150539923744552026166) (lf 1646665) (lf 1646665)) (node (lf 128108608643239) (lf 1103475378334548006) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1187977) (lf 123154362794008) (lf 1187977) (lf 1187977)) (node (lf 12819226791) (lf 954873077803057176) (lf 12819226791) (lf 12819226791)) (node (lf 114912724033677) (lf 1053947873035321408) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943791) (lf 666607516339306504) (lf 16040943791) (lf 16040943791))) (node (node (lf 50031738724379) (lf 837768490630152203) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322663) (lf 864776897073512476) (lf 135802505322663) (lf 135802505322663)) (node (lf 1531270608053633044) (lf 8634040113371674230868) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17248936159) (lf 8191020978444014092300) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 1597575) (lf 3244331) (lf 792716002487304214) (lf 1597575)) (node (lf 55528894275619) (lf 112159246647372) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575601) (lf 864790091213045812) (lf 12953575601) (lf 12953575601)) (node (lf 123710025195735) (lf 1103512759717183496) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 112710479126669) (lf 3514795) (lf 1044936280029069354) (lf 112710479126669)) (node (lf 129205167055019) (lf 136348770959472) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729259970569) (lf 1035927977370370102) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243913) (lf 1103503965905731626) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14161207443) (lf 810733704162213916) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 981901273039798296) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989319) (lf 963880278936961096) (lf 6375989319) (lf 6375989319)) (node (lf 1666396739890462770) (lf 6272631650169745866760) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1286173) (lf 1116991672963498036) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 963856088875843612) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068439) (lf 9150621005030519259220) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249018049) (lf 6272631652368769122316) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 828753601236353050) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 1117009264881107028) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14161633475) (lf 9150539922645040398388) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 1103472078591655956) (lf 1843297) (lf 1843297))) (node (node (lf 385035) (lf 3391859) (lf 130854232637510) (lf 385035)) (node (lf 103915728511147) (lf 1008900880973791256) (lf 103915728511147) (lf 103915728511147)) (node (lf 58829979623499) (lf 963872582355566650) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 134705745166440) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117110136283283) (lf 1116978478555529244) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 1117012562409111576) (lf 12550824083) (lf 12550824083)) (node (lf 114912858317001) (lf 9150639012831959007304) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147495) (lf 101164197134344) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832345237) (lf 100064618741814) (lf 14832345237) (lf 14832345237)) (node (lf 855787295844221098) (lf 810742497637990444) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120885273) (lf 1035945569556414550) (lf 8120885273) (lf 8120885273)) (node (lf 3227913) (lf 7010555458514021908492) (lf 3227913) (lf 3227913)))) (node (node (node (lf 319495) (lf 3342661) (lf 828755800930730020) (lf 319495)) (node (lf 15637815463) (lf 1053962168901124186) (lf 15637815463) (lf 15637815463)) (node (lf 112713432342661) (lf 1116991671688364084) (lf 112713432342661) (lf 112713432342661)) (node (lf 1053968771877191842) (lf 134700241305622) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 1695879) (lf 94567060045848) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 100062269456408) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 918839883811356736) (lf 1679437) (lf 1679437)) (node (lf 925797) (lf 1103509466953613406) (lf 925797) (lf 925797))) (node (node (lf 84023517546404981246148614) (lf 954857688331354156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 7527046286976412385308) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 8634085144969901506636) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 7674755336560062316552) (lf 2039929) (lf 2039929))) (node (node (lf 10671579287) (lf 1053944574500093963) (lf 10671579287) (lf 10671579287)) (node (lf 1564735) (lf 918828888695078956) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275530) (lf 9150639022727563657306) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 828744804740546580) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548875) (lf 3490077) (lf 999880487445512212) (lf 548875)) (node (lf 2617548835) (lf 1008916277022687304) (lf 2617548835) (lf 2617548835)) (node (lf 12819292319) (lf 94565517000748) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 1103472077786349576) (lf 15101305045) (lf 15101305045))) (node (node (lf 1155211) (lf 3277145) (lf 936849888703545382) (lf 1155211)) (node (lf 1400875) (lf 136348770959460) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 963870383332311094) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941351) (lf 1103489671985922086) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1712273) (lf 6711083019) (lf 1712273) (lf 1712273)) (node (lf 62126769446959) (lf 1053952271081603096) (lf 62126769446959) (lf 62126769446959)) (node (lf 936861435992506508) (lf 1116998268758130752) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856913489) (lf 8559955857719852957704) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 85232590957989897410068490) (lf 954862086109429812) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925158) (lf 900805694897848348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364884) (lf 981901274516242516) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577847487) (lf 6272568601973985820684) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1335443) (lf 3244337) (lf 1044936278686892054) (lf 1335443)) (node (lf 11611185315) (lf 1117004867103031372) (lf 11611185315) (lf 11611185315)) (node (lf 12953526449) (lf 900818889037381684) (lf 12953526449) (lf 12953526449)) (node (lf 123710025162959) (lf 1103473177566429196) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 112711552835717) (lf 3178857) (lf 855780690921766960) (lf 112711552835717)) (node (lf 8633913991695816810634) (lf 963856087935844376) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7047028745) (lf 900822186766958650) (lf 7047028745) (lf 7047028745)) (node (lf 66527500738633) (lf 1103489672657010736) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1220629) (lf 864776894657298443) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 1053958868151468056) (lf 3691421747) (lf 3691421747)) (node (lf 14966989007) (lf 981894677446475848) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 7674584199774221926408) (lf 2007219) (lf 2007219))) (node (node (lf 1279038238836817932) (lf 864791188308672523) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576115755) (lf 981870487385358364) (lf 34638576115755) (lf 34638576115755)) (node (lf 135254360342678) (lf 8486484176279750525014) (lf 135254360342678) (lf 135254360342678)) (node (lf 3195139) (lf 8781388846397831544844) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3244351) (lf 792718201510559770) (lf 10000343173)) (node (lf 12282355879) (lf 117656804687958) (lf 12282355879) (lf 12282355879)) (node (lf 46734412161093) (lf 981883681524891700) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321425) (lf 134702523645972) (lf 15101321425) (lf 15101321425))) (node (node (lf 647215) (lf 3408249) (lf 1044957171689521246) (lf 647215)) (node (lf 103915460059277) (lf 1116987273641295896) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410416455883) (lf 1008908577824047162) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962027) (lf 134703328313412) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117110136283269) (lf 819749699241558060) (lf 117110136283269) (lf 117110136283269)) (node (lf 169328347856932) (lf 123152819290136) (lf 169328347856932) (lf 169328347856932)) (node (lf 114912724066449) (lf 954875278705459276) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986798647) (lf 855758700689211400) (lf 7986798647) (lf 7986798647))) (node (node (lf 8117414155484147122316) (lf 900822184887795723) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 855786745484361882) (lf 819749697698054188) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120868937) (lf 1117010363386036310) (lf 8120868937) (lf 8120868937)) (node (lf 3178765) (lf 909828289194442764) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1368199) (lf 3260743) (lf 8560054952304818077732) (lf 1368199)) (node (lf 12416589989) (lf 123152013983755) (lf 12416589989) (lf 12416589989)) (node (lf 7822338331541218279556) (lf 9150422830154240180278) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 1103473179177041956) (lf 7047258149) (lf 7047258149))) (node (node (lf 7600842271574581133446) (lf 98965375057944) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 954865381221548056) (lf 4228243499) (lf 4228243499)) (node (lf 42336231399437) (lf 8634031095177303195712) (lf 42336231399437) (lf 42336231399437)) (node (lf 827437) (lf 6051162634893771505672) (lf 827437) (lf 827437))) (node (node (lf 819742003734659206) (lf 981879282806915083) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091763) (lf 9150359765465805717532) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698586323) (lf 1053954470105088076) (lf 14698586323) (lf 14698586323)) (node (lf 9445854497302812360888) (lf 5534689831825006821388) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14966579351) (lf 1116994971498381370) (lf 14966579351) (lf 14966579351)) (node (lf 11732417495893935505438) (lf 8265096202707324796972) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12765570287405265141786) (lf 123152819322976) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326229) (lf 6051225691885624573972) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 6272631657866327261206) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 109960223391816) (lf 11476967587) (lf 11476967587)) (node (lf 21475369022) (lf 1053936878321745964) (lf 21475369022) (lf 21475369022)) (node (lf 14832803997) (lf 134702523547656) (lf 14832803997) (lf 14832803997))) (node (node (lf 1155085) (lf 3440987) (lf 882796791127900198) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1117019160485757030) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047028807) (lf 8634058111277509328950) (lf 7047028807) (lf 7047028807)) (node (lf 1108013067185963174) (lf 1103503965637296166) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1812111379) (lf 9060614168) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 963882476215304216) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1695823) (lf 7896161336625625464904) (lf 1695823) (lf 1695823)) (node (lf 7584161841) (lf 7231799291609604079624) (lf 7584161841) (lf 7584161841))) (node (node (lf 120407060603027) (lf 963869282075574283) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 9150503880653881835548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 8634085149367948017748) (lf 1761367) (lf 1761367)) (node (lf 140753999085758) (lf 6051225687487578062860) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1089541) (lf 3391797) (lf 936831191234428950) (lf 1089541)) (node (lf 12148056197) (lf 981901273039798283) (lf 12148056197) (lf 12148056197)) (node (lf 1597507) (lf 918833286741590068) (lf 1597507) (lf 1597507)) (node (lf 122610245099727) (lf 1103486371706159116) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 7527046280383705464964) (lf 3457387) (lf 1044939579503476798) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 1053928081825431576) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 918836586081779770) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 1103503966308384816) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 29139004465157) (lf 954848892238331932) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282405043) (lf 1008923970718318616) (lf 12282405043) (lf 12282405043)) (node (lf 16040845519) (lf 9150593976835685220424) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 8191102041038283653128) (lf 1859795) (lf 1859795))) (node (node (lf 12684861595) (lf 963870381587218443) (lf 12684861595) (lf 12684861595)) (node (lf 1414164371814563866) (lf 1053928081826021404) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 5839167561) (lf 1008923970986836054) (lf 5839167561) (lf 5839167561)) (node (lf 3318163) (lf 7453232280287582666764) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3375425) (lf 1044936278955327514) (lf 11074117765)) (node (lf 127005875298467) (lf 1117010364392734806) (lf 127005875298467) (lf 127005875298467)) (node (lf 97926090784102505085681668) (lf 1035926877187637300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942032) (lf 1103492969312894996) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1302673) (lf 3539321) (lf 936856480001867844) (lf 1302673)) (node (lf 103915460010125) (lf 981883680853491736) (lf 103915460010125) (lf 103915460010125)) (node (lf 129206509461699) (lf 102262098395194) (lf 129206509461699) (lf 129206509461699)) (node (lf 130857656139946) (lf 134705073340486) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 954862087049461892) (lf 837764098019508268) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517816152213) (lf 7517011992) (lf 99517816152213) (lf 99517816152213)) (node (lf 8265082710607389065360) (lf 963882477960216652) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130775) (lf 7674728314962298044424) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375596059) (lf 954865384912748602) (lf 6375596059) (lf 6375596059)) (node (lf 12685107357) (lf 9150422824656682041388) (lf 12685107357) (lf 12685107357)) (node (lf 6510157849) (lf 1008926170815397978) (lf 6510157849) (lf 6510157849)) (node (lf 3293453) (lf 909804095509413900) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760533807327459983364) (lf 3195211) (lf 855785095276511268) (lf 79791760533807327459983364)) (node (lf 15637880997) (lf 1117015862219309152) (lf 15637880997) (lf 15637880997)) (node (lf 954875284611965060) (lf 900819988549009462) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1892455) (lf 1103486373316771876) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 109960491499544) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 102262098051096) (lf 7449600047) (lf 7449600047)) (node (lf 5167947789) (lf 8634040102376557953088) (lf 5167947789) (lf 5167947789)) (node (lf 110620845065368920025317422) (lf 630578719320277000) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7896026205551422750854) (lf 94567328940076) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091735) (lf 810733702350274588) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134467) (lf 9150621000632472748108) (lf 14430134467) (lf 14430134467)) (node (lf 2105589) (lf 6272559594774731063308) (lf 2105589) (lf 2105589))) (node (node (lf 15101075615) (lf 963875879145439243) (lf 15101075615) (lf 15101075615)) (node (lf 106115691405471) (lf 8265105209906579554348) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245066955) (lf 1053968763756265572) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 7453178241490100633620) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 90117) (lf 3244315) (lf 828759098391920660) (lf 90117)) (node (lf 105563720745104) (lf 1053947873035026443) (lf 105563720745104) (lf 105563720745104)) (node (lf 12953575583) (lf 981879283478380588) (lf 12953575583) (lf 12953575583)) (node (lf 999920078253801626) (lf 136347495825508) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 13490069641) (lf 3244369) (lf 828755801064947750) (lf 13490069641)) (node (lf 15637880969) (lf 128649974808587) (lf 15637880969) (lf 15637880969)) (node (lf 98531217821732469624815622) (lf 954863183272247350) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808136231) (lf 1103503965503078436) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187981) (lf 117656804573208) (lf 1187981) (lf 1187981)) (node (lf 11745452199) (lf 1008911876090232856) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 1008911876358930496) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411994831) (lf 6493920521460625080328) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1269787) (lf 1116987274648551468) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 9150404801462079504412) (lf 105015642841239) (lf 105015642841239)) (node (lf 1744981) (lf 8265105231896812109908) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 666609715362562060) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1597573) (lf 3326247) (lf 6494019608349008805910) (lf 1597573)) (node (lf 15235113123) (lf 981896874993221643) (lf 15235113123) (lf 15235113123)) (node (lf 106115691389105) (lf 819754095744565300) (lf 106115691389105) (lf 106115691389105)) (node (lf 105784551419033653416149022) (lf 1103496267042521096) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 81000834017453136196747268) (lf 3277151) (lf 792726997603581994) (lf 81000834017453136196747268)) (node (lf 102815948431523) (lf 136347495825415) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120437257) (lf 1053942375477182518) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755045) (lf 1103489672254357546) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161191059) (lf 774704907143184412) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 112157702848536) (lf 12953460911) (lf 12953460911)) (node (lf 5302214727) (lf 8265105225299742343240) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 828747002958528520) (lf 811091) (lf 811091))) (node (node (lf 8043492070650799079562) (lf 98963563118603) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622839) (lf 8634031075386093895708) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907527) (lf 116555749556308) (lf 65427317907527) (lf 65427317907527)) (node (lf 2105569) (lf 693631313126834188) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 738675005982015514) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 1053958868151468043) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13624713411) (lf 8265096207105371308084) (lf 13624713411) (lf 13624713411)) (node (lf 14967038159) (lf 1103509461450686476) (lf 14967038159) (lf 14967038159))) (node (node (lf 385041) (lf 3342703) (lf 114361557975110) (lf 385041)) (node (lf 3288702989) (lf 918828887084204056) (lf 3288702989) (lf 3288702989)) (node (lf 127557309112456) (lf 9150539925943575281722) (lf 127557309112456) (lf 127557309112456)) (node (lf 1925227) (lf 134703731900490) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840616371454885892) (lf 85770967482396) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12282388643) (lf 1117010363385823256) (lf 12282388643) (lf 12282388643)) (node (lf 101553901283135817486237712) (lf 1035937872975020104) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007253) (lf 792708305905909768) (lf 2007253) (lf 2007253))) (node (node (lf 121506572230797) (lf 100064887078966) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015911276699) (lf 1116978477548830748) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510272537) (lf 1053959967663226966) (lf 6510272537) (lf 6510272537)) (node (lf 3383707) (lf 7453250294686092181516) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3547567) (lf 828753601907441700) (lf 1105927)) (node (lf 15637733541) (lf 1035947770123173978) (lf 15637733541) (lf 15637733541)) (node (lf 117111478853827) (lf 9150620987438333214772) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007331) (lf 1103473178237517846) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695883) (lf 85770966892568) (lf 999913472794427462) (lf 1695883)) (node (lf 846773498580074636) (lf 954863182198259736) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8634058124478226456714) (lf 7822320312737077985344) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 876645) (lf 1103512764146368586) (lf 876645) (lf 876645))) (node (node (lf 47832447000599) (lf 918828891312324652) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 1117021358502264856) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 981896876469731404) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 999873890375745544) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302679) (lf 1008908580441292858) (lf 1302679) (lf 1302679)) (node (lf 12685058205) (lf 900814490990870572) (lf 12685058205) (lf 12685058205)) (node (lf 12691900407449786056728) (lf 8634112174264247173210) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3260687) (lf 8781559983183671934988) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155655) (lf 3391773) (lf 999900282278887444) (lf 155655)) (node (lf 123158188507280) (lf 963880280480464968) (lf 123158188507280) (lf 123158188507280)) (node (lf 12819325103) (lf 9150593961442522431532) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 1103458883646619656) (lf 14832853205) (lf 14832853205))) (node (node (lf 221195) (lf 3539285) (lf 882806693175001126) (lf 221195)) (node (lf 1044936279761125512) (lf 9329049700) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535120453701) (lf 963870382527004726) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726957799) (lf 1103478676869480486) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 11879456905) (lf 123151744958475) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 963880277192015896) (lf 16040452263) (lf 16040452263)) (node (lf 121510062301325) (lf 105560633278528) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911055) (lf 7453151213295266594824) (lf 16040911055) (lf 16040911055))) (node (node (lf 85231410240267290920763402) (lf 837768496066019380) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322647) (lf 864776897878818844) (lf 135802505322647) (lf 135802505322647)) (node (lf 117112149942421) (lf 963886876006727764) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248936127) (lf 8559955859918876213260) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1204363) (lf 3309867) (lf 882806692101259286) (lf 1204363)) (node (lf 55528894341157) (lf 112157702848523) (lf 55528894341157) (lf 55528894341157)) (node (lf 17248559295) (lf 864790092018352180) (lf 17248559295) (lf 17248559295)) (node (lf 123710025195727) (lf 1103463281961631756) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 112711552868493) (lf 3391845) (lf 882798990151155754) (lf 112711552868493)) (node (lf 129205167022243) (lf 774704900767711256) (lf 129205167022243) (lf 129205167022243)) (node (lf 7047094345) (lf 1053942375879884854) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755017) (lf 1103509463463952426) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12013756563) (lf 819740897712504843) (lf 12013756563) (lf 12013756563)) (node (lf 12953460881) (lf 1008922871206674456) (lf 12953460881) (lf 12953460881)) (node (lf 7449731143) (lf 9150548940839411433544) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 6493992579054663139336) (lf 2023669) (lf 2023669))) (node (node (lf 15944730714125) (lf 837769595309211702) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 8634040082585348653084) (lf 16711688377) (lf 16711688377)) (node (lf 135254830145746) (lf 1053958868554301524) (lf 135254830145746) (lf 135254830145746)) (node (lf 17248821441) (lf 7010501415318493364236) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 6494019610548032061466) (lf 4630683653)) (node (lf 11745419427) (lf 1117009265149542484) (lf 11745419427) (lf 11745419427)) (node (lf 15235375299) (lf 963869283015376948) (lf 15235375299) (lf 15235375299)) (node (lf 6510338129) (lf 1103473178103300116) (lf 6510338129) (lf 6510338129))) (node (node (lf 385031) (lf 3473779) (lf 936859785516154954) (lf 385031)) (node (lf 97318390292621) (lf 94564711235608) (lf 97318390292621) (lf 97318390292621)) (node (lf 99739700883462732043010058) (lf 9150548933142830039098) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 58830516477995) (lf 134706147819630) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 99516339626117) (lf 1116978478823964700) (lf 99516339626117) (lf 99516339626117)) (node (lf 6863008549520194945170) (lf 123152013983768) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085573325) (lf 1117002666804641864) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147479) (lf 936849886690279432) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684861581) (lf 100064887177270) (lf 12684861581) (lf 12684861581)) (node (lf 855787295844221082) (lf 810742498443296812) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510256201) (lf 9150621006130030886998) (lf 6510256201) (lf 6510256201)) (node (lf 3260681) (lf 792710504929165324) (lf 3260681) (lf 3260681)))) (node (node (node (lf 581639) (lf 3162439) (lf 7010528450110397169700) (lf 581639)) (node (lf 12416508041) (lf 119856096477274) (lf 12416508041) (lf 12416508041)) (node (lf 117111478853765) (lf 7822257256844736544822) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258211) (lf 1103496267982045206) (lf 7047258211) (lf 7047258211))) (node (node (lf 1433759) (lf 94560952975371) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 1053942375476805656) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921925) (lf 918839884616663104) (lf 44535388921925) (lf 44535388921925)) (node (lf 925773) (lf 1103512766159634536) (lf 925773) (lf 925773))) (node (node (lf 84023517546408279781031942) (lf 963864887317676076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 7822194192156302082076) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586627) (lf 1008918474234003532) (lf 6107586627) (lf 6107586627)) (node (lf 206716307161192) (lf 8191291192222633558024) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12819095707) (lf 102263641997370) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244535) (lf 918828889500385324) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224275482) (lf 1117012562409291866) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 675621312663830548) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286739) (lf 3522845) (lf 1044916484390305812) (lf 286739)) (node (lf 2885984291) (lf 109960223293512) (lf 2885984291) (lf 2885984291)) (node (lf 7084410014100092207262) (lf 1116987273641754668) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101305037) (lf 1103473177297993736) (lf 15101305037) (lf 15101305037))) (node (node (lf 1269899) (lf 3342681) (lf 999900283486847014) (lf 1269899)) (node (lf 58826892337187) (lf 126452897808486) (lf 58826892337187) (lf 58826892337187)) (node (lf 5436416071) (lf 9150548930943806783542) (lf 5436416071) (lf 5436416071)) (node (lf 1108016365787996386) (lf 134701315047462) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 14027202705) (lf 9328951320) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446957) (lf 109958679560216) (lf 62126769446957) (lf 62126769446957)) (node (lf 990906280989769868) (lf 918844281857867848) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129856913457) (lf 6051207670890045292552) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 102815008792731) (lf 954862082686615563) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651925142) (lf 7822338307344378200092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098995421161226388) (lf 9150566961834990714964) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577716415) (lf 6493929530858903093260) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 1597587) (lf 3309873) (lf 1071957876451164182) (lf 1597587)) (node (lf 12148056227) (lf 963886877550231636) (lf 12148056227) (lf 12148056227)) (node (lf 17248559289) (lf 9150485879449511854132) (lf 17248559289) (lf 17248559289)) (node (lf 15101321431) (lf 1103475376589717516) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552966797) (lf 3228009) (lf 882802288686039088) (lf 112711552966797)) (node (lf 8633913990596238000266) (lf 981870486713761816) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035269) (lf 900822187572265018) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 134701986136112) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 29139004497941) (lf 918820090991050763) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 116555749425176) (lf 3959857203) (lf 3959857203)) (node (lf 16040730831) (lf 1008916274405441608) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 828753600028393480) (lf 2023651) (lf 2023651))) (node (node (lf 156132597465100) (lf 918834384642424843) (lf 156132597465100) (lf 156132597465100)) (node (lf 34638576050203) (lf 981870488190664732) (lf 34638576050203) (lf 34638576050203)) (node (lf 135254830145686) (lf 8634058128869695373398) (lf 135254830145686) (lf 135254830145686)) (node (lf 3227907) (lf 6272640659568023879692) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3309887) (lf 101165405093914) (lf 11074084997)) (node (lf 15503581351) (lf 117654455762955) (lf 15503581351) (lf 15503581351)) (node (lf 55530505183301) (lf 981883682330198068) (lf 55530505183301) (lf 55530505183301)) (node (lf 17248821471) (lf 1103486372243030036) (lf 17248821471) (lf 17248821471))) (node (node (lf 81605370723245044590002182) (lf 3424633) (lf 882809985267433534) (lf 81605370723245044590002182)) (node (lf 103915728511141) (lf 900818886352863256) (lf 103915728511141) (lf 103915728511141)) (node (lf 129206509478091) (lf 1008908578629353530) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411765419) (lf 1103509465208782916) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 810733704834072708) (lf 819749693805658123) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 169328347856916) (lf 1117015860944044056) (lf 169328347856916) (lf 169328347856916)) (node (lf 123709085556881) (lf 9150539935839179931724) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986667575) (lf 7674701293364533772296) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 918836583665713163) (lf 1302559) (lf 1302559)) (node (lf 12953559227) (lf 9150404810258172526636) (lf 12953559227) (lf 12953559227)) (node (lf 5704851481) (lf 1008926170010091610) (lf 5704851481) (lf 5704851481)) (node (lf 3195149) (lf 936849886958714892) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3293511) (lf 7010555471708161441828) (lf 1122313)) (node (lf 11879620745) (lf 123154631262304) (lf 11879620745) (lf 11879620745)) (node (lf 918844288368394372) (lf 864791191529979958) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731139018789) (lf 1103475378200330276) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187857) (lf 102258473893899) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 963872580610506776) (lf 7449468971) (lf 7449468971)) (node (lf 5167996941) (lf 954868681635692608) (lf 5167996941) (lf 5167996941)) (node (lf 630829) (lf 6272523563778688778248) (lf 630829) (lf 630829))) (node (node (lf 963857191810515078) (lf 981879286095626284) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101717107957927) (lf 7379508363183486566428) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916739) (lf 112157703045196) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315284664) (lf 5682263784414951669772) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14966841503) (lf 954868683179196480) (lf 14966841503) (lf 14966841503)) (node (lf 11732412989545260630046) (lf 954857685714108460) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610379350219) (lf 1117015860944076896) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162391) (lf 6272586620770541846548) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 6493992586751244533782) (lf 1106053)) (node (lf 12013838499) (lf 109960491827272) (lf 12013838499) (lf 12013838499)) (node (lf 175926223028272) (lf 9150638997438796218412) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832738461) (lf 1103486371437723656) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217805837) (lf 3490139) (lf 936839987327451174) (lf 42334217805837)) (node (lf 90068884532267570048622602) (lf 128651921064042) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 4899528713) (lf 981884781841825846) (lf 4899528713) (lf 4899528713)) (node (lf 1108016365787996326) (lf 1103509463195516966) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1812127763) (lf 7516389387) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 1008918473160097816) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5436465227) (lf 8265096218100487585864) (lf 5436465227) (lf 5436465227)) (node (lf 7583965233) (lf 675614715594063880) (lf 7583965233) (lf 7583965233))) (node (node (lf 120409073885339) (lf 981883680853491723) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288719541) (lf 7896161312436369653788) (lf 106115288719541) (lf 106115288719541)) (node (lf 6376054855) (lf 1008922872280514644) (lf 6376054855) (lf 6376054855)) (node (lf 140753998954686) (lf 6125012663782550487052) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 872488965) (lf 3424565) (lf 1044917583901933590) (lf 872488965)) (node (lf 99517413499013) (lf 1008922873824018516) (lf 99517413499013) (lf 99517413499013)) (node (lf 4765294659) (lf 918833287546896436) (lf 4765294659) (lf 4765294659)) (node (lf 14967070935) (lf 1103489670241091596) (lf 14967070935) (lf 14967070935))) (node (node (lf 7527046286980976582794) (lf 3162479) (lf 107764488126532) (lf 7527046286980976582794)) (node (lf 26941055131661) (lf 85769423388696) (lf 26941055131661) (lf 26941055131661)) (node (lf 127557309112516) (lf 9150503897146556252218) (lf 127557309112516) (lf 127557309112516)) (node (lf 16712016103) (lf 1103509463866605616) (lf 16712016103) (lf 16712016103))) (node (node (lf 46732801187861) (lf 963856091224653852) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 117654455762968) (lf 12550840499) (lf 12550840499)) (node (lf 1712209) (lf 1035937872303915080) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 6494019600652427411464) (lf 1859763) (lf 1859763))) (node (node (lf 14832345243) (lf 981884780365135883) (lf 14832345243) (lf 14832345243)) (node (lf 1414162721943142426) (lf 85769423978524) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8120885333) (lf 8634085150467459645526) (lf 8120885333) (lf 8120885333)) (node (lf 3326211) (lf 6494019602851450667020) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3408193) (lf 882790194058133530) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1117010364661170262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 1053941275965554740) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 1103496267847827476) (lf 6913040483) (lf 6913040483))) (node (node (lf 1433745) (lf 3187075) (lf 999906875724578884) (lf 1433745)) (node (lf 846773498580123812) (lf 1008905279020367896) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 129207314800843) (lf 1116994970223149114) (lf 129207314800843) (lf 129207314800843)) (node (lf 130857655943338) (lf 134705744511046) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7822230220957683957892) (lf 864785690750451723) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 136347495727128) (lf 103916265447573) (lf 103916265447573)) (node (lf 941365585509941392) (lf 9150548943038434689100) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130743) (lf 8191237149027105013768) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228112407) (lf 963872583899070522) (lf 4228112407) (lf 4228112407)) (node (lf 12953559221) (lf 864785693166534700) (lf 12953559221) (lf 12953559221)) (node (lf 8120967193) (lf 1035947767908565082) (lf 8120967193) (lf 8120967193)) (node (lf 3326221) (lf 936825693676290060) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205138888510980100) (lf 3244363) (lf 855774093852000292) (lf 9740205138888510980100)) (node (lf 15637717129) (lf 126452897726564) (lf 15637717129) (lf 15637717129)) (node (lf 56630151028807) (lf 918834386253217846) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029942616135) (lf 1103489671851704356) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473609) (lf 112159246352408) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 1116994970222805016) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082885) (lf 963875880890449984) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143666798638) (lf 7453115184498247565320) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 13745439023113) (lf 1053936880133685292) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107859607) (lf 9150395794262824747036) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134419) (lf 1053954470507790412) (lf 14430134419) (lf 14430134419)) (node (lf 2105565) (lf 6493920523659648335884) (lf 2105565) (lf 2105565))) (node (node (lf 12953297041) (lf 981890277923356683) (lf 12953297041) (lf 12953297041)) (node (lf 12953575611) (lf 963864884968865836) (lf 12953575611) (lf 12953575611)) (node (lf 122610245066907) (lf 126451354222692) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 828752501322055700) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 155653) (lf 3277083) (lf 855785094202769428) (lf 155653)) (node (lf 123155906789520) (lf 105562176880704) (lf 123155906789520) (lf 123155906789520)) (node (lf 105015911309487) (lf 981879284283686956) (lf 105015911309487) (lf 105015911309487)) (node (lf 990912328639266970) (lf 1053968764158951526) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 900799099506311300) (lf 3293521) (lf 828759099599880230) (lf 900799099506311300)) (node (lf 828759099600830600) (lf 128652189450340) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217821735768226848774) (lf 8634031089679745056822) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798886) (lf 1103509463061299236) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456909) (lf 117657073008664) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 105559827677208) (lf 12819226795) (lf 12819226795)) (node (lf 121509793849485) (lf 1008911877164236864) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407411994799) (lf 828743704423596040) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 32437673631771) (lf 1116987274916986924) (lf 32437673631771) (lf 32437673631771)) (node (lf 100617327796375) (lf 837755299309240348) (lf 100617327796375) (lf 100617327796375)) (node (lf 5704933397) (lf 963886875201421396) (lf 5704933397) (lf 5704933397)) (node (lf 140753864720572) (lf 7453151215494289850380) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1204359) (lf 3162411) (lf 828755799991205910) (lf 1204359)) (node (lf 8338730055520019054755) (lf 112159514984524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953575609) (lf 9150404814656219037748) (lf 12953575609) (lf 12953575609)) (node (lf 12913153249393488019486) (lf 1103503963624030216) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 95117487743109) (lf 3318163) (lf 7453277332776530870314) (lf 95117487743109)) (node (lf 129204227498147) (lf 136348502524016) (lf 129204227498147) (lf 129204227498147)) (node (lf 7047028805) (lf 100063075139638) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498697) (lf 134701583482922) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403111059) (lf 810733703893778460) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 1117004865827602456) (lf 12953460909) (lf 12953460909)) (node (lf 6375989323) (lf 963880278131654728) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 693629114103578632) (lf 811059) (lf 811059))) (node (node (lf 8043618172539944263818) (lf 98965375549492) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526453) (lf 954848890426392604) (lf 12953526453) (lf 12953526453)) (node (lf 52232641372183) (lf 1117009263874310228) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105537) (lf 7453178237092054122508) (lf 2105537) (lf 2105537)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 7453223280784909303834) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 116557293158484) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14161584323) (lf 954862083760619572) (lf 14161584323) (lf 14161584323)) (node (lf 14967038111) (lf 1103512759985618956) (lf 14967038111) (lf 14967038111))) (node (node (lf 647185) (lf 3482023) (lf 122058139484230) (lf 647185)) (node (lf 3020201997) (lf 954857684640038936) (lf 3020201997) (lf 3020201997)) (node (lf 1044949476249731208) (lf 963872581550260282) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449960523) (lf 134704134553680) (lf 7449960523) (lf 7449960523))) (node (node (lf 99516339626131) (lf 85768618082315) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 119853479051288) (lf 12282388627) (lf 12282388627)) (node (lf 101553901350691461298454544) (lf 9150620998433449492552) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007221) (lf 8191147077034557440008) (lf 2007221) (lf 2007221))) (node (node (lf 10537312397) (lf 1035927978913873974) (lf 10537312397) (lf 10537312397)) (node (lf 105015911211163) (lf 7527082324569524437036) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120885321) (lf 117655261184086) (lf 8120885321) (lf 8120885321)) (node (lf 3178761) (lf 8560054939110678544396) (lf 3178761) (lf 3178761)))) (node (node (node (lf 73735) (lf 3178821) (lf 747687702794911780) (lf 73735)) (node (lf 12416589991) (lf 1035947770391609434) (lf 12416589991) (lf 12416589991)) (node (lf 117111747289283) (lf 1053941276368257076) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442819) (lf 1103478675795738646) (lf 15772442819) (lf 15772442819))) (node (node (lf 1302663) (lf 85763786211339) (lf 1044949469739221062) (lf 1302663)) (node (lf 1433647) (lf 963870381587218456) (lf 1433647) (lf 1433647)) (node (lf 8634058123378647646346) (lf 900825485301841984) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 876621) (lf 1103509466014089296) (lf 876621) (lf 876621))) (node (node (lf 84022336846697872777953286) (lf 954857688062918700) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857884217955877012) (lf 136347495825432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 9150566957436944203852) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 1044909887320539144) (lf 16577781943) (lf 16577781943))) (node (node (lf 1564831) (lf 102261292744715) (lf 1564831) (lf 1564831)) (node (lf 12684992669) (lf 7822338316140471222316) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 1035947768579670106) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 5682272796012252938260) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 155659) (lf 3440925) (lf 882786895523250196) (lf 155659)) (node (lf 123158188490896) (lf 963880280748900424) (lf 123158188490896) (lf 123158188490896)) (node (lf 12819325087) (lf 1035922479141126188) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 1103463281693196296) (lf 14832853197) (lf 14832853197))) (node (node (lf 352267) (lf 3178841) (lf 101166210400294) (lf 352267)) (node (lf 1044936280432230536) (lf 136348502524004) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 4899528773) (lf 8486466144289054965814) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777063) (lf 134702523793446) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14026940553) (lf 123154631229464) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 1008916274136809496) (lf 16040583343) (lf 16040583343)) (node (lf 121509793800333) (lf 1116998268758032448) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 7674512142180183867400) (lf 16040911023) (lf 16040911023))) (node (node (lf 85232590831888008332066826) (lf 864790088797028363) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135801968320663) (lf 7822320292945868685340) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 9150548947436481200212) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248805055) (lf 8781316788803793485836) (lf 17248805055) (lf 17248805055)))) (node (node (node (lf 1335435) (lf 3178801) (lf 101165136658454) (lf 1335435)) (node (lf 10773132750418740527108) (lf 112159515082828) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559225) (lf 7822320306140008218676) (lf 12953559225) (lf 12953559225)) (node (lf 15101321435) (lf 1103464381473275916) (lf 15101321435) (lf 15101321435))) (node (node (lf 95118293049477) (lf 3359079) (lf 936849889374634032) (lf 95118293049477)) (node (lf 6862972516324592599178) (lf 900805692213133336) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436416009) (lf 1116992771199991862) (lf 5436416009) (lf 5436416009)) (node (lf 66528037642341) (lf 1103512761998884906) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161240211) (lf 837755296490422283) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 116554944118808) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449862223) (lf 981894676641169480) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 7231862342004387381256) (lf 2007267) (lf 2007267))) (node (node (lf 156132597514260) (lf 837769590141796363) (lf 156132597514260) (lf 156132597514260)) (node (lf 1116998273120780468) (lf 963856089681149980) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122060220809366) (lf 1117009263874408532) (lf 122060220809366) (lf 122060220809366)) (node (lf 3162371) (lf 7453223273088327909388) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 7010528444612839030810) (lf 4630814725)) (node (lf 12282290339) (lf 981902375571374166) (lf 12282290339) (lf 12282290339)) (node (lf 1017928978064244931) (lf 963869283820683316) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 123710025212113) (lf 1103475377126588436) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 385055) (lf 3252619) (lf 1044949475108126800) (lf 385055)) (node (lf 103915460059301) (lf 1053936877918584856) (lf 103915460059301) (lf 103915460059301)) (node (lf 99740291179273090748661770) (lf 981886980059775034) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164155175485482) (lf 1103496270666399806) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 117108525670533) (lf 810742494416699403) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 1035951066443415576) (lf 1482805) (lf 1482805)) (node (lf 123709085573321) (lf 8265096220299510841420) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 999900281473581064) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832345229) (lf 1116992772206690358) (lf 14832345229) (lf 14832345229)) (node (lf 855787295844155546) (lf 9150395803058917769260) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120967253) (lf 1053959968065929302) (lf 8120967253) (lf 8120967253)) (node (lf 3293449) (lf 8560081960708442816524) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122439) (lf 3211591) (lf 765702101304426532) (lf 1122439)) (node (lf 15637880999) (lf 1117012563684425818) (lf 15637880999) (lf 15637880999)) (node (lf 117111747289221) (lf 837769592960401462) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778806309) (lf 1103509462121775126) (lf 6778806309) (lf 6778806309))) (node (node (lf 1695903) (lf 94567328481304) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 100063074762776) (lf 7449485359) (lf 7449485359)) (node (lf 5436448843) (lf 7896161332227578953792) (lf 5436448843) (lf 5436448843)) (node (lf 925741) (lf 5460866824533992112136) (lf 925741) (lf 925741))) (node (node (lf 118209782145171) (lf 963864884028997643) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578662) (lf 774704904525938716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107586579) (lf 9150593979034708475980) (lf 6107586579) (lf 6107586579)) (node (lf 141303956185273) (lf 8560226073697495678984) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14966579355) (lf 102262098051083) (lf 14966579355) (lf 14966579355)) (node (lf 34638576148527) (lf 9150503889449974857772) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558297154224209946) (lf 1035951066443448416) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227925) (lf 7453160227091591118868) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 6272586621870053474326) (lf 548883)) (node (lf 2886000675) (lf 109960491728968) (lf 2886000675) (lf 2886000675)) (node (lf 1581121) (lf 1035922479812231212) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 1103475376321282056) (lf 15101304989) (lf 15101304989))) (node (node (lf 1400971) (lf 3359067) (lf 1044936279760633894) (lf 1400971)) (node (lf 58827831877675) (lf 126451354222603) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729796874311) (lf 981884781036519478) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394278) (lf 1103492970520854566) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1204243) (lf 126452897726488) (lf 1204243) (lf 1204243)) (node (lf 62126769446929) (lf 1117002666804314136) (lf 62126769446929) (lf 62126769446929)) (node (lf 990904631520952460) (lf 918844282663174216) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856716849) (lf 6493929528659879837704) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 120407194837147) (lf 954862086377865268) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076626847213796245654) (lf 918820092602056732) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 1008922871475208276) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16040845503) (lf 828744804203675660) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1597603) (lf 3326257) (lf 8560145016600784257046) (lf 1597603)) (node (lf 12148121765) (lf 963886874261880843) (lf 12148121765) (lf 12148121765)) (node (lf 17248559281) (lf 7822338320538517733428) (lf 17248559281) (lf 17248559281)) (node (lf 15101321423) (lf 1103478675124649996) (lf 15101321423) (lf 15101321423))) (node (node (lf 6346382602072256233604) (lf 3309929) (lf 936845484885590064) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 1008892084880637976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912455598217) (lf 918836585276473402) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282160193960349040712) (lf 1103492971191943216) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 46731190542357) (lf 954848891969896476) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187619) (lf 1117009263874179096) (lf 3557187619) (lf 3557187619)) (node (lf 14966972619) (lf 8634085142770878251080) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 747672309632122888) (lf 2023635) (lf 2023635))) (node (node (lf 10537361557) (lf 954863182198259723) (lf 10537361557) (lf 10537361557)) (node (lf 1414164371814629418) (lf 1008892085149630492) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1108007568553951382) (lf 981902374027870294) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3252619) (lf 828753600296828940) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 3326271) (lf 909828290133966874) (lf 13221568645)) (node (lf 15503646887) (lf 117656804786262) (lf 15503646887) (lf 15503646887)) (node (lf 55531042054213) (lf 1008905279289163828) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305041) (lf 1103489670777962516) (lf 15101305041) (lf 15101305041))) (node (node (lf 1187979) (lf 3449251) (lf 936853181466984510) (lf 1187979)) (node (lf 97318390243469) (lf 954862082686615576) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206375243971) (lf 1035930175722520634) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 134703730999366) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 954848892909928580) (lf 819749699509993516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 169328347742228) (lf 126450683117592) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085524113) (lf 8265105227498765598796) (lf 123709085524113) (lf 123709085524113)) (node (lf 2040055) (lf 8191210127429340741640) (lf 2040055) (lf 2040055))) (node (node (lf 2080595991) (lf 954865384644313146) (lf 2080595991) (lf 2080595991)) (node (lf 12685107381) (lf 837764095402262572) (lf 12685107381) (lf 12685107381)) (node (lf 8120868889) (lf 8486511200076538052698) (lf 8120868889) (lf 8120868889)) (node (lf 3244301) (lf 1044936278015803404) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852209157) (lf 3342663) (lf 792723699068698660) (lf 40133852209157)) (node (lf 15637815461) (lf 123154362925152) (lf 15637815461) (lf 15637815461)) (node (lf 954873085387358340) (lf 900819987743703094) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6778560549) (lf 1103478676735262756) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140957193) (lf 102263909990424) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 1008908577555300376) (lf 4228243495) (lf 4228243495)) (node (lf 44535388872717) (lf 9150539929242110165056) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 6493884492663606050824) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 1008900883859898412) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107957911) (lf 8043591149838238384156) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916691) (lf 1117004865827799116) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521933496) (lf 6051198665889813790732) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12953313437) (lf 954868679756480523) (lf 12953313437) (lf 12953313437)) (node (lf 106115691405495) (lf 954857686519414828) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610379350171) (lf 1035951067114553440) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211543) (lf 6493947549655459119124) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 828752501456273430) (lf 1138821)) (node (lf 15235063971) (lf 1117002667811340360) (lf 15235063971) (lf 15235063971)) (node (lf 21475369008) (lf 1116987273641852972) (lf 21475369008) (lf 21475369008)) (node (lf 1826911) (lf 1103489669972656136) (lf 1826911) (lf 1826911))) (node (node (lf 80999653353768227677749252) (lf 3539291) (lf 1044926379994955814) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 128650377510923) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259986953) (lf 1008906378800791606) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720846502) (lf 1103512761730449446) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10134659219) (lf 136348502523928) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333661712) (lf 112156897542168) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5436465223) (lf 954873078876897352) (lf 5436465223) (lf 5436465223)) (node (lf 62129454063665) (lf 7674521149379438624776) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120409073901723) (lf 98965107015732) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416639157) (lf 8043735265026314502172) (lf 12416639157) (lf 12416639157)) (node (lf 6376054807) (lf 9150593983432754987092) (lf 6376054807) (lf 6376054807)) (node (lf 140753462083774) (lf 6272586616372495335436) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1409359877) (lf 3522869) (lf 6272631660065350516762) (lf 1409359877)) (node (lf 810742502000967812) (lf 116557293060180) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5033730115) (lf 9150503893848021368884) (lf 5033730115) (lf 5033730115)) (node (lf 122610245099679) (lf 134699570216972) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 139275) (lf 3244399) (lf 909834889216999492) (lf 139275)) (node (lf 24741897609229) (lf 1116978477548142616) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362699776136) (lf 7896161328929044070458) (lf 114362699776136) (lf 114362699776136)) (node (lf 15638257865) (lf 134702926594110) (lf 15638257865) (lf 15638257865))) (node (node (lf 83417800140907063963435012) (lf 963856087935844363) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170915) (lf 1035945568885194776) (lf 12148170915) (lf 12148170915)) (node (lf 62127843418185) (lf 1053952271081832520) (lf 62127843418185) (lf 62127843418185)) (node (lf 1728691) (lf 7231889363602151653384) (lf 1728691) (lf 1728691))) (node (node (lf 86322065875085) (lf 1008906378532012043) (lf 86322065875085) (lf 86322065875085)) (node (lf 105016045559979) (lf 1116978477548732444) (lf 105016045559979) (lf 105016045559979)) (node (lf 5839167513) (lf 1008923971792142422) (lf 5839167513) (lf 5839167513)) (node (lf 3350935) (lf 828755799320117260) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 909811792090808346) (lf 11074183301)) (node (lf 11879637157) (lf 1008926169741606923) (lf 11879637157) (lf 11879637157)) (node (lf 97926681115941660810297348) (lf 98963563511860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181492323) (lf 1103509461987557396) (lf 7181492323) (lf 7181492323))) (node (node (lf 1695889) (lf 3219847) (lf 1044942872669372484) (lf 1695889)) (node (lf 792728653582860428) (lf 98962757812248) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129207314768067) (lf 1035930176393625658) (lf 129207314768067) (lf 129207314768067)) (node (lf 129207784521898) (lf 134706147213382) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 954862087519248516) (lf 900814492802809900) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101716973625493) (lf 126451354222616) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008921229322190992) (lf 981896875664425036) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023655) (lf 8560172030501967134728) (lf 2023655) (lf 2023655))) (node (node (lf 6375596055) (lf 963872580610506763) (lf 6375596055) (lf 6375596055)) (node (lf 12953559213) (lf 864785693971841068) (lf 12953559213) (lf 12953559213)) (node (lf 8120770585) (lf 1053962166686482522) (lf 8120770585) (lf 8120770585)) (node (lf 3162383) (lf 999876089399001100) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205143286557491204) (lf 3342667) (lf 882795691616272420) (lf 9740205143286557491204)) (node (lf 12416589961) (lf 126450683117579) (lf 12416589961) (lf 12416589961)) (node (lf 56630687899719) (lf 8633995060882726027318) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616103) (lf 134701180829732) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5435957257) (lf 112155286503435) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 900825483422728216) (lf 11879702695) (lf 11879702695)) (node (lf 121510062301387) (lf 9150548936441364922432) (lf 121510062301387) (lf 121510062301387)) (node (lf 13503521126143398363182) (lf 5534689829625983565832) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1677910037) (lf 94567060602924) (lf 1677910037) (lf 1677910037)) (node (lf 135802102669479) (lf 6863008536317934354460) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698569923) (lf 9150639015030982262860) (lf 14698569923) (lf 14698569923)) (node (lf 2105533) (lf 828743704692031500) (lf 2105533) (lf 2105533))) (node (node (lf 15100780689) (lf 1008911876090232843) (lf 15100780689) (lf 15100780689)) (node (lf 106115691372703) (lf 8634040091381441675308) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245001371) (lf 1117019159478976612) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 828753600833699860) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 286725) (lf 3293467) (lf 101165002440724) (lf 286725)) (node (lf 123158188507292) (lf 105560632983563) (lf 123158188507292) (lf 123158188507292)) (node (lf 105015911309471) (lf 1008900881242652716) (lf 105015911309471) (lf 105015911309471)) (node (lf 999919527894007962) (lf 1117019159479058534) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1138699) (lf 3342673) (lf 792724798580326438) (lf 1138699)) (node (lf 1044936280432230564) (lf 9060614244) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 98531217821735768159698950) (lf 954863184077553718) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777123) (lf 1103512761596231716) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14026940557) (lf 119852807421963) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 1116998268757737496) (lf 16040452267) (lf 16040452267)) (node (lf 121510062301381) (lf 1035933474257403968) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943823) (lf 7231790284410349322248) (lf 16040943823) (lf 16040943823))) (node (node (lf 50029859676187) (lf 819754091852234763) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015642742935) (lf 837755300114546716) (lf 105015642742935) (lf 105015642742935)) (node (lf 5704818709) (lf 8486466160781729382484) (lf 5704818709) (lf 5704818709)) (node (lf 17249001711) (lf 7674512144379207122956) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1335431) (lf 3195179) (lf 828759098526138390) (lf 1335431)) (node (lf 1351717) (lf 1035940073541779532) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 837768494254080052) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913148743045081579550) (lf 1103509461182251016) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 95118293082253) (lf 3342687) (lf 8560081977201117233194) (lf 95118293082253)) (node (lf 129205167038635) (lf 136347495825419) (lf 129205167038635) (lf 129205167038635)) (node (lf 4899512329) (lf 1116992771199893558) (lf 4899512329) (lf 4899512329)) (node (lf 66528037642343) (lf 1103496269324222506) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013723795) (lf 810733698323546123) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 963886874261880856) (lf 11879686289) (lf 11879686289)) (node (lf 7449731147) (lf 8634040106774604464200) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 7453178234893030866952) (lf 679987) (lf 679987))) (node (node (lf 8043618172539877081226) (lf 1116991672695062580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136902151184565) (lf 9150539909450900865052) (lf 136902151184565) (lf 136902151184565)) (node (lf 122609976631447) (lf 1035944470044786772) (lf 122609976631447) (lf 122609976631447)) (node (lf 17249018081) (lf 8781343810401557757964) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 6272640667264605274138) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 116557561593940) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15235326147) (lf 954862084565925940) (lf 15235326147) (lf 15235326147)) (node (lf 8265145767599913156766) (lf 1103464382010146836) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 253963) (lf 3359091) (lf 127555697705030) (lf 253963)) (node (lf 97318390292645) (lf 963864884028997656) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 8634040099078023069754) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 134705074077790) (lf 7181262891) (lf 7181262891))) (node (node (lf 117108525670547) (lf 85770967580700) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824099) (lf 119854284357656) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461164236816) (lf 1053952271484534856) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023543) (lf 882806691161735176) (lf 2023543) (lf 2023543))) (node (node (lf 12684861589) (lf 1053942375476805643) (lf 12684861589) (lf 12684861589)) (node (lf 102816351084699) (lf 7822230229749414133804) (lf 102816351084699) (lf 102816351084699)) (node (lf 5839069209) (lf 1117010363385938006) (lf 5839069209) (lf 5839069209)) (node (lf 3211529) (lf 828759097855049740) (lf 3211529) (lf 3211529)))) (node (node (node (lf 188423) (lf 3195205) (lf 6494019616045590200356) (lf 188423)) (node (lf 11879637129) (lf 1053962168632688730) (lf 11879637129) (lf 11879637129)) (node (lf 117111747322053) (lf 9150639001836842729524) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772442787) (lf 134702523662358) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433735) (lf 85771235328024) (lf 1044957166320730182) (lf 1433735)) (node (lf 3288719403) (lf 1008906378532012056) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478159274122) (lf 900825486107148352) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 876589) (lf 1103512764549021776) (lf 876589) (lf 876589))) (node (node (lf 84023517438318590189256710) (lf 954857684640038923) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424645268) (lf 6641602571436743295004) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107603027) (lf 1008918473428697164) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 1071931485487415304) (lf 16577650871) (lf 16577650871))) (node (node (lf 1826975) (lf 102263910334522) (lf 1826975) (lf 1826975)) (node (lf 7084401006900703232156) (lf 7896125292435443646508) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 52232909840411) (lf 1053962167089184858) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 6051207677487115059220) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286731) (lf 3473693) (lf 936830091722801172) (lf 286731)) (node (lf 1335331) (lf 1008916276754251848) (lf 1335331) (lf 1335331)) (node (lf 12819292335) (lf 1053936877919043628) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 1103464381204840456) (lf 14832853149) (lf 14832853149))) (node (node (lf 614411) (lf 3227993) (lf 909828290939273254) (lf 614411)) (node (lf 1044936280432214152) (lf 136347495727115) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729259987013) (lf 8634040096878999814198) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526567) (lf 1103486373450989606) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1450129) (lf 9060515864) (lf 1450129) (lf 1450129)) (node (lf 1450033) (lf 109957874253848) (lf 1450033) (lf 1450033)) (node (lf 990906280989769924) (lf 1035933474928508992) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1076488969238724782) (lf 8191020976244990836744) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85232590957988797898440714) (lf 918833285130780683) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 7010591510958326464662) (lf 900805694092541980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 981901273710936148) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577847519) (lf 6051207673089068548108) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 1597579) (lf 3211569) (lf 936849887629803542) (lf 1597579)) (node (lf 10773348923200854310916) (lf 1117004866834595916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559217) (lf 900818888232075316) (lf 12953559217) (lf 12953559217)) (node (lf 123710025195679) (lf 1103472078054785036) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 112710479093893) (lf 3457383) (lf 1071957878195994672) (lf 112710479093893)) (node (lf 8633859947400709554314) (lf 954848888546885656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 864793390553235514) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 134702523875376) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7748434236364146507923) (lf 837755301926486044) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1035944469373550616) (lf 1466419) (lf 1466419)) (node (lf 14027448523) (lf 8486484168583169130568) (lf 14027448523) (lf 14027448523)) (node (lf 2007251) (lf 738665110377365512) (lf 2007251) (lf 2007251))) (node (node (lf 156132597514252) (lf 837769595577647158) (lf 156132597514252) (lf 156132597514252)) (node (lf 1531963) (lf 9150548916650155622428) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951382) (lf 981902373222563926) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3187075) (lf 8560027917512914272268) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3162431) (lf 7453250302382673575962) (lf 9463472261)) (node (lf 15503515811) (lf 1008923973335646294) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 9150548929844295155764) (lf 1613893) (lf 1613893)) (node (lf 15101321437) (lf 1103478675661520916) (lf 15101321437) (lf 15101321437))) (node (node (lf 647199) (lf 3375481) (lf 1071971072872398928) (lf 647199)) (node (lf 95119232770189) (lf 94565516541976) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291233317385788735498) (lf 981886980865081402) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 1103509464806129726) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117110136348821) (lf 810742500255236140) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140480991253) (lf 1053965465221333016) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556937) (lf 954875277900152908) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986798679) (lf 1044936277747367944) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506572181645) (lf 864793387331960843) (lf 121506572181645) (lf 121506572181645)) (node (lf 846779546229620890) (lf 819749696892747820) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510256153) (lf 9150639020528540401750) (lf 6510256153) (lf 6510256153)) (node (lf 3326217) (lf 882806691430170636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1237127) (lf 3227975) (lf 7453250307880231714852) (lf 1237127)) (node (lf 15637733513) (lf 123154362826848) (lf 15637733513) (lf 15637733513)) (node (lf 954875284611965122) (lf 837769593765707830) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7047258181) (lf 134702523695130) (lf 7047258181) (lf 7047258181))) (node (node (lf 1695919) (lf 98965106622488) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 1116992771199516696) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921869) (lf 954868680830386240) (lf 44535388921869) (lf 44535388921869)) (node (lf 827469) (lf 5534653800828964536328) (lf 827469) (lf 827469))) (node (node (lf 118209782210711) (lf 963864887586111532) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437512784544503578646) (lf 774704905331245084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430150867) (lf 1035940071327170636) (lf 14430150867) (lf 14430150867)) (node (lf 1153058410315284712) (lf 8560289124092278980616) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12819095703) (lf 102263910432826) (lf 12819095703) (lf 12819095703)) (node (lf 96111964126363120197550110) (lf 7896161321232462676012) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558295504352788506) (lf 1053965465221365856) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277077) (lf 7674521155976508391444) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548899) (lf 3227941) (lf 828747003898052630) (lf 548899)) (node (lf 11208532131) (lf 1035937874518523976) (lf 11208532131) (lf 11208532131)) (node (lf 175926223028272) (lf 9150620983040286703660) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832804045) (lf 1103478674856214536) (lf 14832804045) (lf 14832804045))) (node (node (lf 1663115) (lf 3391835) (lf 1071957877524906022) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 126453166243942) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453641) (lf 8486484158687564480566) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071984270166999206) (lf 1103496269055787046) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1543675923) (lf 128652189450264) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 954875276826345496) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990906280989720716) (lf 9150503904843137646664) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7584161873) (lf 828744803935240200) (lf 7584161873) (lf 7584161873))) (node (node (lf 102814874558611) (lf 963869285364187188) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651826838) (lf 918820093407363100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653250196) (lf 8486511196778003169364) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140753999085790) (lf 675616914617319436) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 882787995034877974) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 981901276059746388) (lf 11611185285) (lf 11611185285)) (node (lf 9445602264933595545776) (lf 7896125296833490157620) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321375) (lf 134702523580428) (lf 15101321375) (lf 15101321375))) (node (node (lf 7526974222789667537028) (lf 3342697) (lf 1044931877553094704) (lf 7526974222789667537028)) (node (lf 1417261) (lf 85768618082328) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 8633995063081749282874) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196226605860044872) (lf 1103496269726875696) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 46732801155093) (lf 954848888546885643) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959873587) (lf 981902372551442456) (lf 3959873587) (lf 3959873587)) (node (lf 16040714443) (lf 1008916275210747976) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 7674593206973476683784) (lf 2023603) (lf 2023603))) (node (node (lf 10537361549) (lf 963870384875814966) (lf 10537361549) (lf 10537361549)) (node (lf 1414164371814629402) (lf 1035913683048103964) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510272597) (lf 9150566962934502342742) (lf 6510272597) (lf 6510272597)) (node (lf 3260675) (lf 747674508655378444) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 936849887898239002) (lf 10000375941)) (node (lf 100617059360931) (lf 117657073221718) (lf 100617059360931) (lf 100617059360931)) (node (lf 55531042086981) (lf 1008905280094470196) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248821457) (lf 134700107087892) (lf 17248821457) (lf 17248821457))) (node (node (lf 1187975) (lf 3473785) (lf 1044939574134489150) (lf 1187975)) (node (lf 103915728511117) (lf 963869282075574296) (lf 103915728511117) (lf 103915728511117)) (node (lf 129207314784459) (lf 1053944574500438074) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857656139978) (lf 134704133701702) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 954862087519248530) (lf 837764092583575563) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101716973740181) (lf 128649974808600) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008921229322191048) (lf 963882477154910284) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130791) (lf 882780298453483528) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228112411) (lf 954865381221548043) (lf 4228112411) (lf 4228112411)) (node (lf 12685107373) (lf 837764096207568940) (lf 12685107373) (lf 12685107373)) (node (lf 8120967241) (lf 8634085152666482901082) (lf 8120967241) (lf 8120967241)) (node (lf 3260685) (lf 882782497476739084) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9739988966106397196292) (lf 3162443) (lf 8560081973902582349860) (lf 9739988966106397196292)) (node (lf 12416491657) (lf 1117015861950873696) (lf 12416491657) (lf 12416491657)) (node (lf 954875284410613892) (lf 8633977046484216512566) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134550210374361710628) (lf 134702523777060) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 3288473613) (lf 109960223064088) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 102261292744728) (lf 7449468967) (lf 7449468967)) (node (lf 5436448781) (lf 963875880085143616) (lf 5436448781) (lf 5436448781)) (node (lf 62129856897071) (lf 7231754255613330292744) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 963870386419851398) (lf 94564711235595) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015777091751) (lf 810733701544968220) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698602707) (lf 1035940071998275660) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410180968632) (lf 6124985642184786214924) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 15100797085) (lf 963875882433953856) (lf 15100797085) (lf 15100797085)) (node (lf 106115691405487) (lf 9150539918246993887276) (lf 106115691405487) (lf 106115691405487)) (node (lf 121510733373595) (lf 1117015860944175200) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227927) (lf 828747003763834900) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 738672806958759958) (lf 1204357)) (node (lf 11476983971) (lf 954875276826345483) (lf 11476983971) (lf 11476983971)) (node (lf 106115691421881) (lf 6863008549512073887796) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690034775) (lf 134699301781512) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 81000833945388945089052676) (lf 3162463) (lf 828759099868315690) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 128652189499498) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436416069) (lf 1008906379606097974) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 1103478677137915946) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 136348770959384) (lf 10403094675) (lf 10403094675)) (node (lf 11879702701) (lf 1035940071326973976) (lf 11879702701) (lf 11879702701)) (node (lf 6376005711) (lf 954873079682203720) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 8191029983444245594120) (lf 974931) (lf 974931))) (node (node (lf 120409073868947) (lf 98962757812235) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526455) (lf 8265096193911231774748) (lf 12953526455) (lf 12953526455)) (node (lf 5839052823) (lf 1035944469373681748) (lf 5839052823) (lf 5839052823)) (node (lf 135255903944894) (lf 6493947545257412608012) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 6493992588950267789338) (lf 2483101701)) (node (lf 1368103) (lf 116554944118795) (lf 1368103) (lf 1368103)) (node (lf 5033746499) (lf 7896161325630509187124) (lf 5033746499) (lf 5033746499)) (node (lf 14967070927) (lf 1103492968776024076) (lf 14967070927) (lf 14967070927))) (node (node (lf 139271) (lf 3285391) (lf 936856486981271620) (lf 139271)) (node (lf 26941055082509) (lf 810742494416699416) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044949476249731208) (lf 954865382295502906) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16712016073) (lf 134703329247300) (lf 16712016073) (lf 16712016073))) (node (node (lf 83418980732527781374738436) (lf 981870486713761803) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170899) (lf 1053959967663112216) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 109958679789640) (lf 62128917192781) (lf 62128917192781)) (node (lf 1108019663920054450) (lf 765686708141637640) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 103914386186389) (lf 100064618643510) (lf 103914386186389) (lf 103914386186389)) (node (lf 105016045559963) (lf 1035913683719208988) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510272585) (lf 9150593984532266614870) (lf 6510272585) (lf 6510272585)) (node (lf 3416479) (lf 7010528436916257636364) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 7674755346455666966554) (lf 13221666949)) (node (lf 12416508069) (lf 119853479051275) (lf 12416508069) (lf 12416508069)) (node (lf 97926681115943860034904068) (lf 1116991671688265780) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15772475619) (lf 1103512760522489876) (lf 15772475619) (lf 15772475619))) (node (node (lf 1302667) (lf 3416479) (lf 8560226106682844512324) (lf 1302667)) (node (lf 846773498580123788) (lf 98963563118616) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8043708269824413548682) (lf 1053944574903140410) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071985919098699946) (lf 1103496271471706186) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1237015) (lf 918828891043889196) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 1117019159478976536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229322158224) (lf 8486484170782192386124) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023639) (lf 909801896486158344) (lf 2023639) (lf 2023639))) (node (node (lf 6375858207) (lf 963872584167505978) (lf 6375858207) (lf 6375858207)) (node (lf 12953559197) (lf 7822320301741961707564) (lf 12953559197) (lf 12953559197)) (node (lf 12691792315561036808216) (lf 119854284439642) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3211535) (lf 1044912086343794700) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205143287027277830) (lf 3178833) (lf 936838887815823396) (lf 9740205143287027277830)) (node (lf 15637881009) (lf 126453166162020) (lf 15637881009) (lf 15637881009)) (node (lf 98530627489893313900199942) (lf 918834387058524214) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 1103492970386636836) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5436219409) (lf 116557292929048) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 954868679756480536) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082829) (lf 981890278594658368) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503516619794991923246) (lf 6051198663690790535176) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1677910025) (lf 94565516541963) (lf 1677910025) (lf 1677910025)) (node (lf 135802102669463) (lf 819740900799725596) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569875) (lf 1117004865827897420) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 7010429357724455305228) (lf 2007261) (lf 2007261))) (node (node (lf 15101075613) (lf 105562176782400) (lf 15101075613) (lf 15101075613)) (node (lf 12953575607) (lf 963864885774172204) (lf 12953575607) (lf 12953575607)) (node (lf 999920078253867210) (lf 128650377511012) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162395) (lf 828755799856988180) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p39349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34e3f180d2a493044c923c53101e149168f180a08fdf22fc3f75243892e490638a8542a47f02348fa523d90d61f1291dc80110d91f7e06988790fbd487e21f921ea3934724069523985de469a919c86d10f3237443c51cb812a0bec07844e3812e138a437c10f04091f8606991cb02cd1f7606987dd0fc2236c46687c510de48cc23f44e7812e139a91bc07105fa03c291ac4a30a8148ce004807aa4630dac410522f86d647d2916c03b014148ae8fb8828a45303ec291921aa44b146c032843f2449489e0329225892e1202911c87f0a8546b68d680d28fcf1f9c069522181a61f7446d87c500f5487e36484cea43b47dc441521b893a1ed603287b4a4331f7406951a9a352090a464c8df11921ca28dac06523690fbe1d983eea3af47dc418407f80ca01fa8dac03f00ed208603291d7114a20841208013000e46d28ebc0650f9a1fec8eb51c9a392091a90bc7f7100520ae452882aa37b02548de521584320b7a909c11d23f921d642b8874a3c7478c06952118fbe034a8ddc3b301a646ec0c545b381a615142d987dca41f019407a809d00f248368fb87d4a417046c0b2429787660a5a30fc5690c3e17aa904c08d052d211e46f8846a3cf221c42b87da8fb320ac45287d8a2ff024408282d523cd2e8e469885c95732ae4099813717452ae6598813b1571225e46f8896908b45fc42248d391aa234a3f2c7e501a5222646f8888a40f0ccc1a95205882e1f0e3e18844a40709741c8518fa31e0d42900c33306a1470e08191c28fd71fac46e87c6a3ff14cc0784819820220628cfc0d901be467a8fec06f03de0de40b851fb884a042410151f3866647ca8dcc0d32372209a412c8db104947e6466881ca3ef23343e451e980d247a28fac06701a6472c0b551f386a245ec1db51f191c221128f7c35123db463c3b551eb904e474418c513b80a244ea8f4c03d00ed46461998839a3221daa3dfc7bf044e20e41a847d391ba1f4a8d1d1a30631479e02c80b4a3cb237441351c9a39220728edc06923b5478e3ee88db0fa1471607b82bf06312066048804f01691ef6027805103a11ee643a80d30f7a1f9a3d7c81910421ebc3dc87c510e647128f0c7e101a51ed606987dd0fc21ebc3da87c510de47168e2807aa3bf233443751dd9042229443951db842a090a8ecc43f0b4a121a8ebc077000a05928eac09d062e474e3e991d191ba20ba8e7c097239b14bc07851c7a38e034a3fbc8cd0fed472e3fb91c9919a1f828e3c7e3226a0592419c7b9106547160048480a38702440e2919e8fe7236c3f951a180ee034c8d087c4900b22fc40251b1a36220628e0c1d502c946fe46d88189003237440051bd84320ad2435c8db10d546ee40091b991ba1f7a8d6d1ad0fc9069604981a4a36f04740b847f98ff222fc40f51b582ca01dc8d9c7f32363236c3e251af91ba1faa158c095056144b604b912ca35b09048d5c7b9104146a641080d30f721f92158c3050561069e04981a6a34f085412041a7824a069a8d2c3172347034c41691a191b61f728cfc057016946763708c1ca337024c0d351998e86119c30b858ea2f745ec42251978e861dca35cc7410d721dba8cac0a90a2d464e0c481aca3230d4c8c7c8d1231b237c41c51878e8a461a3e0c8d30f82217420b518b861e105a8c4c3e30f09461e19c8360a30b04c41a951838eb61d043d483a10ee54606393835290b3087401b47c38f8621628bfc7c310b210621b7c41906de45f642c883f91c220fa41dc83b08321f0442e517b91c220da8bcc33106a545de3068784a2eb058c1b74895912a238440451738eaa1e628b8c8e1112945be44a88e1119d45b68b3873ea2d720348b4c8d51075459e01880330cd145961118307055d43f639690fca2c70f7c3c25161860a0ab22b6c303055d15862b3856d08b2006443288db0f59155e2ab80dd0ac1457e1e583cf012a086418282aea2bb086416682aca2b70fec1e551578ef61e0c3089156a2b31dec3c1861322af081c10281e5086d45561ac812102a5454e3a283a507b60d7a8a8c11d02a5453e8a78d79a2a21a843568d78a2a335fc3518d76a29f35d46b986a71add453665a8cbb0d5a32e23bbc7a70eed452e89e8f6d09323d82000c00700020ba412183192293206446d882ca28f0f5c1e751458eaa1dd2427c8db109d450e3d2914187ba1e1289fc0dd01da081289ec4ab09263d92898d11d226216c289dc06d0212021289cc009000a000428e84930b3e11fc0b3913790e244d645f87f8a2670f5419d835ea2631d7c88e512f81c603a401b421d8436087439f512d8a6a139a895cc1d07ae3382894c10903c6080a893c53901e144960918580a247184c28951218e661ce42d7511f8a6244760f38646a2371ea43bb51198212078c102489f91b6227a88bc11d02a944563098516841b035c0728208840f083406c8206a2271d043aa8772a2231944298855ea21f043c196510d8a8221ac2d9c8db10fd16b62d987350b59442e32b86550f09441e04b8443220d4426036810d096a0212883c4fb0a5e137a882c72f2207186c880c3e50f0943fe39790fd87be43ee30d8784a1f30c1c15850f7843e0ab2455c8df115543d62a6855501e143ce09681a2a1e343c46cd85bb1b7943c62e085cd1b1543be2b98575006d43b619b83eb076943ae10f830304b543a630f85690bd1) (ReplayFast.packedGroup 6 0x47c0f081b503414c3e07c804709ea0282986c1a1034a04b42ff51eb8572084c8f551ad811601a417a81d723594c2e0f1842904154c2621791c3038a015c16b82d5040e4adc3a1910aa60f072c3c25305807e01ea92fc66724bd4c0e2a286eb0a814c06334873e885f10bc218810f2386071402b82d5016e4adc30b874325e14bfe30c8784a5fb0bfc19652fb8ec21e5a97cc6330cb14bde43a847ea377023417891baa5eb0f8c1af5109811a0bc41d99108a5e7184c28751a786d6469c3fc8240a5e310d42178784a5df15bc2c752ed838a080a975c59d02cd17a62b385e8a5d308448da91b104814b9e19c835ea5cb01bc0f780f0a5c7194410552e18ebe1e8c319879aa5bf00ec25184f525bb01e496dd20d013d4b660f88170a5af018423b52d586020cb2969c7070f2d4b462118412a59f0c9440c524b80de492a966c4e9013d4b2e07a803b00ed4b2617991e0a58f194410452c58f4a1e62961c1f308254b0630b8784a57f0ecc17887ff104a4af4009829ca57b0ecc0eb818a87f30fe407852bb85fe07cc92452b983e6449a95bc15502ba04841af52b58cbe1b72959c56f23314ac621d847e9e1707bc0378f0aa55f48b423a52ad86d2091a955c38b07061cfa893c30d224d4aa63ff818ca54f48048bd83b4a54b13d404f52a386d2104a950c6170b214a7e89184708f6f059c89a87b6a53b040c8ea529b9096226c2f442d985b21e120e7c107039e142c05b4427884e1e1294cc03508e54a5e256807ea52b12c403f52938e821e12948c1670fe61fa2947c5a502d5488e4549222a51b161c09f5273a4e6104a945c6dd0cce08f2944c215237e2094120829d06d24a1e1d78412a50b0ebc0c55283843a08f2940c07b24ff46c491c4fed83023fb293ed1f700f53fb60bf8feca43f03ec256921ea4f71d143a083aca4f31eec41b52778eaa1dba93ac4130ebe49ce1868796a4e303bc209526f83de46da936c6e9159549ae0919198a3d70b9c8f58298a4d3016408182d9039602d2933c3af082a104a932d1f700fd495e8fb8076a48b041c28480b8a48700c411e523582220812915d22b00f548b622384450e7d48a60ec88a8a44f01dc8d991c0a43f1c542908542a4331e84889520f8ca61e128eec7a30ebe18cc3cb51a981ee011415f91a8a3b30e5c0b951d5a216157a1cbc76707210e3e1c78737072d474612391c9a3ba12028d4c08923a945660449244a2af01a48d4456b80d247222b0c56b0ac1452e07f9242a28b023c91447af80d61eba89ec06924ad0a5e046829691c303f491a48df811e487a46ec52d0c4d236e29291d891ab022490748cd8e824512465c69f2295231e30d9158918b18648ab48c38a3a489a460c089245922fe256913c80f7019403d407780ca01da03ec06500f901e603280788317022c0c5424180d20902050c0890141028e04480a28533023414c418d811606320c8c08b0321120e0358482890301ac240409d81120272266c08f099911fe035847e890f01ac243448580d61212122c069048909260348248848f01a4123416b80ce05aa0b3c06702cd05a6033816882cb019c0b244cb811e132a04fc089013d0a76046829c899f023c267429b811a0a6a0c7c08b031d22ee3a091d090872354421480b91be202a3d9c8cd0f6522ce46688b2911f23344474817919a205a3f6c8cd0fd922a646d92188f5b236c3d6487791b622ea431c8db10ed21864318860909b218c426483d90c620f2409c8631025226e454889a902322a440848b9918a22e2457c8c5115d1eee47087ba915b2384456485790ae230a45bc857116d229e42b88a69127215c449488790ae221a434c85710d1229645288c0916b229445a48a3917e228a448c8bf11211ec646e87b090cf2374433481591ba2052394c8cb0e511eee463872880331eec00c47b78f6e00623d9c7b300311ec63d880188f5b1eb400c523980d248e28e0c11b00ce47028fdc1e523f5465e3ac9196a2cb02548b2456d812a15b28b0c09522c11dde3a08776a2ab01748aa515d812a457288dc74122354446088911089bf025c26f40b9812202e21b1c74506c50d963a2836489c3025c27044e5812e139212dc07104b50ad604a82b4855b025415642af812a0aba87bc09521ed0ace04a82b28edf1d043b745918e8616420b8c06f02e105de037817682f301bc0bc408580da021205bc091016d02d604880b48177024405d417580de05d20b9c06f02e5165e3a185968b271d0c2c9458f8e86163a2cac7430b290d863a2836086cf1d141b3435f8e8a0d7a3b8c7410ee11dd63a087748ee71d043b950f3812643ca0d1c0930345068604981a0a2671d1489950eb80e243aa931c7a30f093c2e18691fe9df73c2c0d58efaa4c3078c8dbc06f236d497e33280368f931f244668831062e1bb418d51e981f647a292ec06f03c605c292dc3e105b5482e2198784a3a31d643b74827a3a2209a8d3c1d700d20dac905511f8ca2447a428c7f710a1214e088855a903b229442943ef85ea01a40eb83ef103a469a92cc77b0f0610da92bc2f503ae0ecc8d383f3103b2074466885090fb215c43e47ff91b61ffa92ac08901ee0afc022809ca4a700cc23b5251812607b4924524f823e00da926c07103c60dec0b8524b83c603c28dcc03508ed44268dc829ca1f3025487c47e380aa4422121c0690485)) (q (ReplayFast.packedGroup 6 0x23d449481530bb6278c2ea89d9138617244ef49c38c224de2494c8f503fe176c4f143eda86a024404a8093074a10c42128f9f13863fd41d28431084a3e7c07080970122025401689291f760fb47df82bf1f220dac7d94fbfa0460dac84043ed84da096c13583ec9f77024404a90a1057e3efa1f6c67903ae0fb47f88fc31f763f1477991451f813fc633c82bf008a3cec85390a501ea4ccc8514fc98dfa22943f24929874a10c42128f9f01c2025c04a802d1f9241ac494906f20ce075c1f6826d04b609ac83886791e5245148364fc9856e0074016823c9f3f0adc048801d005a3e7c1d98fc9047a3fc27cfc2b7003a00b47cf823d207d3fd67ce9015209641341b582bf208e097c81e4fc9857a0ae47e44f9f8122024c15e82b91f3d3fc67d582bb20e529e604b80930c5a180a49cc6f1144924a6835901906d64182478c0970126182ca1948e791ce24a4478813b120124a609a81331329239e4738929026e24e2536c75322e9247e4f88ff1123e252c0c48a6d1fea18243058a79149616dca088a5a9feb27c47f8891f12960624536809701265064301860514b615c452585b70c5a29e248fc3df012200ac00e8093074a247c21981ff14f23fd40e8815928771d0c3c24ff58c32173c525488b907a222a7f8cff112960e944d4943b1fea2614218903f04562a4281fc091012a024c7cc903d057640faa1dc3a5003a00b4138823d07be50e6048809505bd50ce2b886049feb0f7c7f9c091012a0b827f8d4331fea06a4048802b003a025404983a5123e054c4d481331ee63fc415e8ff29feb06a4048802b003a02540498271074a247c0a989a902663dcc7fa82bb1fe550ce4c28091012a50cc4c283dd01220254a1bc27105bd50d606f802b02e150ce19282dca8631e943cd46878d0e1cfaa10c3e1284150be1ee8091012a508aa16c6ed155150ae37686f1151550a601d93338a464ccaa13c09501221e0ca1154258dd61ba45125411812e024ca085423864a0b7a542ca850dd21b8c54f4a85950a1b845455421846a0b82a0fc84710814dde3a2937693871bc44e1541d8abe144aa0dc02b003a1d143a1815aa833025c04985770c09505e01d8079241a23021b7c74d066e0fac1b754158eb21dca4acc9590dda27baa09c7590f521dca42ec84310ba1062a08c5770c76181aa07c05b01710b168c682c506a9503611082230e7d502e04682e70fc94e269c483e5016d5026291843f090e48cc267540782261572293c527087e1a0c24354058d061212a01c11b0fc1500627084e727ff18349c853fd811e149445453fb85ea077c8f0422d842208b29fcc105059602e29fbc1eb078a06829fac10f27e7079407853f1821e4fbe0f380f0a7db0bec16393eb84320ab29f4c1e505fe10a4209405380a602129f3c6b10d5a350a9f2c6a70d561a8c69f53e380de16b29b5c57726d54f868758288a7bf4f040788093079d4ed69da83ad03ca4f7610183e30e8a082c9edc61524c54ed60f28203041618543a087590f4e4ed41ec8784a7b305fc7b853d78222040c7c353d58a3a125c9978484a7a70ae490453d1807613bc04f53cf8bce132a9e5c2bb27954f3602e8158a79702743ec9208a7931e9c3c253b583ca104c9da80db04154f1e0ea811b0315495e92b87d4a78b483404e53c3803e08f2966c0f500764b1c328855903524b32946c04b25194f0604a830501e11fae25385870fd601e29dfc12b078618ec8cd53bd822e046c7b947eb8fd604fa9ddc64f039a08229dcc12b23351f8603387e0a42f045c0d581d50316485c0b353b780c200da9dac413061a18cc9d9c7a30f2d4ec633087650e7d4ebe19483dd01560b7a413c2e7062e209c90453ad85ce084c15c8298a75714ac33d8480a75307a40928178a74f0ce41f18360a74b07ac1e2830508254e8e1e29160a743041405c539fa2d221729cec1c90f094e6e1d5911aa73308d41af53978f521e129cac6110f094e4e308858ea72315dc300415d823e06820abc15d003e055a9c7c57123314e362b8858ea717041c2ae447981660b8a237c46f004611e29c4c10701714e1e02d8503088611c29c2c60b0ae216429c1c33b079d4e062b88594a6ff1d9c2da537d8ade164a9bdc7ab0cb14de62b78590a6ef0f6c3c2436386720d8a9bac3db06c14dce4249169240d4dc61539146a6df183426b85fea6db183c9b5c19b0c012a56433888094fb2a5453e5369829a16529b3c5710bfd4d961eb8784a6c72e8c20c536183fa07dc078535f829e0d929aec5690be14d6e186870e836304ec0d8535987d210629abc4d70e5a1b5a9aad1f110114d4e15386d8952b1ba454a5351854e0f229a7c33307754d3610c82aea6970c9421b53498f260f2a9a3c08b011206ba9a2c5670bdd4d0e3af879ea68301a443991df235647840078242a67f024408180f0a67b1e0c287533b8c1a1812394c685115e1ca299cc05b016d4cde27184e708864452963c111258d4cd63e9886ca66710fc24e933189024cbe91e807aa48f079c0889246a65b019c2d288db226e05aa995c7f30fa14ca602080fb095201ea993c65f0dad42ce24d84a721654c967f186831fb14c8e02780b6a643049492e46398c724c7e2bb85fea63b07a409281a0a63717ec87953198e2219ec37c531782560cec0d0531583b60dac0b253138aee182431485fea623) (q (ReplayFast.packedGroup 6 0x1e547a854838166145aa40c211288151fe21f84caa8fb0754a01547b8ebe5172a3cc983134e08ac5465477a31a0d42a3ad0bb1e9151ce41d9206a8e30e8c4665331802e001c998546f89d211daa36c45b28d7219c3e34a6f8dd229ba509c6e9142551a650986e9143142ee24b84a32175519e3e2886b08fd1dc699a809e87431d6c1d08770a8cb01c40368493095a3cd2a31d27906a151868eb8318a8b31d543d0876f0d7e5184507945d28b151864848a0f11ee51742e588fea8bf3c540be8f02941f517c5078a4f0bb2282a507c5c30b8e283aa2fc90911ee16fc481545d80de516e2b785b0a8b351642e985cf141d516651d85d91411515e1d59218a8ab01bc0368f1f0b3e3d8a7aac3a1136e10947aa545384921fe40b550fb84160f7c1024f5580de01b478f836b1ea924961f190fa91c7249447154518c1e1e12a27c07100de10241a08398a89b231c9bb544b92321ba4487544981d2035c2af544780e201bc1ff838ea88b1f2c438849708fe002403c54438da61b54349544185d2455a3d7c7af048550fe39c873d044950f615a82af068250ce1eb83caa86310ec246847ea85b0844a15c2f7048550760ac8153283318642c7541189020344121527d8a8249f444153cb809e040404252b58e06197c349529b8a06494e22184dea1031d843cc47d785da03dc8f045fb8bf6466a0c5c3b305761f5c0c58005002642023ebc807100a20ac3eb8297000e0272905c0b5017245d61ec90faa14b179c0c850a183be0be41f9508185ce4f2a839c1d5023605aa7ddc06703ba1f92702c103036e02d26bbc5791743112c39f4a5785de0922516c05f098611ca4e5c1db02d513ce30684d10c710ed63a4874d0e8e1e8c1da92e123ba18cc18684f314ae26444e589ef18de33042088a2d0ba232ca4e5c747076a1d343a492e123ba13cc3198a571322102464387a3061a272c2068a2d0ba231e252bc61314ae10245d08bc18dca31fa52bccdd19721c043728cde945b19649f190f489e70ed497091dd061a1d245168bc1152e2a4c702870709e64d845df44f3876a4b848ee830d0e922f0454b874d145a2e842088a931c0a1c1c0788a571bca0fa4390871f03120edc4258811113617bc26384f320e635da5e0c3b525c21d343a491dd145a2e842088a5707d21c8438f870b0e02379c7dd8bc103120edc4258811113617bc26392e123ba0c3454d8a9f01e213cc6bd90738aa64cfc89144f389e606ba7ddd2e123ba0c34385870115362a7c9b04a2d875e0ed497091dd061a1d243a68a2d1952272c4e4870b03ca104c10080f0945b28b43098a478dca1b8c6b94a2d876a477431987a3145a14cc32c4a2d8e8e0ed44c886330f463eec52386e5145a19642a785d114353eee3d183b525c218cc8ee830d08223eec32c83b525c247741869073022203c2839c6e51451419e3728b229f7719642a993e301e1295e1d783b523ba18cc3a38609283215dc9c893130a6e295a5d0cca90e0232aa5bbcd770dde37ea55bc5370d9e112c2704a57a5c2477418686330b5e4f8c9b0931c932318cc2b785aa876b1e8c3a4874b0e9a1d1c6488a5514ae37241da8db50c5a1e6c3cb840f08221c2c38080f11b9a18243a586e51ab2154c32c43b58e921d2c6e4874d19221c8438f8b7707d2103c208840919922adc30e86350f2a264432f87210e3e0ed24c8ca5714aa03c44c88cc8956f295c52a87a30e8e1e5c3858ab6876b4c9c36c84c705224a6c1da49919b9a1b946ac8991076e419c4254b778e961d1c3a48dc914ae29543d1879b0f3218dc31a870d156f1c040788dcd0dca35642a98dcd0bca1b9c5ff80ab266e448a4c8c5530bca06245d680a9266e3eea477c8ef13222adc09b8ba0932304cc09d8b2c91df2b745bb81351889238e47188ff027623ba492c991124a04dc49a4991826a04cc4c8506b80de05cc01580f0a0cf226c2f54895912a06ba830c3d30f0941363ae8796a09715bc823c7670e7d40fe3d59140a07b1d6c1d18772a02f1d841ff9430a02b15dc2da4ff58ae21944300931127093fc60f293c09fcb1d9c2d54fc1867e05241b24fbf87ca02cc16f4fbb8c26154c05485129f67007c9294f9f812e025495a4a799e66422c248908c94e7420c84786c9212d1dc63d4877093cf23b40488095064a25a611a82dc92b308d41b348ed92b223b44b489d9a85a26124d7c3db06bd262e15f8fbc92e7025c049860f0c0525a63d483ed2225258e07180d5012e0244a0e495d9f420af48204955812e0244017801d1315253e3788a7292731e943c2492f8c36144a491c6f3127123b6a1588ed12d1247e3048a7891db25541f6943511e225cc04b8091012623b448f892303123e8482a901702c625bc2b7892f272617740bf895d1e46466425a896309de415a497c0df01aa081248fc1ff0bb625d247ac92f12c50fb6a1a83ab123e0fb447a942f12aa26bc4b48619129d25a64b488ec935f23b44d789698baa25a24d7c743129e0f7c905494f91e225cc1d2894f11da024c49189d9026606247f2816312de176c4e1897493171454289854f08e924be377897892530f74a1c48f58756247c4d7874d13de23d4468876b0d5a279a47ac3ab123e26bc494892f231a0e9447a898b13c70cc4099835293b300ac00e83a502a50fb61d5891f07da27624efc7630b612766015801d074a) (ReplayFast.packedGroup 6 0x3c0c7b38ef9022e387c24480e901ae006c0ea81670fea20044f980b7016a24d4285893b146629342cb81892536276c7af83d7214a1e147b18653223924ee03785ad292628dc0c489d507ae1e1421986530419142e036850b0a1a3d8424f8f56926b24eca49893493e701b40378f1b02fa045c0ea81670fea46bc4008f671df204c407481a9027e063402580491eae3cbc94d8f5f0bce27cc7b1520b8c324de24f9c06d1c3e03a40728029003607340e587850866194c13886471e864de44f98471016625927b3c06d00de3c6c08b8f671e4a075494894849ecf010c036806f1e36045c0388f3501ca00940d1919b035204fc3f487ed0fe61f5498a81671ea203041e2809d29623cfa781c06f270a28cc2d6862928b228ec2eb8a4894ef1db4036806f1e36045c0388f351e92387c098848901ca035c0148025003629dca5a8f6102fa16742dc849f1ec63d5c32994b71ece3d4498a87f5235e4f1ca5e8f251e0606849c285fd07ae482c94f54bd80da01bc78d811700e23cd498a87f5235e4f1c8f282f501ae006ca428ef924d202d41688f2f056e3cfc1088296a90b010c0d5813ea78f01b40378f1b022e06a40e5813f00863be27b3d4bb085a01b40378f1b022e039c072806329723c9404593c708260da4a4287951ece52f429081cb238e03e477c54bd81ca035c10153c780da01bc78d81171c3e035c00d83af07ae482c77c804303564f1c09f87ed100552e60728025297152ee036806f1e36039401281db03aa3d4479294b983720efc0d054b7a95a01b4a5b54ad8052006c30894aca96f387c3c254b594ee01b40378f1b0ca216747b14a778b7e1714a2c8a76a967185c2b78594a9630aeca57c2bd1e8609c479754a785d2529aa4dc4952935529e1778f3aa8cb1f1403b5455857e0282a26c623114e1ff2806c3690ad53fae1f282029e1f08441204f0780de4482781c0e5004a466c1ec81a2941f270c2af476d8eda1224014801b141e184c30a861108e2009400d815500da3c0c78484a720193c0e24d848d1e0d283e787861d27c627de2448a0e8edb3c3c4fb94ab1e063faca32861d27c612242cd8a0f27c61db27f5c06d119618749f1806f1ec23c6c7b2864b0b3a293c3b6c6590eda2964788c5dd12053c0e30e93e300de126c2568f03207127de4fb849b1e225234037944d1cd23faca58910aa89b27dc0bf8f0f0c3a4f8c77e4f3981f60ba445487e10f8a001403b4f1193ee3c3c30e93e300de126c8168f0382fe3bf62ce890293ef3ce424480e901ae01b44fb8efd1c3252342ad80e501ae009400d86572216071c101944d02a53bf6a468f0f13ee52c479c84891dfa3c0c7a292629e0701b4a538f01893212947ab4efda96201b477e8e1f24c53bf606b848901d2156c30e94b127c6166c52a8efd28aa195c3c24efd84f2142417186ed12d527de79c8f0f0c3a4f8c24480e901ae01c4037806d00c63c0c7848f051c1a3bf4780852903ba16941748499091a3c44783901313ee156c52a84e90a120c541898eed22b209e40228efea02703a406b855f0f5610b43c24f3980da3ce48098f091e0a126413f8f10a0273ce424d9007096209fc8094f399e721e0407280d7038e4bc41014f39891203a406b806d1e7252aca578e1923a952bea55848901d2035c2af849b1d82442aa55d4ab24af126c25690c29e73495c79c546580da126c46584931ed9495e92b848901d2035c3d1855ea89f129c25890dca4af513c3c251db894e3b4279cc30f00da09fc45f8f39296a3d8279cc49909363db2787cf3909363c3a7aac21522ad3c3e78794651e721e8c2448f55094e12b486c90c31dae52bca5950e385de476a7aad4651e1e3ce43288f5493e727cc1898a44a0cb1c049934fb781f601c48328fb7007e0afc92b88c09eab1e8c24490c51db2129c25690db21c63d54a5954b5a01e09fc25690b49e735194787848900da3ce4a5594b51ec2127c7ab87a300da52bc70f94b2a96b52ac0368489092612347ac87a3295e01b471194b38f0a52c6012801b06b6071c0a954af8052006c2c694ad8c2611c2a55c06d29533d242498f4a9e733c3ca3286511e71529e03694a59eca12347ae54a1891a3d0a23dc2e904220afc8ac80a108f61f548fc8242a8ab01b47b7ce1f091a38727b5c74d1eb747b48bc4f458052006c3a184749e73122407480d700da3d347b193e328aa124c24c848d1ed63dbc7ad82791eaa3ce43be87ab04fe27dc2ad8a551e8a142418982e312d53d56014801b0a0e16342384f3980da51549f180711e72389407280d71206177452c8f550406071c3c2544f804a006c3a2874302b129d63b0944e94df29bc53a5495a92a516453b85d114755196a4a945914ee17442e28a3b28f6293a808c07128ca426a807c4ad09624392787cf0f00da3c2480884ad201d404678790110ca25232787c49b1e1d527e07480d70ab53c3e0368f0f29421224a24949ea917270ca4554a180da5282a51c7bb119d5286328949f89263c32a4ac6492929527643891df226a47840068166a937123c7ac54998e721ccc2d849258e8a2492a4bc2f524615256a2c85d70b9616fc524947b14b11a6e8c683548d2f1a6c3998696a927185c9bc54918936431aa47c491217d52362449448a91700a400d8474a9130044243548789ae1b5aa42c07100da3cd417b82f51ece)))) (q (q (ReplayFast.packedGroup 6 0x17ee0f685fa93e70c144f951278f4249da87bc7a72829439e0f6931a839f015c0e750e18da2459286ec7a122e5436e18190f6a1af016411e50d3a16a2792862c6830f5d42de0cd8602a16b022c046934ea163036c06e82af006a1382851c539060e03c284ec737079142661a08390a10f1aec466507b8d7e4e6a83acfe524c141b61ff9080a0b70f541e450518b0e0502821c75f258940ee1e583d107ae459281bc73b0d3140a621293b4a03f0cec1ea83caa02710ec2415011820e02ea6fcc537060e1b4c38747afa6621eba52bc21514ad35ee3af85770c7616aa6b8c63b2721291e3d1879a94631ab43538df8935326a451886eb0dd235c2518c9a91bfe1bbc6bd49a98dc2291a4a5c9a91522252c518813b08ae3952807c6110b211aa635786a90d6637f27efc49713a9232e7ef88ca9fd70f3c163915e917f3f7c45f8f6c9fbf126c8074d458d421abc3568d449a7735049f28d3a9e8b00ec7a245fb825a17ea7eec06d0202449a7edc21105ea09027e5c10126453ede02891169f2f15c4300415d83da05727b3c73f245a3d8e33180369ebf1b4ca004f4d821a12e4042456d843e15b27a2c0f5278a01da7a1c1e302064bb2790d2fb08253c7e33284d50dad35de01184431aee0ce4a0e4f19823a0dd40b84f15842e096a789c2a705b516ce17580ff0e3a16ca788c05b01692a5624f84f5008e03e428e843b152a50c443691df10ce220c22c85cf0a812a5624f84f5008e03e42de85c308b22a542a04f038b7a170c2e48d9c8f73022c035859b03b21ee4a184eef80aa12dc0424a4f840a40fc1014a3b949e28ec2e08a32949f17342dd8a4e902f196c238c6a329461daa09ec6832855018e031813d08e2126c037806d0912039406b8e0f0926123424c8f1d1e323c8440b827f1dde3c54a4694ad0ca24f8c8098f1f0b363c4452c87a70f0a09e478982bf1fd625aa77ec6170b2929360db80b6946f179432349f78bfa068a4f9c3bd22b924d6904882b281524261b493a48edb160439f447180c6126c031876d026201b4249848d12123d644f989f7091200a400d893528f611c24f9c063091a124c03689091eb21db40be859f02621224a45890292131db40be80630b3e242249ad4932929242603789030b5a194448494590bae2472285c7350e7a0e6209ec76d027a05f4031806f00da126c78b413da956122407480d70abe04f4031806d0ca24f8c7a6859b12050fce0ee85a502cd04f624d8063827a1db40378063205a05ec2449257289219449f18efd2189018e09e876d091203a406b850b126a018c0c084ad096242d485b855b102e3f2c07a803d09d20fcc3e3807687e703d4037902900e2421c01e80250fa6027c0508279035206ac83a9051057a0fcc85192e927ee0dac8584063891224d43b6813d007a00a400d80fb13e605ec08b8063102e404417491e90f8e1f348d7883308ea039406b801b0b0604fc0d480b5056e0c5c49dc4150405018e4f9811702f603ec098848901d2039406b807100c624ec8078a4d1e0612c484e90e105d247a43e287c70fe61f4c98a90d7084a4b3451b90e69e0700a400d8a7789f6441c9c28470949b12c47ef493b93e605ec07d803d0912293480891e90f8a1f1c3f987d304f224ec2568fda927700a400d893b09d211ca526c0e901ae156c27d84e902f603ec01e80770f8a1f1c3f987d304f23edc174893b2222293249dc027013e02840d59455056e0aec49d9043274641b2526c0631fba3f6451bc1dd27f927ce07d803d091201bc2568181096240e403b903b0f8e1f4c40b8f97293e13a405082bf04f2407a40bcf4501d2035c00d929d0a124e22116c2bf04220ba48d489f3082a1f5440b91f9045a09041a68369075927ce15f809c927701bc80f907b022e4c5249ac13d0eda24d449d49db8626107249ac50b2166476c24480e901ae01c40378181094e40dc84c811723d21f143f9855f00de40dc0389099262a434c88586512972436c82d81d925d5142e49a827f0a1527564ea84a3095243924ead0d9095e437249dc4ad094e436249ac27f0862122407280d7201e24ec10183e5126924ee07480d723a924d621880e701ae0cb2285c4891e8a3b6c216c4a91da10fce01282e905ea0bbc85893f7214504f6036876d1e9229dc09e420d811a08543d8413d80da01bc78d848901ca035c014801b02fa142c2c185870ba23d5c2388935027a184c102413d80da387c09e87850866083432987a727c6296209ec06d00de3c6c08b80711e6a0394012842d2976059c3fd881d027a3c940d094b9075e3d4417a836b07e504f6036806f1e36045c0b387f5235e1f4c014801b08e213a40388f3501ae022c09e8ef9270e142405a8f5f1ec20b4416b851b1e86529c07f9402827b045c02192170356028c09e83af056e0d341f349358912142c2c18029003601b42c38f5708e213a40378f1b02fa045c09880e7004e06a430d89351df2010c49d8f2503a207541ec83e502ce0ab43fa8f3f0fa6027c05180f7295d24ee0368e1f03721e14219893b0c3a4f8c481493b81ca035c0368f630ca6082a49ac4890052006c238807100da3cd40378f1b270e14240598f5f1ec2023c45f851b04fe3d0c17480ff0fc207547028f248a1701b40378f1b02fa04c407280251e063d9c77c850b1e4a06dc0d1450b80da01bc78d817d0262) (q (ReplayFast.packedGroup 6 0x20daad7c1fb01e156b622b84551a2956ae06988a30c45518e1989462ab531e849cd959f0c8d569e19895a5826e0d4a921c05d2485568e30c92ee981f303c37086e70dc630429cfc419273e0d4aad0c3a9119b1afc466559f8f42437429c939aab3b190c2d654b18a9252c2acdc19b2ab5566635f912691771afc45d55978bb23482acac0ed0ab1564e07783072b1d564629c8646ab1f1e9482186470f3956360948174ab171d743cc55898222082cac3c0ed0ab956162bc94d0ab07018c50c55818af21132abfc53509c555f62bc873eaaf746bc4365579a2e217aaabbc05b03a155d612f869891af14d427048af91ae22bc34255738ec61a62ab8c24f0d3155be30e879aaadb1d9434c556b8ebe54eaab4c1d1020602e28b9c63b22e51f0618987c0aacb5594a4255678b9a17442ea8b0caacb173c2e98d38aac30cc43a6836ca90b2d4c58a85cb1669375e3708dd6a713018c47b4d239a464e24a429560aac7551c1e44d23aaca348cab155659b0636742e28d1a9a4716ec2e88d22aac734e42dc8dbeaac336342df8d20a2bf065c8af555f89c6557629a85372775556e1ec954103ca0f2aaacc6190b2d555e1e583cd012a551aaaacad10b863002aa9c093012a0f32aa8c5392239553e2ed85c10bae2c2aaa6c56f29a1552e06a80df04155526aa485c90bba348aaa4cb0d0b8a2ce2aa3c347069200daaa2c09301220742a73d4e72a75550e59f84c9163155060e881030415532ea658514aa7f0bec157553d860e1e62a9dc7a507f61e6aa9cc44309c146068c085eaaa0f541c373919ca30b158c39391850b2954de1a08409079554d61a084090791543642d841c9ecf1d747b3538d8c164e32a83ce090dda306a9ddc7a12a0d37fe1e993bb0f4a5432607cdff0dd21bb46074dff9bfe1bc460c5533836a068aa98c1710b6953661a094d9023e0f3aa97c617015e11b428b552d879e0f2c18282aeaa570d0482555298e760f22a93c05f08e554963b1873eaa47182c2b8952180c2547e02e8594aa3b1d041a0875b0e7d1f063e0876aaa370d041e85519861e1072a8bc5651b6d465630d9194aa2b018423a54f784aa53daa89c5cd1939544608180b4a9b30d041e794d90345543e395872d0d2554361fd909c915b22b4467475186621d443dd518b87d2462aa85c765072954260758202955b04dc55655078eaa1e5aa82d50317ed53963a494e4aa0708aca80c33106a12e862248ba0a9ff16ec2e68db8a9fb1cbc3c254fb8a6e03c2a7cc3d306820fd41e554f78eca4262a7ac059016d53ce37286e31a9d53c618782daa9df14bc32c54ed84aa1a6220dc81310c20f5c8a383c903060fa40d7841b01320c3c16f4d699bde1bbc6b454eb8dca1b8c6b354e98dca1b8c6ba54e78e6e456aa72c6a30ed5538e20487610f3553868c08588a9bf1d8c34954dd8dc636e2a6dc4bb00aa130a84ed09d0f3553661a084070791535e3718c44a9ab06c49aa90b4a9a71b845445075a0ea16b2a68c75f0e7d533e9038353066231b2a66c7630d39500e1ee9402a997139c2978516a9935314a63cd330bba2d2aa62c5d70bb62c3a8b7d16f0bdd493e04b858f0b22110c92753698c2e11b49b454c3873e0e3aa60c3dd272d4f9e08f815288f703dc23d4a9ba7ce2a6aa5fc7a1273528760318a1ca97b060c9a754bb8066008c0ac54b98062466aa5bc6e31bbd52d639385eea963154407853c98e824f22a57c579006d52ae20494aaa95b1e943cb54ab8ec21e7aa51c537060e528aa53c75d0d39528e15a803509cd527e2e685d11a6d49e6198927922f1526e39c87330b5552561c9948d83d204940d1548b8222157a9ddc3fb277552162e085d71a31232e2bd873e917f232c45f5483a2f251569cf841c974710745d1876aa89f1b8c6814899a2d22262a22c72b0f0950ae3718c54a7771e949dd53978e824e5aa05d34f22f64802a02c6e119e5500e19282e2a7cf1b8c9f3446988d2145a6e6c6e91b9950060f080f0a7fb45a48bc53fb826e04ec55a53f5908e43b29f3c6e11c054f962e585cd1a8126764ce86e9134128260318a08a7ab1af434b53c7843e0c0c15a53bb8f3a1e6c3ae8df8a76b036c06c82b5006206829cdc7550f354e262e585cd0b6e34aa9c3c5c1164d4dae6e886e91b8d4cb659d86e9168108260f08208a64708dc171531b864e0b8a98cc6e10dc62eea98acd950dc63662633c6e10dc6368a54dce090dd23802540ca810dc21b8c5434a8195021ba454d4c6598be1b8c6334c5b98ca316c3708c5c98cb1ba43718c64a4fb03f493e418b85d6062a8ddc1d7237544260eb9108a0a3012c8284f5f8a6e3d7a3dcc5290f714c2e07e94448faf02243eb52fb80d24fea976c0fd27a94bae0ee932ca5d314ac98c51a785ea469a8a5c521229540ee39d903a9fbf14ec7ef4fdd81223f7296fc10f26154b3608c9484a58f0114a2a420d80d20832962c49d29354a9624d944ea14b07648524ff58c223fd2825c74320954a7e2959404a53b1a8c9f3529181f24a9293bc1e72775485e17f93f4a3d303e496f429785e20a5a46fc52311bd23760ef88dc91b701ac46d48d58076235285bc60f216d27de0f689f6a3b7186ca4149558c2625528eac1e302e526463af8990a2e7183c9b5516583ce4b1a460c0f51181456e1e9915aa2bb1a0c53e506d8f4a41b282dc33b20b5) (ReplayFast.packedGroup 6 0x47360f0809302224732b59c2050406184c97856b183c20682983c1cd260d5abe0db81e10342009499f524181fe4902b56c87500315aae0de81a2a443019491056a981fe0c642a196a7910e20d2b52c1dd0b3a5892b51c52928615a8628e859f286105063fa91af02815a7e04a830301e15a76291843f08fd4b7625384f125b95a6e09289f68fd700f43f55699885610843c2528f83ba4a3ab4bc43b091a161c22c5695820e14bc27f80b70046137a7cbc60b1f2d5a4e3d2969187be5a3e3a192fea8b329bca2c89032d1e176c52c568fa8b2018cacc8a0aaadf0fa4ab7568d81f601eab45c39f288d5a2635f9470ad0f0adc04e568591d21bb448c566d88ce23eaa2cca6f28b259b42e0891cad07197c9a9568188ce0fe29b6d16b03594d2639b873503364db41ec9348acff26fc37489c8ab37183cacd567d87b20f2ab3dc6d309c159e652286e9147959be3748a508c3f062430f4a2194de59bc3af85c1144128ee09d91789443018c50587351476466451048fb91f61bbc48756778e565142b3ac333076d288651086ef14a159ce361870eace31ba454650df8922437ab37c7550ebe296448e966d8b8629bab35c6170b1d59a603785b08f770ccc3dd56678c161e12b32c33707d60db29a8c3d726a1598e9a982a72a515806183940d28794c2e28e930aabd302ccb00550d8c1e57a2a51c6d329453f760f98fdc9e270f5c78952c781ee4b1a93bc10324ed4e6e3d0939aa72318249c841998c1e06626e7c3d51b9d475608e91d49aef11246bb422d81ea08b223dc06b08f5471e03391c6a73b0f7c9ce528985de4a22a4ec0672939472634191c9027951f6251804100f15156045947c858b515490342c385860b14a86432186520c84078539b8eaa1e5c186939aacc30f94ae6565f80a202129ccc3e1273159763ae870d0f31596e1f08784acb30cfc1b0565783ca0c3432c9655822247fab29d1932ca345ac9034cab8f320c1ca9e83cd0256068a651ccab0dd2328ab27c20129d14d8e9b1876a98fb31f43758caa89a313442ff564d8f464e52b25c4372c930c049f854e9880610040784d7da9d238243758d7cac8f024404b8514ac8b024c04b8604a93305b4a4c564382da16c2b20c16d072958fe1c9825f073158f629285e728fd585668d9614ac771cd439b812eac73040405c4a1190ae18120c5c0f7031518e63078638921b24342eb85db11f1243648685dd142158de39d8733072558d61268224941b17242ee8a0c8d231a4439f4639abfe181431c81ed01e158ce09181d0ac6307848cd562f80be0562b16c037032e555aabec7672af935362ed8d4ca72318a49c85555aaaa302a465c7631195427e0498095079d262e84f898b20d152e6a5c82ac90af025c42b562b83e60f2a823c3eb076d33d668d90468333066467a50478aee411ab14c2fb0559565606c9594ac4f07a40b95291808e4a426e7c33b06c136de0f5919a9ab736dc6ad8dce90af110c01b48558df6215c42a5625822e059ab11c3050569588622484deac3f0e541c881ef02e520ee41d8350ac3b0ce48ec55c98672411a8ecd1d9071d44be307857f033244bc46b8604a25f183caff860109c206648975517ab92545c6c94195832a18026a4cd490dca345ab0dc7651a361cfaaa7c03d00f15526aa79548ac330e54b0bc1290e7d3d2624a84af1e9158563b388caab2f051401b5565867a0cfc01b4d1b8686346a922c05b2489346e1a280368ab314c42ac4b0d961a2c242ed8d1a961b17542e68b0c9e7301a479c548583ce55026ced565290a565c6ce56139f820d9419e8036960f053c1b34b0196022c1ab08c61921de00dc0a38590ac1f02cc497560d9fca1d9cb05c73d072158260b7937eac0f0484091873eac0b0374076820aac070d141c856018c361452affc60f0bfd57f609385b0abf708548844cf58afe1802676c5690bdd0fe651786eb15490fde1fb83f8960f2c1c67a4b0199da16ec67685d5160133f667e85bb0baa2cdaafcc01b005201b423b84bcabe731342e28c30abe357cc2dd85d5167d36062e48b3299db33b42e48afe99fb2ca42e48d808b7357c42dc85d30b7a34aa5efcdad16ca16f46e84b0799fa16f45834ac197be17442ea8ac097bf2f7c2ee8ac4abef17442ee8b26abb700acaed55f5abea16ec2ea8ac6abeb2fbc2e48ac4abe736242e48b30abe3363459a85c71a4116e658a85b9168557be5fb8c010b7a2b42af6c5b125b216aa630c6a30d5a3182af5c61508ce153c2cb81c50a2d57a60cd8604abcf0afc7a255e58f4e40f2af1c6590c6a4d82af0c28d00a60a1a352c6a51c0d356e2648d5aabbf1eac9bb55ddab720d7aaedc01d02b25512aecc3fb25c14be63d192f8abaf30741158c68abab0e8c87b55d3875243da3abc26307291ae63ab87a70d7157461ec840d03260f2aae7c3d92b9b18549e455cb8de2260aae4c5670ad23632a9ec40b2a7a0f22a63c5530a9603c26dcd5c91b724acca6355c98b922d2aae3c6190b2157165a585c91b71570e2e085db167557062e08d84ab7f1d8c39f8f638cc23d8aab8c6632ae156f60cd83caab7711942ca55b9846608e401b55b78cc21a62adac5790cc254929d8c57927611f0635687c098331bc437486e3183156ce3218796926b0b9c49a55b181fe1c5417691a2911717542dd8b388b13222c2c45579aaf2))) (q (ReplayFast.packedGroup 6 0x5eb66308c590d4e3172bc8c1a90ee151de45594770e4a19da996c0fd01f63ada0b4c11702d109161088244a3db1d348f695008d5f21ac44645858e561cbcbd697cf026e4cb42c285ab16751616bd686af0b0e1614be781372fb61744bec86e916822d74bc88b12a65b5eb4be781372fb6173499686332ebd5f7e03e97dda47a5a72bedc7412fab2d6c3748b64ae3713fc083971aafa303fc18b57cf8e821d14be79783af06317abe7c7450baa5f5456e57adaf5a1d043a197d10bb65f3abe8c7432fa22cb2bd6d7dd2fb65eb2beec7432cd228cabedc7432fb636143748d8aafb75e643bf92e123ba4be418697a72ca95f6632d87490ed6205c468834f115619dabc8c6bd2f215f5e97091dd25f210042019654afab1d14be9c6e915bd5f463748b32af9f36943748dacaf9b0844be5c2e904855f2668f86e91a395f1e71397c584f23862be1d23d00f95f066f986e91bed5efebdd97bd9ace1bac6f857bb8dde1ba46b557b98c921572b4bc86b10c951aeb4b946b00f95ede28e910da21a5a72bdac50308ed040626084c302025ece28493388ee303e4b4e84ef0ee15ec63a0874518be04ec5de57af83b65892bd6c7432f57366c3748d94a8fb03f4a3e57958dd21bac6ab578589de49f2bc0c02f2f094d8e3a69362a7cb36949f28df29a431744690577b9a664f9468e46afaef61aba690c5d71b2930ce3748d4a8d5f1abc61985d10baa2c4c3568b0e98671d0c61985dd0d622cb2619c7431a3a1ab468f46af8e821d0cbc08c331b4a36b43578d20986704dc61957818e822d6c5b286af162930ce3a0874515c2174c619577baf021a7c3a087452f225e74bd497952ef55ea63a087431b515e9e395872f03ce078c2d7579daf161754bce8b552f4b1a9c5ac4d979b2e176c5975795af2a317c3508c68af472b841158b5aaf4317342ea8b4caf3f2e9c09b8b7aaf3b5e2cbcdc6ad0d465e4abccc1310efe1e043a187452a8a239abcbc5cd0baa2d426d4cda51b5a1a846d457958e825dec09b8b650d422d6abc9c5d516b95e46b34872d0e561d0c39786930d3216c42d58255061607c429c8171286a007c01980f10106130c26094b108ed37f63748dfcaf1f0b6c607578b8e865e2cbc6c6a70d5a367abc5c7432f13368c3518da6af0f079c2d756698e561cbcb3457858efe1d0c00e80970a2611dabc1c6e918d15e063a0936b2f02175459d86ad16815e063a18d850d5a362abbfc5d516755df609b8b64aef71d043a28b5f026e318a080c1070202130abbcc04b2d2d5dde3bf872f01c659143234ed98b3e167476c57758eca0e62bb9c65f0db15dc684a903106d642e2b25c1e703c2539aacfc3fb2b3e52fc86e83d30f4a592aa78c65f0e021b6282dc2db2316416a20bc3eb21da105c14894f0a5ff1d0c1f292fea54f0ccc953576f889217e4273576dac0e00dabb5c74307220e540f79619209605cabb4c7a507ba0ffc9a5533b87f610da0aed33b02ba17fabb3c65f2ecb1c04bb1c6bd29bd41fe38086929e633cc424d907e8d771aec893529980424a62bb0c0fb23695d7e5a586e916a15d76380906caeb70424102575982624de2b0ad615006d592629c9648a16f135c85b57578ebe19143cd5755875a0a1ab15c1ed2c555d4e3ae87010d295d462bb9620ae9f03ec38e9706a3af475c8da4bb78d5a2edab33c7432ccd5d36304861503455b0e30c96c2ac73013cb1c574b93861844ba4c05f0b1d5d1e15383cd07921cec09589f70db95d1608f81230c015d0e30c8594a5cf0e749735741812a0c1cb2a4dcb9b962d7c2de8da8ae7f0bd4123560b8e6a582a8e8c67f05ea4742adbc7632ae256dc01b50c58a564312a36c041087a13c4a36973d81ea01eab9dc70f0a721e6ab9cc3070569481687683eb24095cde3d294e90f355cd630b8596ae67044432c51c98a56084421d848d23915cc60178472ae5f00ec04e572d8236059ab95d60702a550ee308943aae534ddc0a95727a81a0ab2b92c1eb078a4c32b91c53524a55c8615d82e7062d5c7ea069160a3af475c18b571d8b3e059ab8dc52f0ab55c662cf85deae2f10fc2918480ae2b00ec03c4be18dda1ba45f0571381b203b42ad57118a5e54e2b85c01f2e150ede19b83b6ae1f07c40bb570d811a022c7ce482784260ae4413570b806611cab84c03500660d2c916570785ce0c6ab82c4fb0ab55c0e43487daae0304240f1820aadff078caa05627824a589ab7ec05122a15bee0288158adf337b46cf85cd1bf95bde33e942d104622dc35a56f5a6821204b79c0112de3005c8ab56ef8dda1b9c37c46ff8a5a1bfab76d3cb05095bae26b933aadd318243168600adcf04740ba56e583de05daa77c62b29de17fab71d16b23255b863058d70adbf03eca30807aadbb01848dc823cadb75b5c5f68beb0d5a2fa2afed5fd0e7d5b66030823cadaf1a7c89356d58eb21dd2b69c3d506c95b460a793a688971ce430086050896235ab67c75f0f2e18ecb66c53509bd5b2e39e87370b5d2fc65f88ac90b9a2b12b64cbf71816173c5684bf18bb617545f855efabea57bab63c623031a200445056c5861e0a32b61d0ef0b1d5ae61ed96b8ad8313742ff56bf8af616c2b5ec3d3079a0784b2a56bb8736461ab5cc39b25cd469607f851f23495ade0308856a71713fc9c5476f8f4e1dba681cd030b9a33bab5ad2470b55) (q (ReplayFast.packedGroup 6 0x47e40098248801f00340079452a2931c5407f82e506120c147bb8f792dde3dd48719149305d41ce17282fd05fe3ddc7bf821506d609243fc9072b0a33dc4b0bc3871efd556eaad8213044e3e0c3468f8b0cf203cc06e803f093a01ec99987c50f8e1f347c28825021e20544198f7b05ce0ae49d6822f06321b0cbff871d08863e1c27d84e0a4cf1e547c45209824e585a8d8d1b100f5475e17382b923ae499c904506b8b321694835583b83ba0764c1d5839b0723bb2c27c86b304e43ac7c186790d1a121424e8f8aa5a34b447be584d9efa097c7ba584b8d860ad2c24d6c91ee9611e00a801702ce1fe4121584590e221cc89a91ab02ce004c121584380da042c0785841811a0bc48f04247a362091a9dbd22d276d60fe7be837b1ee160f60f881729e9b084417480ff0a7214dc7c48f85011e147403584931e9a21cc8ef91ab23c209040ee81d906d260ee7b893211ee53d3621f8f4d090219fc7c5583989263dec07f803f00f61f14435914b1f1a14e429b8f891f0a166cb4e583582124f5c7769831892646b601f9440a0d705e47b84f4d887e148cb4e84811e9a3e34341826f1eed3d362cc98310b3e3dc40f1810902e6589c0bb906b003e3dcc1b48301061a0c1c1858f4d1ef63dfc7bc8f771f0e03fc10a91acb06314e42cd8f88a88303f403d45b394fe0424249806d0a3a01acc1a8011002e10fc7c29839306214dca20867f1eee0c2c07881d303ce07947c48f7f0c9616ccc1b54418212124c036851d090a16642cf859b1ee23e240f1962720d6592495c8f7306163dec7bf81d71eee03fca205835b06a60e67c686fd306d60d608484930a3a60c4240847f0cfe16642cf859b1eee3dc47c4830b03c614e4835583194fe0424249806d0a3a21cc8ef91ab110660e4c1a8f7b306260cac1cd1df1106124c28e85391f12192cc1998379ef660d613e8f7cb06703fc38e8544b063192c7c481e701e20b94183830b1ef23ddc10a867f048560be15c8318b05b0dec7be582b8cf61b242cd9408b05314d4bb7582786ee3df27aac08d1ea95bbec1096eeb04b1a0c29591df23f21204c11c0170279608607f82f7092e4312b88c4fb2e215bbe77696c984ee3df2aadc1091dd948c67b893d9246122f60e98e2b0f2a3dfc0eb81db1ee63dc42fe969b024a466c3c491749167063c7be46fd8e2a0bb407f86fd063219ec28e88b3117a5bba459c71505da03fc37e83190cf6125445986f10d691bf633d82ed0e2a147441688770df9452e7bd82ed01fe125c8628f7722964ba612f8f7ca2973dec8a58f8b092e0bb428e80ff1eea00fc03d87c50f9e21dc44392e90dca49028a5c2ed01fe125c8628f77205309b47be46fb89363bb20c7c1d324ba00cc08a8127024a5b240bb8f731ef616640ec81d71f123dfc21290291f061e5406d80dd02124f5c2498f8d08263bb438a86330c760ebc10381a92ab6186c26f8f852d3a21b443991df10022294441818f0df613248a5581d8f2a3e32b64d3211ee6074c0eb81771efe043c8145567827a3e0a8c3c2831ef9451e341843b0a56121a345d3732ce90ef61de83e522c11a1e34586869b3b3674586cb0d2ace17742eb8b2a956b2abc55a85cd1579406e1af918700ba05527c9cf9315961bcc58e4f938de21bbc5614bf197e22aaa7c7c56f0b5d3c562ea85db1b292fc637888ee97db3c541474bc787ae451a5b5cb6b057a0ae47c94b6b9f1e0aec80d4b678dde2fb255fcbf12d912aae5558abf16d604dc5b34abf826604d45e34aab958a2aac09d8abe832b183c0ca4e619cc239f4c0e8e48b03f3bac76d86831d3560762cf8584a82f03d4a0b57b580b61d0cbda581b80be056abdac4432f6946e63a180212371606607e84ad0a8a487403c4ed99cd2395c76c85849dbb606433e867f1db9606674e867b1d25605e2c28e0ca3cf479c2a15815833a407ac09c7e1293a604600a847ea28f451c0f583c8b01f04ac0d0565f821a597a7aec587091a2c222f9c49709163d72280c5010be65c8ac06c56f2a49518e3a694629e57053c795580b84aa0a32795c3e30c32551254bc097012a024c1e683d10f061cf43024a7f950a3cac54b8a8b0d4e29fa54bca971e55508604880952841244e48985d5148160268048ffb20063ffc07f8826952f1a8c3568a96b00f025c0488512b00b0f4c84f49e79e76279a542cf9f15095b5e39b873b0d253caeb6b8a909deb0f741e988ec93ab1a7c24e89d49de76014a114ef19de63cac77882b91de93cae15d82bd1e553c362778f0c955309ac34c4a9195221ba4554580587f60c94476580381c2037c4768412a06f1cdc81b580182c63f9abffcf750ce63e02bfec6090c095fee04b80950db9508e04880952ff223b41ee9422aff30254049923aa6970f749a557f784aa1a6439d8390a707025404983d7079948ee1e983cc9e77025404983d527053ca646d923b21492a7e4c08a9f052a27ba779cef31e520afc79d507f8eba197c83f57f58aee181abf9c03500660d2abf8c3db1f815fbe1eb82cb05fe0f3c0f580f0afdb0a9c1eb8f132fd70b8408280b6afd30f8411a82daafcf1cb439587410d8209a434e57e59c4e5f3c77248c1a41a2302bbec7410e861d14634977d1b595f8e0848052afc3134c36b57db8e621e0404a8091213e0b7c47657d98d3a1b02a76c72d0e5653b2be7c4971db5) (ReplayFast.packedGroup 6 0x1ed4aad88050d12146429c85370fce3e0c7c48f8510fa179c852843f076623742674689aab6201437f87b5024a3dcc1f480cb1eee049c01886d10cf23e0c37386891ef11b9e0eb80c9022a00cc10a83b31eaa438c0c88523103617947c291e509ce1b0c14e46898e021a22368c6ff2c021ed40928f73011603240eb80cb1eee01a40938129287a1f9441583e900621b443448f79042a0a5c37391088da301a471586c30f1e1cfc36895faac031bfc3da81251ee6022c06481d701963ddc0348033024e04a4a1e87e710fa556c40283e9022a00c47c496011f0a179c85283b31ef21a24c13c6c32e3b133c21f8f82ac033dccb0096f189ce13843068600ac0301a436186d32bf757ec7bc543da87a3e242948f82a87b38ac7c1943d0a463e12aadc6ff0f6a04947b981d701963ddc034808b0192034caad851d1f05556e37f81251ee6075c04580c901963ddc03487b501a600ac01291c10a32546e9eb80f0a87b1c3c806c6cf0f1e1cfa3dac02500564704079985501e214cc7c346ff824a3dcc0658f77004a00ac8e08f8d0dfe03ccc2a80f11f0e14c42978f831f123e142f3859b0f69237636186891ef11ed6293985d11b91bfe7c681251ee6075c0658f7700d2022c064869123c2477c37f85991f061a0cb7884868dff04947b9808b0192075c0658f7700d21a443f288a5201a3e2437f86831f051bfe06486ff0d861ed2806c6911f065c3c0658f770d0604947b9808b0192075c80647b5824a3dcc0eb83e901963ddc09380c900621a247bc8f550d2314ac7c14689856a50cc15740cbb05a032a2d9c52b227a3bb48a5849704d21ed433d8f8a81973e0c7158129024e00c412d82c71f1a19e40928f7301921a242d98eed019614ac08a803130aa03ec7c38f7b0a5e14c41348f851f123e2c21f85e7093a1204c15886d1ef2200443c90a50d1f133c1d7984a819716cc0658eec8d1338ac09481270062096c1638f8d004a00ac8e080f10d123bb489e810d1f0d1a260158025238203c40798129024e00c412d81251ee6032406543d19f1603361318f74819738ac1638f8d0a5619e404591c102ee1d8c39f86891f16127445987b4819300c471582e501920f447c6868f04b6032c7b8812702520b1a065c02b05ca00948e080cb07a23e3401880c90d1e096c38180f10d1a3e2c33c8f8301a2033408a8691287a0924776849d2e3a058c2428f7d10ea097c3e798351ee950f62cf816a8d2300ac17280252382032c1e88f8d00620324347825b0e0603c43468f8b0cf23e0c06887fd10ea4f5c24a859f09091a3e06497ff1ef60bacc1343d187a20322065c0c901963e341e8c2ed30a50bbe347816a8197032417281150062032c29985390a6e3e1c7c18f891f0a0bbc12d836909260f447b885a5251e1a3e89b969c87a300c406482e505de096c715812502520e341c38f7f2c0261ca177c70b019703241728025005600c48e080f101960ad47bc870f2ab66132065c02b05ca00940648033003e38acaa380cb0e1e0b1e3478690819700cc0158025003e551c1d780c905ca045401881290afe04b47b884e71ee63e1406586791f060b1c7949266858f50cc2b683d08197096c204943d2a350326012802b1eee0bd41748f7f1ef6485c7bb82f71f1a14dc7c28f83087e14e47c482ef1ef20ba47bd82f51efe032c06482e5022a00c438382af056a0b1c1d783c51eea3dcc10890a510061ecc01f97c2b0fb1e44368873eb0f703340ef818f06f23dfac3cd1c102e561de0b98f70b0eb043c078587385e23de2c38c67911863e0ac37c52105f247828ffc30123fd61b637a80130d2d61ae41191bf10ea1f14240800900f961a604682b923455276a4e847eb0cb1e547bf585ba356295ac2ac0fd2f854ef624592b0a3834704be152958b3e3dc27edc36b1fb5461e8c38eeca38361949de985b252a3ddc1b591c10ff646ac94a8f7706d661547c581d3292e3f6c07d8f7504ea3deac2ad2951eee078c0f081e51ee23dcc7bf836b30b647048d39135000e1f2cc2a5867a81a0ad2c32c1e51efd615e9ec8eeca52b615cc2d9294b0c703ecbe1c2491dd94a5694a93bd83c63dc294ac1e71f124a543f981e1277a0fcc7c152958f8a4a54c2b576185da5f0a94ad2951f1609a41318f7b2ec23dd294ad85301f64a52c2ad85500f947060f181e11ee247047b95827b04e3dfac30c7fd10ea1212c2fd0131f0161764518870b0b7078c9ec58598b4a1212c2bc5b31dd9615624e8f82b0a75ffc7bd5837a0523e2abffc2651ef95f0e389831aaedf19ec24e97c309095b2636c976ea8a707bc0bc51d18a3610f4266513d84ce09bc7bd86fd1f15092612485b384d63df2124c2491eee461c7c58a7f021201b4a298f81094a16cc7c385331f0610ec89e8f791fe20c1c7bf924724963e247b8852906d6474289ecf77230e3e2c7c1867f049216cc7c394531f02129453f810900da44f4075830d1efe5b248718f71104621d480985990b3605dcb138f8906d23dcc971841507dd5b261b59239104621d42cf9012a27b3ddc299913d2ca916ce8c385b31f1544f692581e503c23dc47bf8f7306d644f2124c24928a7461c7c587e31f0e16ce2d98f828493461c7c58f771f1a3e04a2984a52d920922a29d1871f161c4cc1b42499eea5ffcb7b401384fe3df2007c1db00ce0dac00791e123ea))))) (q (q (q (ReplayFast.packedGroup 6 0xc414e86831f1a189c046808f1ef23e1418386898a6e1b4c15a819f09cd189e0348f71019207747c185a507a304549ec87e0853b4d04b798486832306443448f8d004a00ac8e083010f6a61d43448f8d00d23dc40ea808b1f06019c06485190a6e14e429987e71f0a3e247c38875053906463448f8d00d23dc40ea808b1f06019c0648f7b30c620143f38875032214dc29c85331f0a3e247c3829d887e1694249847e83233decc3180691ee20754064808b00ce20143f388a7242247944138f7707a23df41b58f7f06d206443448f8d0f2a3e2446e8f79104e3ddc10a8f8300d23dc42d281d5019200cc8e086270bca179c7c284e70d860a741d78425082523767c180691ee21a247c68f7b07a2209c7bb836b1efe1e547c485a530c60754064808b00ce20143f388a70066189c2f285e71f0a229636984e6900b01a47b888271eee0f441b58f7f0d123e347c1852924cd0f467bd819130c623747c18025005647044524191b0c61a247c688271eee01a47b881d51f06032408a803301de0c341838f7f1ef20dac1d983d111ba064429185e51f0a1c242734689904e3ddc0348f7103aa3e0c06486830a561a2452b8f7b30c634bc1b588051efd295e3448f83104e3ddc34180691ee20bec7bc859f20e51a267c188271eee1a0c0348f71022a009401591c114ae1a24079985530c621f40788f871ef60dac298852f1efe3df47c48f8508464a1c79446899f0614ac4138f770d0601a47b881d50116019c06487e50fce46ac43a8d2f1eaa3dec344813d1dda005c003848702c646827aac0691ee2209c7bb8f7d1f0614ac0ea80c90116019c3f291ab0d0609c4a168f749a5f3e0c29580691ee20754064808b104e3ddc341856a94af3e0c29588271eee1a0c0348f7103aa022c06483690ad621f67c180691ee20454012802b238203ccc2a80f11f0e14c42978f8925d63e12413cf8300d23dc408a8025005600c48e0882710fa03ccc2a98631f0e3dec17e923723fe492412d852f1f1a3e241b482691f0a3e2c33d92ea90fb295c0348f7103aa022c7c180c910fa3e347be826d04d63e2c776867b243521f604580691ee20754064882714ae3e0c08a80310616096c1b4887c94af3e0c012802b238214ac28e8f8d1f0e0c2cb2a493bb0b2499a413c827306d23767c180691ee2022c0ea8115019221f62cf91f4904f060c7c18069004a00ac8e0869f104e0c2c43e88a58a321474a8d487d80d2060c34f882706161ed433c80691ee207540458f8301923df4135921b1dd9209eb1d96d70d261ce4097480585fe0c147bd8f7930c63d523fcc0691ee2009401591c12576044c7bf923706d63dda37fc71530391b9e06490eb1ef2023491046c78d8e01ea368d68d0d8f001c12046918492615a347c7f914ad181ebff8f76899f4f6403f43d1900647e410a80cb86d60902034cf8301960f447c6830b1eee01a41838f79042a032406d83011ef6090c33f8f8b061a3dfc91c8f7d06d204947b983b330c647040bb82791eea209c20a92e1041501a606583d11f1a0c2c7bb8069024a3dcc1868f7f060e3de41d9821506023decc3184cf01de022c06481150066206c8fc91e51002478414e81910a461b0c30343d18d1e206c06583d11ef60bf47bb82fb1ef20854ab3468f824a3dcc06583d11ef60bfc7bf82fb1ef20ecc17e8f77042a133c07780c9022a00cc8f28801053a064436186c90c0f17942738f8487a3181c7bb82491dda01940928f7301960c247bf83031ef20eccc3184cf01b6022c064811523821a443f291bb106606a449d9863104e5d841e84689b0c61a0ca4098488c0f1a44c3197c3099e01a40928f73011603248f08f8309366092267c0cb01b604947b980c9004a00ac06081d903ae3e247bf92b904920c247c68eed1eee3e0c0c7c49b2189032e2678f8d005600948e0818f01e2032c7bb80c91f0603cc12493d70a7b124c8628eec899f00ac01291c1031e03c407986891efe032c7bb8069024a3dcc0458129024e032408a8033006238ac3c887950e7e3e240ec84cf1f0a14942f380d30fce201443e90a5075e609c15a8f791eaa19e438744cf8d9e5bc20c7cf830c0e3e1c0658f770a7a063c7bc851900d204947b9808b01921a3c7c685390a6e3e247c281d90bce10fc3f3887d0d8e133a347c2150a3204947b980c9027a1a0c4118f5510ea07643688f89087e14d47c246078a7a063c7bc851901ba1a247bf80cb1eee04947b980c900563c2c2988f831f1a3e2434181d91ea914f63448f7f01963ddc0928f73025261543da8f871f1a14c42978f831f12181c7c286830bce092477680fb1ef6126cc368d2f0a9a4b7a0c7c5190d123dfc064853d1efa0de40c7453d8a32032c7bb8069024a3dcc04580c901a61f948f087e7100a46ac8ef887d0d1e3e3429e852f1f063e1c34198230da3146424984808a7b04947b9808b019214640658f7700d2034c40287e710fa1a3c7c691e123be037408a801f00623e1429e82b5075e42947c485311f063e1c341843f244a12047768489010914f67c28f8d0a32022c06480690fce21f48f091df0fca229436186d10bce3e242988f831f0e1a0c21f86f9090214f426646d18a325c72347c519022a00c429c85371f063e247c285e7214a10fc347468981963ddc03481251ee6022c09380c9022a00c41f481d70dfe) (q (ReplayFast.packedGroup 6 0x14f6174806b30aa146400791c12dde3e3429b85391f0a3e24047843f092614f4b7a87e51152478433f91ab0f8a477c7c5847f20d60da4363868e8a7b003c8e081dd1ee209242cd8eed2d3a21cc43a91ab0f9e14f436345a1861e3d34c1c43b19f1a14dc7c285391f12124c21f808f041e01acc2a8519001e470411f8217043e3dd47bc82e705721b9cc3487e523c224d438e882b23be4eb423f84810d9641ac2d185a10b4a1ca47b883b12c2d1b9ec1d868983ba077cc284627807e03cc03d45b3801e47042cc859f1ee20e1c0bc413da37e21ac09e8017275514f61b481708a4f3dc40ed9230884700fc1769863218a01ec7bb87c500e220948e082ed275a43147bc969f1eed0f466fc808f1f090dfe7c580131ef63df408898630a66108c1bf8f790f8a20942938f7706160f421bfc2491dda0444299800f238238ac29e807f00f64f6401c804124ba05cc7c0837f06ea12cc50792ae8a7b126c7c14527801e47048df90e3247219e41b4925d1ee20dac7bf830d084a1c3c36192888847092477681110a66470404a83072e82492c0318f711f064f642cf807f247a5a747c28df90da619e4b88985e87a34704038868d2d3e098c3878f791eea1b0c9d6401380263e2a1dec55b0c26157a061cf831ee2167c9ec8f7114fe618c7bd98551f0e470403981911f06127406280c101860ef47c4924900e23ddc33f9847308a12021ded3d91ee201cc0c88f83093a03141de816b30b201c433f8f76877b12744388875226a1f3c1f9800500f9064677698631ef6031400791c106020bf417d8f8d1eee3de433e90e3104621d47c1849d253e61ac2cc817327b105ae8e080f330aa3e1c53f98631ef647fc7c680f11f0614bc064843f1f0905869fb93a3077a0b8a064c49d275501a608991fe801f38ac0198f8303223dcc095812d001e146429585290a463e347c48f850bfa4034273400f804a00ac8e084231f12003c0b58f8d0a7203c49eb800f02d63e3434484231f1216cc37383d11eee3e0c0348f7100ce0324012802b049259242498eed1ef61f74293887310ea46ac3e786d102c201fa293cf83092605ac7c684231f12092477680691ee2032403386e7001e16cc34487dd0a7206447b980332d3a3e142fe88bd09bd05ae00784231f1200940c88f7302d63dec9288f871f060f447bb85b30192092429e416b9f060f447bb84231f12003c012802b0492491c77698211f0d003e37383d11eee3e0c0348f710192189c0b587e71f1a1a0c0078f7f05fe0c147bd8f792292438c7c3882310ea149c8a38f85220e3e020b5c0ef0dce0f447bb84231f123e0c0348f71022a0304c2a98631f0e3dec3fc830105f605ac7c68f790ff61a0cc2d47e78dce0f447bb80691ee2032408a830d060e3dfc7bc81db06d648fa313c6e707a23ddc2118f8903223dcc0348f71019204542fe8f85011e189c3f38f8d061a3dfc0ed922e8fcf189c0c88f7308463e242fe8f850bca1b9c1e88f771f0601a47b880c90d06003ca048f7f0d920c147bc462781de1b9c2118f8900d23dc408a80c130aa618c7c38f7b0ff20c0417d816b1f1a3de43fa88790c4d1ed68c38f8a8d1f09ec776462783223dcc7c185e50bfa237c7c243d180d23dc47c1859f04923bb431382fd1ef6618c0348f7106123dfc0ed83031ef2023406483d08c4f108c7c481911ee604b409580691ee2032408a80311c5616cc37386271f1a0b1c344825b06d247d40ed98648c4f189c3478eed1f065ffc8a546e79f0601a494a468fa27a3e0a313c4231f12009401592471f0d16ce012802b238203ccc2a80f10a623e1a211c4231eee16ccc3198528b6706447b9861d0c4e1a3c1b4803108463ddc184825b1c5604b409582c70dce3de40468f8d0cf201a47b881dd1f06019c06480250fce16cc43a8f8711b647347c246e7a74a1e94826468f88463ddc313830900d23dc40ee8f830b4a06447b9812d0256032408a80311c564a3c3fe88750d1e47d4046808f00223de47c28487078a19e49e3825b0daa0e2439f468f9f06618c3da887d1ef61b9c7c6462788463ddc7c1802500564704347862701e66154c318f871ef647fc17e8f8d10fa1b9e33d82691f15189e7bf86271f0604540348f710d1e4a3c3fe88750fee108c7bb81dd0b4a06447b9812b00ce032401891f5308200447bc8487060619e412d87610725189e3478f83022a01a47b8928f0ffa21d42118f7703ba169406482650c4e3dec23f9863002247d2347c4231eee01a47b881dd1f06169406483692ffe3dec7be986304d6097c3138eed1eea00fc03d87cf0dce488443a86792911189e136826b1f16127477644238c4e3dec7c188a71f1a1a0c34780691ee2470421188dd10fa0da41b592d11efd1a3e7c180691ee2045417d82ff1ef23dfc1b5868f251d108e4538f8d0c4e3dec0c88f731f0601a47b88115075e065c21182ff1efe0dac8508851251d108e3138f7b021e3e0c4538f8d0d0601a47b891c111ba21f41b58f7f1efa108c10148dd9f06229c7c6868300d23dc40ee85a501920a72453c6271ef601a47b881dd1f0616940c88f73019204548e083010f6a1a248fa836906d63dfc214810f0826065c101468983223dcc0198031011a023c7bc86891f09189e31397c2904f1b4cb9c48058d060a72313d86300d23dc40ee8f830b4a06447b980c90066) (ReplayFast.packedGroup 6 0x9048f091f911521f141778f7706d6525c36880cd00ea030c7c14303842e004c06d80d704923bb4007825b0cf2215c7c282631f0645147c542ef802e3dc47bf81db04923bb4032801301e6090445487c51efa097c1778f748483005c7bf801301e6092477682410a4e3dda120c01304824f5c1248eed011a3de4008800301e643ac7be826d1f1612bc03d87c510d661c2120cf7f04823ddc18183731f02003c0468f79043e023c7c2801301ae5adc7ba800d06d2005c7b881db01e6092477693d906fd0bbe177801286ff05948d991b486e7004c10a8303011e3e140468f7900264f5c00980f301ba09247768e2b09463df41b9837d06fe1f343e78833110e09b47c5871d30660c6c2a183190c92105427482b7040e42c486d959b0daa588439f437f849205ac7764303802e3dc40ed801301e60924776806511521f14066830302d63e02181c0171ee2076c1248eed00ca004c07988a90f8a035c06a800f1c563df41b9837d048a3dd4177d8351f05091610b93b68483005c7b88f7f03b6004c07982491dda525c0c7c691002f004c0878016819b03347c34017802e3e0a066c1110025005e7bd82ef1eee0ba40c78599019a1f1443591bf060609041228243002e120a120c18f0b3203343e2886b06063dec1778f7705d246fc0078f870a3a11fc00b824106d24972181c2490df5033600791c102e209247768f7b05de3ddc0c78599002603cc06b80d5001e38ac1b4876706063e242d3849b0c4e01ec7ba8041019a08749db8f8086070ba41248eed002614a49eb849301861b4400492f710450bbe007924d1ef90a760878012842b043c7bd401380263e0a0c7c00f30f105ae02084a32881033600791c102e20dd47be4013801e470400980cf031e08542cc8172802703347bb816b1f0e091400982e904923bb4c31849b0f5d04f6297813c848b1a0c1224215831e01bc14e8523042a3e1214ec16b1f0e004c0668f7705d2618c14e8805048b19fc1bf8f8c842b05ac7c382491dda47048e7849b02d63e1c00980cd1eee0ba41248eed30c643147c6837f060e19fc7bc90e3104646fc43a87c509060024b46418f82d63e1c00980cd1eee0ba41248eed30c63dc410a8679031e3e341bf849d0b4614a47c4859f30ca0dacb9f881f237e44d43e289cb000a5a320c7c2491dda004c0668f7705d2618c0c742159ee2004c0668f7705d20924776986300ca08547c686830a56201453e91570ad622a4003816328c908560b58f87002603347bb82e904923bb4c31837f0cfe12748a28f851bf23de487191bf0f8a133a0b5c013019a3ddc17482491dda618c8e098210a7a125c28e8f8d0f5e19e40b58f79012a0c1c078806f1ee208541e880651152478491087dd0f8a47e4003807f02c6090210ac1db048a3dfa0b5c0cd1eee0924776801330423e3429e816b1efe0c3410a82451ee24b940498f7303b2499a122c1dd24cd08560668f77042a023428e82491dda125c00982e930c6019400791c1115247843ee87c523f2166403f824102c661da0b5c0cd1eee0854046851d04923bb424b801305d2618c032800f238205ac8f087dd23f21664120836b30ed05ae28e82491dda125c00980cd1eee0ba400791c103b63dc40b58241104646fc3e2968d001205cc2cc92f682d7076c7b88013019a3ddc174836911650336009830f04923bb4066830b1f1a05ac7c3914b1f0505ae06683031ef20c2c7c6801330c6092477690291f161c4c9748f7523d6064436186c910623e148fb971126523e02066c071238209147c391cf1f0a3e0c1228f8700e247040b58f890a625a7c0788f7914fe0dfc7c686c914fe0dfc7c68f8b0a62004c1248eed0936108c066416b84923bb424d8523011e09147c380710026618c1248eed02d63e2c1bf8f8d05da1b9c910803f019905ae291801304923bb48e08a7f01e214cc7c6867b05da45140b58f7c848b01c400982491dda47048148f8b14fe12bc07882451f061bf47c683b10a7214dc12d8f891f0a0da4344983f0b4a0bbcb4e800510ea1f3c06142459f163e0c33c851904923bb425780130e3a618c8e086fd1f1a14dc3818f85244a21cc8ef8833110660cc324820b082a5d3c18e8f79056e15b20c8c2e7305d05aec3d81dd1ee1004e0098f7a827b12ccb8240c3892e5102009c0130c0e030c33f8f8281870924776816b00de01c47b880c31eee3e0c24e8191048a27141b58f7f1efa09c47ba8211007e01ec3e2886b237e04f41218f8d01a224ea122c16b04923bb47c1849d00e23ddc03780c306d209147ba82711ef906461248eed02d63e0c24e80711eee01bc061869f206e06441b48765072a09c47ba8245848a0f0601f91b0832305ac0c880710d3e1a5c1248eed1f0612740378f71001e47043ca8f890a52616483581dd0f2221c434c88a31e0e189432494588323092477680711eee01bc0618f7f05ea149a0b5c60707823e3453f82491dda470417b816b01e206447c1852b0b4505ae17b82491dda03bc28c816b1f06168e24e87ae82d70924776800f2382030c0b5887323564ab40b843c194fe092477691c100d20c047c380f130aa146429b85391f063e147c49225011e21cc8ef91ab266600fc7ba825d1eee4bec8718f7f1ef21c1c9f689f3078a0f047f545a18a6e0c04c21453d9f063ddc29e8f750b423e34c1086fd0f69))) (q (ReplayFast.packedGroup 6 0x11ca852c52f2e0941de2fe912ca0e70c1c369934c9f93077c7e44f59a0e6126c249848d1eb141ce83984a7093e3d82839d0d9095a3d5a838d475218541ae30887a70cb141660a681471ec53c663d48f18a053185c9b250239e0e465a80cc39f192f1e9464b500d84325ce27f5d0e70b61096612c82249f9b0cdc5364faf82e60474094900e9f23184c9314f8d8ec254dc1a0840929293e2e12a94c29f13184c9b24f878c2219627c2c533018d3e0e97080c723b9284639e8341068606845084f81827606b27bfc5330abd3df61a0812b2d61206e40d91f90fa620c496386eb23893dee8ec81709717135c7bd4b8997121ba45c54f7b8ef61b7436d87390f1217fa7bcc63f0e0e52b27bbc63909b603c431ec63d032934663b0961e9883197c33182b496172c2c2e295f696172c2c2e485d51a312c2e58485bb16152dae6208b6b1f213dd61ce81569ee7043c1054f718b620474af64f55855608927a6c2851e730c2412d4f1987b60e9c78c4f2983120fac8c99355076d3c661af87370ee51f261ff87c8992f325c3cd4f078ade4de42c7805f08e600cc22385ab0b6207c40b88f1920950db68be836c9ddb0fec64b953a9bc71e941e9933a9baf375c2e68de31dda1ba46094eed8d7e2f82715c63b0aee4dba6f1c5cb1baf1ba45f94dd58cda23226d9c04708b25c0c04f4db184861ce4b754d97a0c641e41b5901c9b0756b468f84531aa13586365866922ce00840a9415d8ae2135c0ae85949abf135c0ae4d45821e5aca69dc75d0c6a34be385879699331a8c3a491ee992f1e9421b96490f31310604c8b6b20320afc8114b9d804200c40aa4b7581b65422595c03508e92c5e0a581451ec529a61ae93cc94cf040c05d4a658f564182531c1091fe1295e3ae879a941f49cc3cd49f390da1f1c23f80c500f1272e0f78309082524ee29784de8fd704643f5493589222372484c525279d030e061851d28cd237e02e805903a12376997969c91b7048ca5748bd823e068a459c11f03c2068a453c1030d53015c05b46a58dba0b8429b929a801f003c35486a50d621aac6fd46a58d52380c35486a4856700d415682b3060e3c7a445c3c50bf521f615383d705c121ceba692628477052c11d485182960032410c3e12aca0d9240fc46d1df9201609982c48dfb1ba46e946fb8dfa1bec6e946fd8e961bf48ee8daf0df71ba437d47f984aa4f523f3c6610d251f9685c90a907664162394c3e1046a4b9a37fc2dd05c61e0c1eb94a30a251bf637f86fb0dfa1ca46eb47c987b60ce4b5c839b240610da3dac5170a26110c273423b847600323d7c3ff25c11ca639486130dc21bac6b047298f461c2c386874b0e9a1b845348a671b66326431992e108225ccc07846ff8dfa1d246f186e10df51bf63a587490e9a1c04384870714ca379464b8dd514c636c431987a325c2104407886fd0dd6357c30986588dfb1d242a986eb1abd1bee1da8dd88dcf1914b0446cb8066008c0a946c98d9204d409b8b788d932e940998c468d8f1b1c5ce813318811b1e09a813716e9168e78185a30baa176c6c14691812e01c418594fa8d1f14bc27f84e28d135e846cb4627812e14d49f74017802e3f347d782b91f89181e5e1813318d1168e78185a31b7d16ce2a791148b473c0c2e78d8c8ad7358c3778dde8a7b1bac3748d5c8a4f2d143748b468a331bac8a744a389462d4c59a85b7168513760f6919a899f133c7f481811e2d133e0bf817d1e09128e251888b1655128e2e6938688fb2c5c58d85cd1649108e39a873d07250f4617691a88763197c360438181120b9c15d91a2848b01c4122437f8e8a596a1b9c4672e690c0e1f1935e85df137436b429d854e1b72124c0370cce0aac121c4d70db9090611d815106c908563bd850f0a2a063e08380b482cb0784a5c8dcf023e54ca0b0c3d92d1d033628f81df1151031e18693f280ff01b4b084075823e5aaa00bc017214e0af483b4017857e0aec838401387b65aea007cd3b253a35146a54005800a004c0878f7b05d63dfc1738f7905da3e341748f7701a209247768f83001e1f142d9984e801f004c0878f7b1f0600141748f77306a6132002c0051f06004c28e93d6801b0cecb694005831e001410a87cd10661f1443580171ee207747c481d51ee601d403f8f77053a3dec009800f27ae00341c083891f06031c7ba80cd1ef2087c0b040cd802603cc37f8190818f004c9eb80171ee2035c06a800f1c560914b508f80801b004c00282150f8a209400b8f7103aa3dcc03a807f1eee0a747bd80f301b60924776800f2382031c7bc800d3099031e9fb81fb2749003610991d6800b01d403f8f77001a0a747bd80171ee2004c07982491dda01948d08039000a010401f91c71f023dd41b48302801b005c7b8801301e6036c1248eed001e4704715808d011e022c0638003001a3de47c28f7300ee0f143e2919b0fe617dc0b29699254501fe00b82491dda4f6400980f3053a3dec03f84150f92085203fc29d1ef601d400b8f710026092477680cd00fe07747c493d71f066084c0e421580264f5c0798249252e3bb203fc29d1ef6005c7b8801301e609247768065115247848d08f390f8a47e4003807f048611f47c140cd802e3dc400980f304923bb4046808b018e3de47b98909104101d60098215002603cc1248eed00ca005c7b88f7f03b6) (q (ReplayFast.packedGroup 6 0x1d344ff807100da520a4d5c06f00da133c09889ab14ea17244db49ab9356265e2e48996935701c40129721240e0d4c4d5832f1a315c86038806f231a216c2e48419136e0fa41c7571d919a29243a180e501ae01bc03684cf0416080c0e49715838e498ab86c159099d4f7607280d727b928ce2ea85c914655c16037806d099d5c0e0a783e32e861cf41b056c58ece516aa50c5c914154e264668a1d00c6039406b9389041628242e48991141528269c485d51411520e198883929061a7cb6248cd919a51a603194689e8352847a04a0587d22812457c65b115d2816038806f2ee127fe50286e913fd5bd631993e2ade701c490d8a80ade31cf42be96ef85560f3aabbc05f2aed5b6e1539371079a1cc439d87852daf1e2c9a943c78e7e0f1cb934eed87a60fecaa98eecab97572c54650e598221bcc6b950dfa2c21b627b6d4e9192d17ce2f98f6d21be4392b69cf6513513f7e13197d89ecb1b5c36e83072e4d17ce7ef85f31ec9210e4219664a5e74bcc7e5540181265002b5dc7790efe19627e3d6bb1fa603fc7e356bb81ee03e485656b3a95a104aa4ed813002252727d2c089011e3e92b55c5f90a6a5882b52d86102cd5a8e2958484ac2b43bc2ca557daafa5852251c5a309455a7e3708e00ac7758ec323567b8b0e012c22e565b8f465972b2bc73f0afb15fc2be8036aca332b468883eb19c14bee39c92faac771e8c3cc45458a421c542a25635821e10a41964f818c121e9c2bb87590c523e042d7562d83ce1962b0cc7a32cae291ab0bc29d0a6e4d4ab00c5dd0b8a2d02afdd0f11bee37442db8dacabef199c15286d8ab930f5c15382de92b30f844ac4d818b76360299ac5372cf54c3e91b9335261d428e04a90a2a453022c91455bb83d60f0cc0755b185d203ec00096dea8c303eca309328ab5b1d0c96055ab87f6566e1e983c8ab2701b4028976c99270e1c79c4c8198261ba460e4aef8d922aec09d8ade95cb32046498aef0b762b92649c5bd0baa324a640cae31902172464455798b3e423260bcc17183a1a84609556783de05c2aadc7992c921e6aaabd137221134e604682e723c1157e089855e962b1664aa48d390b862c52919d23924665a72788c73d0ae615d4adc83029a5755245a18d2b0bb236fa287c5131e22143aa99c0b329952d9e5b38d750de6304a5b3c6f116cd546e37886ef2db5542629b9252a9f70a943339634a9df0a94112548187ca5202a76c57502a5530e2ba92e8a9730a94a5bc667044937a66f486e51ac952bebac96528fc303dc3f054979bc21ba46f5436d86da10629afc3e526be0f741035495831221123dac7830f6952260f681a4a2f745e48bd83b6908b0fac42283b6a9032ef43748bc2a3a733943748ce6a38b4b1c8e991c499a3334c3748cd0a8ff4acc4d45475a7ae336262acc570dd23152a33c6e916f151963748c22a8bb346c01b8667209551363728c38a87b0074b98542d99de1ba467954158a6e137a9cfc3eb066e4e7aa04c75f0c661e6c9fec1e5141d4fce04882dca7df055c8d5815299bf337c3728cb8825f05b409753d999721bbc66c53d78dd21bac65a53d58c664d9a9e7c3e50f061e040848a4ea77b33a49c5c6eb1a154e1e37d88389f03078c9b34c6b831204ec7c04c1f831255e49034b7d983e2df409d8c6aa6db18cc93a4b298116179c29295aa95b308c411b80368d8f1b1c594813b15b146062b79392835b06b4406880922d245c48c04ae1831204cc5705367ae66080a9afc3e507ba1e0c3be86332e66080c9aac1e52ead4d06081820295c34db49034abd957a5e7c09a813318912af659a8abd02762b8297dc12f1ec5181e3038b64876f0fac1db52e38f061df431d8d710ebe1e6c97d92e2a2db603c8b681a0a6771ba461d4d4d8baa35321bac3750b614cbe1d19414a53b1ba4370929ca5f715dc3c1863b1ae24c749bf4f81aca23e0297bccc1170e04ec61352eba7fa203294bc5770c764a5c6b84b85997e28ec5c252d1a5a22d643718b60a5d302c40a952e383d6283a968c6e90dc22d5a95dc269278e0b72957cb1d0dd22c8a956d3b505b94a8e510945ca53f2adc2ff529d9bde38042e68da0a52f1d7c98e85aea52b1cdc398873d30cd4a3e39d87370e7a50349e397390d294a26a5b8de69f0b04447c240cb85ea032a2f9c4950be54a1e3a1980ca4e71af4a76526781ee5c82928c3d72e8d49260f392e2a4831824a77523f8a424902897c031225d452e075914a8317075c0c552398a4651fa8e8c4eb23a146b625791ac9eff044c7bf4a6380da298a91bc51d2779272e1c389ca8fcf1d8c3f3424187c209022d0c0970b4148c630b95baa45f0e7cbb4521b8cbe5d4a901d78b2f5147fe07a9714a3df037cbbb51eb80765cf28ebc52f2715471e0be96a4a383166cb514d3b8f4634ea8d9c60b26cd229e0e288a6916706d445951b181125c328d5c56f2e9546a60489780834f07a40d351a1820e5eca8c9c6110b2d35de3b38d769957102c655494b8e8a252a8c3c3d92c5918e62bb8638a2fb0d14b0c51578a4256c240bc749102d44be00f912ea2971004ac9514981f64cca585c7452b9116e658585b8a28f5134b12514587a6555a5f6cbed051944f60819338949b040c526485980ba2162896c15302ae017c9c6510983aa5cb286cc2bb2e5d42c61ec83e52c51429e02d84430a06) (ReplayFast.packedGroup 6 0x5bac0cf82488aff112439f45078c1623c422584498036497a218c01b0c5a247cb0c839a87df1c04b41439b8c5a4eca14bc01b2bb9067658a8d2a82b754ec39583d329ce067c0ce887281d31c0482640e78c1a135c9b7860321fe15fc0d040e58c7616ba06bc2a30c3602cc06b84450892145206bc01b07b2461c01b83c52c6501c6232966a80df229c0e2815324d6055a036c045057a084c04e87d9052d018e2d2930e8053006c0a59596804f04740b94025a41205ca00dc8cd00360eac90c801b804e233403180e5004a035c014801b08ee186c978402780c623340ff966928b1009646680e50862240c072806d004a03a401382750981009e466806307be0394192841501ce01c4037802706ce44cc83182ad20d210a40da90791b2e0fbc82040e9919a0094113806307be0d9c3a280e5086a4e72012c01b01ae00940ac80e5119a0c94037806d099e5a1206bc063119a07fc4d0406380c61bb43788a8680c7018c07288cd064a260c47485d528f62592031c0e5119a0c9403180d701d21bb42e4896a81d3018c06b85c914a9035e07288cd064a5a12031c01b004a018c0a980e5119a0c94037891d129229644d3813301ae03a41cf89cd28f26002074d7051239035e07288cd064a006c013823c80c70394466807100de0f6c1d2806300260d9c9ba8275206e035c48e8aa514b227345468163290610a4502903481af039446683a507b6018c1b3827500e24dd481b801301d210a485c8a052cfd018e1cd8025003605542c188cd074a035c0728325016a01bc036806302b624744c1894914b2273450e8163205a3c5c7ca803b23d6026c3e38a2f10ce119c81583f9887611620adc8cd01ca0c94b4285c9128d03a60748a872b1603a635186ad15250396072815b00da240c260891d01d25a0452440e98f7e0fe42e78a6e81cb056c48180e50f7e23dc06b94592cd201b42608071051203a42ae80270a0e238a47bc8f72dea286247bc06d098201c414480270e861844471ca3d2db1056e0ad87bf11c623dc46680e901ae009451094590aba57b43d290fe91ef07fc46648e3ad1623320add3dd0d3e0394466807100da056c11388f711c60a14504839f11f62674036822700e20a14466839f0ed623448c691792cfd23de07287bf004a006c47b415b81ca1efc012801b02b623de0a9947b28b2184447b84b30b2d056e072801b004a056c037806d11fe09e44718eff1fce05fca2548ff803600940ad806f00da133c47f89ab143103963df80e5119a0f6c3a2910a81cb243c46683a50f7e039406b8943289212ccb818204928723341d289972b96250c53747bf92a21efc46683db0e8a03a40728029074a265c0ff895f14660d846e7873d0e6e1cec98b96e9138a137cb6949c5919a25f630995de92bf23343d5861126ed25469ee8a6f0bb6512a4a1c5cd2cf1243e466807100da0e9414648fb8e9a1d2435e89c48f7f26743df88fb119a48bcb3f48fb919a23ec1cf895091f701c4036801b004e08f414247bfa7ba240c47d806d097a1d3450588d1231a0cc4487846712861efc23c49438662250ca8189650baa23a2487c74d141623448c695f90c3229144af897d121d29163a18a3da28623324afd5030dde257a4a1ca3d2b4a243a47dc74d141623448c6894313c628ec8bc813111fe0dcc47d4a0b80da1dac34f84c2920729145058903143a23de4e188f6920729145058611119a1eac012801b03fe5ca247bc8f70bba171448148f7a94223da505ca1d148a51ec53780630b82282a519c8cd004a006c5194a4594122872519c1ff02a9246648c83648607053c181873d2e85284e5098364945304cc41c4a278e8659324cbc8cd00e201b41928996873723341cd9446943328cc48185bb11fd285e19d95aa94271cf480749ff8c164e024f5cef102fe2daa3b7c76f0e6a403a4e4d1bf0f8a5a324dfc51d08fd0fe62a783f892a326fc378895092331cf42ca4915846a0c0a466c063119a245448c8a1300c6233448a89190d7a29ea48cca190d7a2a4a48ad6f3119a2a4c0318a1700da130c89389150a9e289a48aca99122a176c53748cd9232449c46693dc93434a8ca2c4919919a4f7435f9468919b233448788cd123225f6a3d85c914a124662ea8a3c919b2334031806d29ca234446c884710c21ba448c89a120b60e7450c89c9098209fc13c89ff0de22a044be8f1307c2105c4f549a18dde539446c886111a222248c6966d089e560c4d096711452119c5225671826e5382b36c063143223343b483ad00da12f4514854f2cd959be0a79558a0b71a8c32d94e511a222ac374844f0cee1bc411388d910c2234442388cd13fe0e744e48a8112fa0f8420b89eb054e416ab36c07100de2884a2c85b10e7a0e641f4841913fd29ee3748a7aab171a9c53d54838d5a1a8454c4a278dd6289a23cc3e508f14f8e35e84c0a7bb59c45524947acde29524a1c9470dd2250a9c4c0c100f126de3d1958a932f08d414248cda71201b44cb88cd136e12f42a788fa936f265c9c489b72cda23fa466c997136e23fca3d88cd132e247453785c1120529d61f492e0936f265c4db8a750b76240a53ac8cd132e24724dbc8cd132e24744d5d3e30b9a18cc537499780de01b4012801b27ba265c2c1970c932f4f74037806d004a006cb86971d27ba27fc037806d099e51ec09889ab132e)))) (q (q (ReplayFast.packedGroup 6 0x15d42b99631249d4b8e3cd95510f3135061ec834108125744ade95a8961f2f8c50c44719a8211c458752b9aa024a8e113926aa3131ba49515035a57240d43d0918904854b4eb848472a57340d43d08d3f04864bfc5f05241881e596a7e6c75520f24eea672ccb119ca31d46928b0f10bb0fac42e8fcca06b40d4aa592409a6f2c4c2ed8d36a49f55dc239524789ae4192920d0350486493c920876104864ae4ae3814d028e18643a1858f128e119442c8037140a503440b5241a06a491c12195c7028e490295cd03525473504a628d32a4d7546423c525f849e50fa40bc3e5102d493e2b7819ca48f1d7c0ce5241abda0672904c6c10516482414352178e1e1e7a904c10b0109473e99096fea39b18648e5c14f1e2216428c4d2ff140940d681a918907ca28128c4c7a32d1e090a8a2c0ed0e1d40d66a08b0f04862644238c5c91a490eae3d186190e864622121c24308e20fecbfc9145075640d2556ca45155946f65ce8364a28b45146ce518787f61e94a9d95910f3105961fd83a502ca378cc0a832b0409451612184712bb216e2882c20101e1285e0b2815b8c5a056a0b2c3fb203e285c19d83a51bc64e6419181649433185450c401b80365bc287fc01b2c29428e00d90a2a1eb006ca004f6d80363db2877c01b2cad42de00d92fa9ddb006c776507980365862834c01b2af9416e00d945c90b3006c42c4f1180363c4282cc01b2ab52b6600d8ad8a09b006c8a250358036567a7c1c01b1f0540b600d90589423006c5084f7780363dda7c2c01b1f09325e00d8c969043006c41046278036189a46dc01b11b53d8e00d8f62a057006cadf4b1780362c5a80cc01b239d3fc600d93b69fcf006cb5b4069803601a2063c01b018d3e0600d97ee9ecf006cad74f178036586a77fc01b2e6d365e00d96c29b07006cadb4d4780365d026a1c01b2ac50c8600d83209a7b006ca744d2b8036593a68fc01b2ca9347600d91cc9a37006cb5a4d1580365922689c01b2d7933d600d91868c73006c31c48578036215a673c01b19e90fde00d83f698f3006cb084c33803655925f1c01b298d2e2e00d9612962b006c68d4ad3803652c2552c01b2b712a6600d95469527006c7b34a8d8036493a543c01b1fe12a0600d91ca94f7006c9f84a6f80364f0252cc01b27bd295600d921694a3006c99f4a4980364d824d3c01b248d268600d92b881e3006c0784943803643d201bc01b006d23de00d90ee8b1310249704471af9211c44d386e9134211c623888f714361624309890f14a234a22c4c94311ee2e441218471149230c409d8d3f0f42360c5288d290c66538c7c08c791a6228ec2b3858894a316f45894a49962616f4ae98d28948b04ec09a8ad2921f006c3aa8633121d23de23886e90f421d0412188f717c24d943098d12928711c43d08741048645d44a3894292a31994ac249438e82090c3d0917512a111c62388c331286527c3748470946702c4170494391f6250c31991dd0ebe006c3098a330dd2286cb0c4a338036184c5194a3d88924d4a519ca152c3128861538b8a928f1bbc4a349439442250a517c6e30dd2351a510ca0b0dd216ec6a54a1d8c5a4dba50cc01b0f46578a505c6e91a5127361ea9262928735042dd8d248487090cbe44337826651ca121c33711f6183412189cd2982250c19b824311f6273430694c117c1273647d82430f421d0419b89cd1416286469b860d0f0a4b8c2db8d2894331ba44e68d3314160cdc47d860d04861e843a0878525c616dc6924a0b91f6090c3d087412206250c12187a10e8223ec8818be0939b23ec12183370c1a1d5421848ffa61a180a121c243186623fc4e683371a3e527c30685bb08621d7c69449838ec2260a504c7352481273647f88f71a2923fe37482439a82347447f833712a2090c69f49ab87d64d8a121c7a30c5a18343708be11a7a135c3df936f0c06090c39a91052e4a291a4a8c8f71a250c1615a9739060a1e62481c3a724310cdebe4833711f6254448189c49287273469f490392061e843a091031356250c6188c6b1721250e3a087a11356440c3748943185d26ae4d589c5938a281637489cd8de22f8a4e2cbe11a7d26ae3a083e11f22268437489a79a6e173c58949a19a66173c587499d8746486219bc3372f91265e3d289249307006c1ff9018928731ac5c7433788e230cc47d833708e21ba4a4f86130036286c2dd97d71a511f263b087c891ff17346994337866e5f2240bc0b305c10cde19b881711fe1b8c6a348ff866e1ba440bcd3f0dc234f219bc47111fe23ec23889430dd2339c19b869f20fe003a19bc6e91a961bc45f18567066e31e440b8d4320ca1c04bb984d305421ca46188333293e006c50d83b5107204ec9b08b90902f1ba43788be30ace205c618874507c23e44a4f48178666205a19bc3370e9a350c3b587012ee6234414893f492d7095490d44719a82175458743378e92196c19b847092cb46f416f495fad9a1b5a4a8c9431961252639a96212d564b4a4a3c6e91a29250e3748cb2923b0ea490c490fac324772481cd2d11ff1ba469848fb91ee34543748d1291ef1bac3778d3e91d30f5cb6d48e3854e54a414e48cd919a0f14b7548cd89ae1e5436d4873a6de42dc39c87d98c1a135c12197250c0515f600d857d2d8200da3dfc6090c5a1ce439985ff0d9e0e6a124c01b08e6) (q (ReplayFast.packedGroup 6 0x36f2a92c76909455466b038154a9ef1a243538d9a86ef0a3c1bb8288a02b18ec80a54e98af6526298fc63b263d536e47b858ea2c718543d59162a9b35e4c6d34d9baf2e366c2ed8b32a983048cb174df59bea17346d3442781b603bc2ae441f883e109aa58c1110ab952663b39642a8f7459cb0354738ec2104431b879aa86750ccbbf8d849b0f2fcc3798d4e965f51cc6c385c9165d51ce2ea85bb167915962b287baa8b34acca75544b8de6355aa24cb4b0b9a2cb298cc46318f14a766b0972aa4e715bc83a93788c7b15dc31e437986f20e528e6c8f70e7d463e39c85fea0571d0c2b8873e9e2f01442ca4d958e8623dc78b4d8b88d6131402885969a5317fc3bf873e99af57046ca45b5881e03c2203c05705c51016202840701e10e1639e83850b692b5e9af82e086f30ce41bc8173023a0d82546c7f91519216e0a894728ff35d242c8470d8e1a2b542e48c3e8e1b16ec2ea8ad68a330ccc113918e82271da428c885b0226003c35186ad0ed25e6c6d392b329b11b9e231803682271464358824310b61a7ca24873904aa40dc3fc927314fe5264a2c870d0dce40ac078808129b61304089947a90b71464356885b15771a8c6e485c916b9216e28c86ad10b652c442d82550eca530434f8abb29d20ce41ce8391072a07bc7d74abb90b609543b285190d5a52843a28339073a1ca41c8839503de009432f8c0e90b7146435694c110b6512c6de87430c221bc481f8bfe90b72aec1a681a904aa1d94a6085190d5a1ac4a258d2919f62d0409985d51b164a746da965319921bc45ff931907d2106442d86710d352aeea6085190d5a29fc55d8cd717592aee28c86ad239a172455d54e992d6316a8e6d1cd2981539e2b1900ea9b31bbc6bc54c7a02e14e483654c58a720c0407854c18a321ab468454b1989a1ca43788bfea94316ec6234dbd9b1617545a04d099a1236f42e48b509a13176c2e08b40900b1bc45b74519900a342428c89912907368c2ea8b58a48317446d145199a121da4a41800f0a321a9c9208b54a93f18cc83c54839a12201434f92e10c66526c2d683872ad951ee03082889a133424a3cd1d31b8951ce0a480369a131a9c68494699b8217245aa545d8c6e4412684c69f12d63424a25c69f12d6172496844318c1210c2a19c5c90b762cb298cc3410732589ca19529d8c121d0c9c79385225a047cb03865f0895493e2ea8da2a0f31e8c83c52418baa367a8e9c5c916b1473653f8cd79a7649045244805900a37c48e9945c946314e47b34805900a4fc2385c70d0e1603c2402c6a719ae28c44024d3f828e43fa684c6e11b8514669598518946329fc34f85cd0bb617045968b3b0c3228c4a244cd78bb62d52518d02d26f120164028a311be21a9c6f6820717730fd41cf94f694634fc440286a717724a743b4800f0d4e1bb437086eb181a28c48a783d7054e0dcc9c794d897731a7c370896b0bb62d5a402d1cd100a4c645dc4805900a335c6f886a71bd9335e3b48805001e473466b86e1146120168e688051be2335c2eb8d3e99af4f7c92789a8900b47344028729181d2016a2591cd19ae1b8438c8c5b25a22014684544b873e512aa2ec6e11bdd335e3708cd6a8b31c2c3fc544b8eca1a7c1ff97f6a2fb45f4b0f544984aa55b28e6c7690d3e47344b5800e9a6734cc3598df0a88f1bb45fd54018dda2fca9facdf10dda301a94ec5cd1b3d493e959924ea39b474c8e693f50ed21a7c4b5929d0a314fd68e993f18bb62d629efc5cd1b454e0690d9377a1b653c294ed2b3249e1a9c2e08dc0a49f17046e251d38d3e474a8e6d1cd0ed21a7c6d186a71b3e095490d929ca39b1a7c8e685cd23a737c4353896b1bd947363b4929d231317346f8502987ae598a80ec8db2a493c462bc902a9af7047c0aa4d5f91ee01c26a5c4d5042934de09897429a630cec1d293989a5b3cac7884ce5a64216b2659c611207d32c679591cc97c30c94b7694029723493c059901c971f0e944ac4a2f827620e2502c61306fd1c0e381870501e1225644a85ee92730d24af64243848624e450283dd145d285eb9d879882cb285c0b24243848634fa47dc75d1dd9090e49c82430e8623ec5f08b138c2e450a517c9390f4a090cad688fa9273090c49c8b1327022c4c12187a1145e24e2589cb131a6e4624589c24312721e8c9bb8a2fa05234fa49cc93923a5251e2b7902a927324e41218cb1171e32cc69f8b13172230c45708d310ae2182c9c28a2f1abe251a5c7cd4b24320e8c3748b8e996324746a54b8f927233946bd8cb1171e34b4a4a8c74a7bb23dc2c853b78c164a5a83cd0790f2d352e9db93dd1a6f34dc6a553dda3124ede1218991276e352c9e0cd290b922c4a9dbc24313221ba423853b38ae24e1498896e8a7031e849bbca05128e0f5cad650298e8623ec8148be0a6c300941c7533f863e0c9c0784f218f3a079479053178eba1c043cf50c183c605da031d0c71faa4344866903100c64302865c0dd01da080a85fc1930641409632180f0a03b18649c285910aea4c327cacf95203a0af481245118a66144285ec5e7246540d63d2842920b13f4e22486de9f9f3f4c81a84ef09d63f3a81ad0bd09ea3f427e9cfd3219613c485f4939a06a0f7c12186190e8624e2987c3ff300634f2697c75f0c8634ba986d63103a14bee1ef8982a49f18649c285910b2e) (ReplayFast.packedGroup 6 0x1dac46c886111a246343b492b90dca11f2a6bcd3307ca1d0c30c93db293f527ca60c6e315b9527e3a6876b11a246348bc813126f2513e3718da0a83734cc5a6941b0baa535c2ea874d0ed6236443088d1231a4ae4a7953158bb6175498a541b9a661864a1585dd2836090aa15c5db0e9a1dac468918d289e4de409891792855513e2ed85c929b92d36a6085d5280a176c2ee944f048657aca4f4b1f969a14fc58f565b8e6a291ab2bd1db10ae583a8d2c2eb2349595621d80c2ac9f459ca68547ba8f60552577caef0d922ccab24c6152461590e91880e326b54d0e3879342ac6b1cdcab150258c8a409263ac815045d2dce3718c74955b43ac1424a45948a2ab45b9563396ea29425e0c6e117810bf617e825aabbf1ba45d455c18dc22ccaa60c6e31609527e37095c0a8e7153c9c9877d267a60a47c3541babd626a261bcc4b1752278c59d4b6198961bbc61b4b2196421bac5b04ae98dc62ba2987c6e319454b761f08a269a3703bc68d4ce581ea33924a5c7411295492639e95de870b1cdc1c252318ebe527a897c3fb261d151607f8544a1b303d486c51218a6a5b227abc7371ead43162c594c091c70f5c47150238f4a1f2280fc2ff2c6940760889248a03700cc8974fa58f4651ca7c0c08b1f493dde2b992308fbb01ac3ee481b85d2206a352c6a50db1344ebfc8d129aef00cc6bb422d807608b26e5c759204528461a28a10870303dc1c04d438672406a698c52b2edd01fe02a807e9a5f02447c04d1b81c6346a655c0eb1955339602392dc99c70764b63494ba836252a23dc04508f532f62bb8f768187125c0614935808224d2595c02116551fae0c087ea82bb18340ae46d185d21b425c7c4af2f9d2cbe5978dca85ef0bdc8624affaaa6350a57ec3d7144d25a6698896895e72bcc2ea85d115f92bce57f85dd19c5246648c85bb0baa2bca48ccaf10b9232f2428c5dd0b8a2cfa205cc0f046a1d1448c8f3b067600344d4840b10a2205c58b80d70eba1cfa205cc0f07c208d45c790c3135258c448c800d06761ca43a28f912a4a56d4672840b0162017c17182e129961dec69795c51501102e19d8f3b0e8a055480e811f023a407c890840d0816190c52c563181564c6a672c60d0c7633946b855e38046497e058805f29953d8e9909120971f303c4d482351232003419d8f3b07c23f040a8925f1ec60894038885a92d30c945c783a502a225a292dc7630e761a7281bc2e305c20c7c15a4969846a496c9e38968923326a460789190d7a090c1f087451f225772519c73d06ae578a4b4d399046a0a149e5808512d2036c94a49199232303c394823507c226a451996312c6640dc3b183650d321ce47b84a33a84208d41f08745146558ce60789a912320f843a28769256f3e442514f578e7a3d5cb74528f80be11da549c2652fd128ce4ac9399251e28cc40b8023256d28ce1f08745251e28cc6194919981e26a4a10891912b24e640a8873d00e230ca48cd4210c2e0f8411a8fc12c621d74549891902a23d8c34c4a9387c23f043a2846508da30cc549858b104158c611a93c704ca496a8e6c75d2399586e3b196198ade57b2b0ac7692c2751243788abea39b3d8c8e64b0787c62c1ab08c3390eca0e7412a83950e8a05b49d88aa4abf308e402f8366abc748c4aef51cb9e56472aaefc33d10b6207c61955dd8bae1774baf55d3881a102c52c55c5881a58ac52b53fda7fa291aae1c3a507b61cf42ba8573052d56e6235846310b623dc80755478ec615bc7b8937ca58b0c941474915a086190c69e46e787f6285a112c24f04490c0e48a83031f820cf423586e69bdf18449624da1ab865712699cda11a6651fcadc8def2a8d56e634f8d332b723686aa386ad0dc236842ea8b56ab9708d460755c18dca33aaadfc1d12c0a43d29d0c2d5274156f61d28c46aa8f2b7c699869f2b72551aaddcd0b0d46343aadcc9a90a9e119c25d417582ea5b9c2ba900eaa8f2b7c699947f1a1136ae6e286a31b91319e3d295ad1351311e3ae8d3b2a8d2b7e96885d515bd2edeadc8c8695bf319c6d5445d988e175456f42a388ba1a9c5db42258546089292fd25f11ed56e62ea8aeca7c31d742184bbf9f964f8222ecbbf0d462eea00cc01910d21172adbc113194a1a8c65455af993e173464354d98d465362ad4cc8b0b922ba26f7c6ad0dc237bc2e08dc2a6b74b849ad91dcab4b368cacfc5bb1b89565e62b95918b9a311a9efd3df1be14ba6233861723320dcc9c785730aea4ba4a65525f8546497aac5c2e92dbd56162338516ab0719ccb7b557d88d601742cb41ef83de1e6a650c74d0e923282ab6d2012a0231b2972c75f01e24b94bc354ff8d462cea66bd4ff19ad32363a48c8ca8933c54a24556588d6118c61952c58ec615bc7b89378a4834b1411c8233248154c631e8577033254c2ab1c73d067e57b2962c3e325ea0d9c0a58c32a4830f8c0148c3306c146f60f981ef0b593f262968fc8a1870cf48de4c8d8e961d346464dbd8c121ccc6de4d338486490435886b31a6617144c88dc49eaf18b4add8a469a671ac42eb8d32928f1d0c4a349d5a7960a22250c9d5258a3d5c2508f609e933d247a5849d2185556e0ab8004aaa334ac97055479a56325a920c2430d621acc920425381b6094caf055298bba1744596529f823a60f26dec7390c5a4a7c1cd4d819b02))) (q (ReplayFast.packedGroup 6 0x28cc1b24687a54a3c045b945bf8cbe232c78880368283045c0a0962489b3197c94343a795822fdc2e98ad0871300cc23a43598e6e496c3ca8f8e858f5f8c5e04053858e1ea41d3877322363c6413a83db0e6e0d8402981c90e8a5a6421b42c780a6265c1ac82c700a50de68ce8c1a858f0b1c8e5846e86b3014cb3785b8858f186430d846e80a70e94029425391ee164a029c90307b6094c084805284a716fc48183db06b20de41c495f904a65fc4b5c89af22660a3c4f3833d1866090cb1483230656119426c88be84a70e24481823304a6279ca1e801312fa33ba129c35907b6240c1c482330d1a1a1c14695f906f216fc3a295c3166219948118a1504a630bc19d82c7264d30be9f586dc8d1b57e404b844316611a1e0b289030b7e0d641c483230656408c4f383db046657e459884650066090c9f68b3b09b35c4c63e444d917e090a1c4c3590b7e240c1ed83892d7226bc1b3828f0516279c39e833d04860544191832b1662096c34684d909aa156c250438986b216fc48183db0e8a08e41198687051a30bc50a8013067211340a480970892570c39f838924b2163a50ac5f317da1eac1fe444d889a024406a80e3198e156c2508a14889b004c0a483db2b862cc4224844c985f0d643438233047216fc1bc890307b6602c4f395c316621a3426c84d519623212346c65f08991a1e119823906b216fc48183db06561a1c04b8b3109b213542ad8c2e8d0f08cc11c85bf12060f6c81189e72b862cc4332844c86f308d496243598b7e240c1ed874518ee57e46b483b106b25fc4b5c89af2266279c39e8737067a2d3c42b86c12da60c94993868d05090d6648185bf18ee35a41d883db2bf21d1411a823306f2279c59895c308860d646e783610e6e3d921acc3db18ee57e448185bf1ad20de44f382331662110cae186c10e8a0d6434393269ad30f6c63b89030f521dcc39b83610b1a4e5a69ac4931e3531de4818c772d7226bc4f3873d04862d3c9c985571eb131de90c8903046a0de44f395c3169e4e4c2ab8c769887310c7994a1b9e7623b250aca150dd2286a693cb2104850de6360826306f125a67ac82428b7f25a4607419d8b7e06724b4c969120533e62ab88be99e32cec1214b3198662cc2677c58d08ca258c42d45bfaa9216fa663c6170a2932c62ab82010ab5323e0bf90208cfb323c33e867f2191323e846867b212d321625089c498fb156c299901901c63f4a63bcf591389310e8468497212130fe26c86d6986f0c1c1564c358db21b6c04b8448985f12841214bc1a2760d9a5dbd10b24692eae8318fb5057a420a5cfcb9f1e6e124c79a4b9f893612b484d4b9b8066008c0aa43fd81b603ac102437987b60ce43b2839107fa0ce43b283788be70a3479c8436894312842f94b939e9a10da5b9d2a529492d4ea488f4e80a7014c042815106cd2cee7a48b3a964341c4590948f1e9516fe5a985d90b7e2d0a5a9cb530b8e36fa5a7c61707b6570cb35859108ca05249248296969b495ca544b3f8422206cbe54b3b9e9e433424b90c68cc31cec33086631663216c1b04903920616e2590d0bb09163d1a506c35f06c2017488b416382c640cc8178715204d241635f877688631d8421848f9941a24142e288f8915b22b43b54b11ac5a4d02574cae919dd2bae2ee85c516752ba62dd8cf695b7363c91885bb1b5d2b562339472956b2eec0c48dde956311e440b82fb30cd29d61858798945f544c6414a298c12498a072c5770ebe03924e6c5d7048526561988a2e922f1b8c37095a491cf03f403c47518ad21d42428c3730b8a090a238cf570e7d05d6238817515d617242ee85d5191e31dc64292b318f905d6238817510a2239c59885cd169e245c91886131641239e428847102ea26445a785d716224acc590485188e205d459f95f110a217045888b4f1642133e3d1846728e656b20bac4711a6617542ed8175099e33c46cc8a7526c5133e0ba85db0bba11c44c88d35256635a20bac5db0baa17742e484710e9a34cc3b48cf91b76362469389ab0c2205d43a1876b198e23448c684cf1756278c4e68c5a899f32c41d68c5b22f204c40be9559099e12dc818447188e22ba423888e70dc22eda473c5dd08e2239c5b992b31781239e37195a888e3303c23892d08e1b2abc2dd8ab088e334cc47384710e1a4d8c1f486e325c250ca473c4710baa5012238c70d25ba11c2386d3150bb617742e4824328b25372238c70d1a66239c4ca847129821d343b588d1231a45e437188ee88e353043a68d330ed6234419888390262270c371918d0ed230dc2e286e508e24ba458e499591ce1da4386874d1a661dac468918d132a2ad4ae08a3b15b52656a4f861720cd239e386874d1a66175456a8b4d0ed623448c688e70c261b945c989e31869239e2e485d51452239c4ca923091cf17242ea8a290e9a0cc441c88e7246128a63a68c3f14522e6a5a6cad50bba1724386874d1a661dac468918d169a270c09886e322f230bc974944c969b1d343b588d1231a1b8c61b4ad58bb61754386874d1a662b545cf8a2918852b5669985db2856185ca754a29866228a2386c3e50e1a1d149ed870d19621b8ca24470d87ca34cc5a6941b29ae2b5430a95db29e648c438654f39a662d34a0d874d0ed623448c688d910c24ae4833c6e120cd2b56a798ad515b7173456d54f38e9a) (q (ReplayFast.packedGroup 6 0x341e3ae87010cbe4ddc34e42b382ca552c1594c8597e61bb46d14bd58dd22b9437885cd17e92aee55d86e90de22f5a5e7c3b7190a43b255dcbd50dda33620f7c63b0ebe4a5c072877b03de283a50ed5bb0d5a1a9c683435b86b61ea2492c6ad15751f662b7874506ae05240a8892486b71f640b2839d02ea0d6c50e8b6d9b421ba46844a1d8c2e1d14959856f292624343fc83570292249622494d086b71f643a289911f220d6c1b9836786ce090a3ecc39d02ca349c09ac97d0fb21ea43d18175124a1efc09a8af70baa32fa09acbdb135e493c376813516da2f3c7948c028fb31e8ca048d428f7f18b43df8a1d0fb2596a6a5d4331a871bc4afa4d278e8a0f5461b8f910f51348679d814b028a11243ae8701294e09b43494cf18cca1d7438094a704c61a4a00dd3490336006c39f436187aa3cec0a8836110b530de4d78c370bb62b9261bc5db27e92f7613c825f24352f6e5ed86ed186d2f6e5ee86e917b533be5ad8ca719b621746e34cb18cbe537a642c291030636c263bc56f00e2216ca49422398fa088c45ed52d18ee22f2640c449205531f61e78c07117931de07582af180d30fe374969e986f1bc46854c339bfa381a60ac6e90de21a8c60a4c0d981a1bb46fd41358dda2fcc2bc86ed026a2db2617c05f00ae16ca112c6630449306e0ba8a9a980f0f240f583ce97d33cec014865f17d12faea1986ad1b012f7e6c08bde97832f046094b6b96d605ec7784be9849e3d525f2c33b1e76197c11a8f1326a60a9c1938bc70e052f063768e02972708d436f4b5fa7ea2b9637886e918112b06b1682028af315e493648058dd220124c2c0350066111c2308985046a595c7bf84788567490433282b312d12ab6bbd8d2127c9286e6c386ef0de22f92229d7eb05b5114622984511b4927c67e58aac93cf35d43758e0292475e246d642fd851e0bf414548f5924623d24c2c6dd186e1b5a228c45108aa35d2229c45308aa354a14ac985052a27c24e2cb0115ca481448c49af8af249b456748cb8dd2366a3e4c6a116c91a263448b5e89b3232c37586e91ae90f6e8cc87a887974abc37586ef16b10e9637786e918fd0d9eb0086e915d5042e08582e286c311946a595ac858f4c8493783ca82cb1e943e484d903fe0594ae582c682cb1d141d283db13ce136410095bd02ca0b1c11c8a1b154a08cc4d78c3306c20d9c399823517821e944e286350e0e1e721b3cc971eda546420084030c6a2b048b342c7943605941d283db13ce136410095bd0f4a1d141b391530e6e1cec19e8f6d2b262e4c1929629058d286e1d283db13ce136410080350066008c4d7815512b20d8439b8be9181d136626c82351436303a5f4c6651eda2d3e3838c3e9437286c02995a1169e128a5e0c79121bd2d3e26c823507b61e94ad687a895971d7c38395b295831c1cb594a1b874a0f6c4f384d9046608e450a823506b30d6437686e915962fcc2e78c0686b3286c1ac857894372b3c5fa85cf181128563a28b312c6a2542506cd6b0b9a35424e2c2010f5610dc19181f901e126be02986112b72570c2c749018bb61734480497d9b361ba4a2443a18d7e0e824b4c4d50db9240e95987a8919735fc3778e0288af115c6d647a98f521bb437586e917d11ea687286ef0de22faa3abcdad16ca173c6fb46df99021bb4318c6f11c0513661d283db06ce26bc39b96b913ce18c402980830f4a3db426c913e8d0f380c3718e088c63014c1d289af2d720cf41ed83670c620a3c14286bd21d62b0412d82db02960c2c19f8c35181d18c61d289af0e6e5ae419183db13ce44cc19e8325055a0cac7b682c7858e303a2bcc6ed0de22d621acc6ed0de237c42e78da2858f1cec39b8707295a14d436f4053874a014c1ed82c680a7408c4f3863106b20e940299241273200cc2bc87372bd918c61ed83a50c620d840298687048622fc88889028d0f0d641ed83a50c620d840a581451436014c34381c9272d1a1e3a286c11e224902318c33f0e6e1cf4af6805289b31d149ce435989b2014c3b383a506b218c41ed945b29d2350a318c3db00a65ae43b383390e8a05b4506856f230208747f8897d2879136626c823506b20e9402983db03f2232c31883610e7a1cdc2d8463186b218c450d84d900ba0f6c1d287ab03f2232c02990f70466236c4ef86c10be518c63188053074a0d641ed83610e6e1cf41ed81f9119616c2318ca1b0c61198634382428c630c8c1ac820100a649840fc80f10c6216b226cc3a507b60d9c4d787370e7a3dc40294359874a014ca09902306b23672226c6c119e10d661ac83a513ce2d3a1acc3a500a60f6c1ac96b906721d9c22687a9232e0e845068756889b0d641d2844d0d820d643948557117e2712226c3db2d720ce402982552c22542c50684d908162a421acc3a506b2504c02943598aae0d64191866112d209d42264969874a1b044b449978d8211324b4c9af05160cf412d46618cc2155c1d2846f1a4d19861ed89e700a60e9433092870ec6558a1acc3591b391f9e237896886b30e9402983db142a0d9c119899707b60d9c11c89e706c230cc19f873706b2098c3f38c970f2a559c7c7435987b60d8439b8c97067e559c1ac4ac187fa096a50aca150e6e0524b0c8052942b05240a889e7074a014c1ed835f128e08cc4cbc6c11429240e93085ac91974984b2c81708d1b) (ReplayFast.packedGroup 6 0x2c46bd419d8e8a1f0412083d51f220cec960819d06ae08541538a2118f90d5e79d800d1eee3bf42ba8aa4842b1d141ea92c1067605441b082150556135c63e424190b61f0412083e302ca1d7c1ab88f90e5208d4b18942108f2208418f9025041603b438791bd0f3d23e609a950706af1f0412083e3026a1d147c883570dbd216e42d824107c61f043a292b686af05941f1954b046a58c4059847906ae205a42dc1350f820904795814f1a5a207c1f18f7717262e2a120c241177e2c1c0b2872910b513ce309895524610676233819c86cb27145ad42418f821d1461b875f048238ac30684f30aee35c431d916d03d603ac9a1424182ca1d145df83e10f823e441ce813504821d5c37488f8848330dc0b28bbf07c21f04a108235073a04d4519824106ca04c461f8660986f05941ce885b826a1a3634686e910b52efe09a86de973b03540424b3199a634148238c9e960f4e6439496349527371c6d285b71be5115e22b8d7e94eb14dc3cb47d98e72199423985948f831f6490c87c0917b4bf486e48218f462082111c2232a9a2e7445e4a158af6593a509cbf71aa6026c5d349f184b63ce453a49d5977a34346538de11e52336a47cc8f91a1927166d285cf1be5261631b841292bf46dc909811d25b203ac076921686bf4b641af490da53248b433442b1a1f20ac43cc48f99bc22ef466d9495194d236e2098a1690bb07943cd485b99de3432410d35b25c218cc07692748fb30ea43e0c13509b11a366708b651a2232b442e8dd08cc32f0c6708d11195a3ca46f544d58db21b6c33284de86bf47f43cd4303ae1e1e6a0aac1a503d607b43cd4135826a0594394817502aa41fc09a81650e5205d40aa865f0e020c0c13494a6860704d411a81650e5205d40aa86bd04860f84181870120ca197c3ae82e32e36429c34e826f16410c0e09a81650e5205d40aa8245a0fe197c3ae870104da1a720aac13506060f8411a815506be1d143948f91048a58d4a924245860604d41f0823502aa0d7c19e8959284209121abc31f054a0d5c0a580291e3e13544c295e886af186cadf41558e8a04d40b2872902ea0f841818f91046a50840aa824112f90cfe01b88db023a16ba120c7d90d1905563a2813507c20c0c7c881550ed2128c09a81650e5205d41f08303284208d47e08a3306ca0904224833f04ca53bc122433f826a0c0c0b2872902ea5084519824107c208d417197e9054a43ac19f89d482ab1d1409a81650e5205d41f083031f2208d4b1894210ed21b0413f847905c65fa405882a505420cfca92875f06ae055446d811d08c340942d7435787c20d94410873b09aa1184ac0433f8c2e119ca6d4303867e04d439483e1046a0c0cb1a835e867f04d43a283e1067e4f6c3b4823506062c1c251433f82ca04d4394823502ea5084181833f063e0c9c1ab866112fa04d41f0823506be0cf44ac81650e5205d4a108151142919861f0835f0e7a19821abcb6d0e8a04d40b2872907c2593411a830312b20cfc19386a905c20a4418791330ed2271219fc303026a1ca41f0823505c627c4bf4430382ca04d43948175046a0cfc181833b001a4dc40de887c86070cfc09a81650e5205d4a1082350e8a0c0c3e08357029605144a88449005253441528a93287d1f0618181350e520f8411a963506c90c0e09a874507c20cfc9ed87690606128a3b6c64103290d6e38386d6860704d41f09421046a0c0c0a78b90867f04d40b2872902ea08d419f835b08175fb402b887c86b70d6c4be813502ca1ca40ba87a308164774970870926aa104a205c26106b70cfc09a81650e5205d4a1083e10e8a1f64b268b6c867f0d6c09a823507c20d9419f840b12fa4b8431991fd2d95102e3b4835b081519863d192e115964b92205cbdf0dd250ca1adc13506b608d41f083650e7a164a1edcdf10dde35aa1adc135046a1da41f083652842559412186c106b609f45098cf886b704d439483e1046a0b8c5df97e886b348b43b642ef8f1e257a122c1511abe216a11cc4c10cc1063e61a809508920bbc01b413586b604d419c82451a0e091411c818f04660d6463b87a886b326441ac418f848a04d411c876913220d6c1ac818f0f510d66481890c8473303c0b2813506b60914b688359046608e45b983390e8a30dc47b8033029216443c18b3086b304d41ad824506721d141b18151029230dc04a809711f21b7439c83da848b04d4122876504aa102c32f87010d390ace3b0840f04a20e42122cc0f026a044c19c835b0e8a0acc79d83d5226609146e74261a8661ba46c042458ec21024a9b9099023e091413042b3826a0ce41ad87450f82352c4a882b302ca0d645b9c0d501be080a1acc135046608e43b083390e8a41a4552873902da16bc31983588f8304d419c835b02ca0d8c97392f50efa1e0c3e083591f4a4f523e0c7610ed2128ca198b012bde36045978fa50e92009c1c983e90f810986130826316e613041214395872a3edc1424d078eca0954205865f2ed5063e1b1814902a24b9c3b096d106721d140c7885b049a34649599208831f11945d08cc7031e4cf2640c74b0e92370261bc76108921cfcbb5824d11ed24964788c8085671ea41f187451f220aca09acd2702ca05d461b8d07026a26443d4892515d6090c2338373238616ca492c9250de22f6c55d86e913562f4209ac1650269)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfac8a6414f8dde216c1f08175029e0e943a6876b11b2218437487a9141a090420c83eb1971053e1f0814f19d5216e4ca86ef10b61ab41f08175178e2e446a84bc78b762f146ac485b932a216c5c8cb910f51216e00686ef10b52e461f081750482052a4cac7690dde453c006899517261dac4688b930ed2453c37483a514662ddc1988f5b0cb604c4a7388c8932b1da4377914f001a216e37483a514660ed45cb89951aa10f865c883e110b65ef2014c6f100512e461f097bb10b7176c1e5470594662e421f0c3e10e0a216a5dfc7152d510ace1ff8761202e2e6c836839f0e120944159936097370e7c12a8f8b2c0660f2382cbbf07961ba437785d51aa10f860068bbf07c22fac5cd43e18e0a0f84a414bc58e024772382cb9b0d62090c3568d330d3e055c5778bc50cbe1d8c65887050d322f1c3388ffa978f29fc34f826b098607e44a14bc58d5a53625cdcb9b177f2a943d44b9b97362efc1f0c3cb0dd60f825dfc6e917370ed40068aef0f5226a41928f130d4a11725c9c99119192e4662e8b8b8dd630e21eac3d502e12dbe2c887f90b1e5c2c0a946638cce3d5212cc66304b12d3e3328b4e96931ce489049698cca25a2038c57300e12ca60069754962f0f945c84b07801a4a0a569c1d91651233617c8fc880df015c037457d944215f2439c8cd10e52b1e13192ba80ff118c03f4105820a34ba561c7352bfd2ace3758d6e90b726a442d9425151526de15392512139102e38089b687c317546a74241854e5fb41f0840b003e008c4ff8aa90e7609049b84aa9853a585c26f4a0d8dde1ba45064aa58e8632ca52cc2a711c648ec8148537217d28ce377933a9443024c04b8602940b0f64a9a49d9832e54da4eac37b051d261630593b70c764c7ca958ab729551f063e08cde92bf09347aa46c78d8e2aca4acc619003e053498642598686096247cc56f26f21fe447c491d938646ac2b788f9a932054a1fac3f52c45237eb01983d071d230631d901685670e7c399873b07fe0acc50b485ba0da3e94100822490430ffc3b08c968f831b843758cb68f3f18ecab5472997ea28ec5b746a590723d6c1998c6e8d3b04c49c2468d98ae175c6184661ac024f022bbcac302662f12288c18918a513261eb82a70d49118646092ca87ab15ec1ea43e38f060b8a1f0d7ed00b621f21eac75f2bf9035e06b8bfa879f07748a343a98dde2f9a1cec0d92b0d0e5625f824286cb0a943524363a45a08d21b0d6130dbd0d663c1877d2e650d5e56984c2867b00b40178668867700a4aaa42c796921324592429fa1e652342d742978cbe1a72122c0ab0a06089436d4241978e068a11ac21d260108ce46f9568844b1c2438380f0844701649d041efa81a0c120b2c7a5080259720a8cd6d1aa6173c592414f8dd61ba4674414b847605d20a4c73b216d051626b860d2dd6180c39c8789290d04d637786e91971035e378944a805300a42ed85c1158d00a656485c917f1006e2a7893a801b04d406b800d0e520e7484386de801b035c14f816506763cec06b8745003656d40a48145029608d411280290019052e3a280d702ca0cec00d95b5029205140a5800d17d2303a0a5c1651e76490419d83d501ae2a945ee915e82931d1406b81650676006cada83d50c7605241e78d712fea3d7c9ff877b2d9d052600d874502ca0cec2bb94d10c763d8a0a2c0d702ca006c09a836102a2059419d83d50e8a035cada875d1e76088c32f87012c0e0a5ca53826d29bd006e06b875d02ca0cec1ea8f3b0e8a0d840a48b170296051400d90ef0466089460741458e8a059406b875d06760d8479d8149162e1cfc0a2814f07aa0d642c081ef27324f6c69186bd155213020f7cc0f02ca035c6908cf12265052606b8149026a05940a8cbe51535052609a9507026a035c0a4865f0e02521c5b3414986c2035c3ae8165067604d43a281491736449439f865f1535052609a874501ae059479d83d506760d840a88149239a08cc1128c7d0556541a0b2c0d7053e035c0f783390e8a09041ce93b10e5204d40b289d9248105960f7839d0672035c12a950b058e09040b78165048a035c19c8165073a0954a85816d0e52584419e876304aa0e54159910e867b05444a342c782ca035c12081ef06720e7412a950b02de4e9c1b19611048b035410141ef8482059412281ef0c760d5c06b424586c22efc1229399058e0ea409a87570dd20d92163c16501ae0cf41f0823504821d148ee92e10f4608ecb9c936d140a03649ed82c6875305941b08131026a053c33086e913a90d861228959177d0d5e3b19530863f186ca994245826a2a6c12280d6858f1aa4170424181ae090414fc3a9210d090606b875d026a30dc3a2829f0e520ce412a8240853f04d40b2868c848345f432f950684771e8c380977301d226dc150898481af247406b419d97c6448a06bc0d70e522efa06bc24106760f5479d87c1033a1d7c14f8bbf046a08ecb1880b308f2205c9cc800d10fa0c7c06b895f08c10a7e0ce875f04820cec1ea8f3b0f821d145df82352c6200341638357053e430c5cd947b0cd202c402f94d105c60b842bb831f24be40943bd8a170f2e103452c8df90a210a7e3af901518fa0a7c8128f8e86af38ac10ac2a718f9067609a8a9b04821f040ce8bbf046a02cc43e419d84820cec3e0819d177e08d443e9371001a) (ReplayFast.packedGroup 6 0xdbc20583d7054e0fbc05589691bca089c56c8349042a0dcc3358da70ace518a205c36f0db60d6422e817502ba1ac412182450d5a1a7c60a875d0cbe486cbb292b5047e102c20dcbff0b922b3a205d503106e20fcab083e9262e102c88e436f88ba05d40ae814b0d5a31841f78470848b1efc9c785ea829709144a4874d02ba1ac412186ad0d3e0d6422e817506de53c432f938124365d94148814b047e106c28890ed283e5992288ccc90b82334a20dccfb0b8234121b7c6a30d5a1da450e82a319ba0dbc6f2818922f604c409d837312450dbe3df938f0d4909160ae86ad0d3e11740ba835916f2308c3a68c611856309c288921b109208fc421415d8dd20d6422e817502ba106c36d91ed044e02ac3a6876b11a246347b581310de21ca41b9861704864de42e28bfe82bb1ba436d874d0ed6234441d841b1ed604ec8f6833108ba0d640ae8dd5026209144d592f7199e185c1b742459a0233cc2b4861726f233ea0aec6db0e9a1dac468841b23da3dac41d845d06b205d471587bf0c1a211c113813b06621d3433688c90ac64dbcb7596450c8218fc0c18b3102ba26ac2e08cc882bb2f6c6578cf3267e4d3c0ae8291048a0b7241dc6db08ba1ba45c489ab170d106e36d874d08ba1dac46c835902ea20eca3386e90de226946158bcb054e02ac4b4841b06922b6241dc45d0db605d41ac94670e9a1dac46888470dd214466158c27179e14441db46dba8ca20ec4a440ab87ae0a9c43e80b1015625a40488a9915fe301cae9822509a61b6a41dc45d0de220ec1ac81750dd231cc5e883d707de32a4a7288d111b24634444886112d6211464381310c2e289c64f937910e52526a3286e9170231bc22e817506b2252464d8ae115d925263df8e2b193e21ce2e08c90908b0d4c1aa832f044e265241dc6e91701198e43e899501622a62315c2ab15fd1176006845d1a661ac4356869f06b218ac1ee82430cc61e94ad6907f0d4b1a8c3568df48cc70f7415b841509d2192430987ab154a153c3c2815715de396c1928e4f01fe0c74b5385468c57117434f8d3320fe30522f5cd330d5a38ac878445d801a1b8c22e87430bd62c4c1ac445d8bd611743158ca30e9a2ae47ad462b87ba1e9430f86630dd218ac3a695ae8c571ba431546638dd20ed4315caef0d49187e1fd89b688bb1ba422e45eb8bd61bc43748ae50bb62b3a2f5c5eb0b6a187c4c886f117fa1724566461f8e860d6430b8a650f5656b477a86f10c3e2e4c3b588d1119e46343748b9117ad187e3d580e902ca34eca2e45eb97aa0d6430f83d307f6554c2f5461f86b223b42f5c6132462352a2dac6e908e31bc45e543eb89ae0a74471873910e50dbe2b4937919910d66006836f0dde0d643568d6b0bb62c8a1b7c6ef029e1da41ac8d330d5a1ac41b78d7904862f1c6a886112afa0fac11d823c87d70864a78436f86b21bbc356951b154a35442ea83ca86b31c140a7822723da0e920a7c105029e0d646b385db16390d66006836f135204140a7876102261e8c5ca8a250b6a0f844c88471144e1ea46ab8d5d07ae1d2c2b48cb50ed606241ac88d087c3353c2ea8b1c86df053c08283e119d22e5461c817518f60dbc6ab85bb1a9e0fac34f876920fe453a1f5ca270e9a1e8c3b58f6b11a204c4423900f270a1ce44a486dd0f5235cc14883d721da4f5a1b7c76906de2f148a78f6a86df04c409d89c31a9d04e61a38662820b0034082836f027226a40a787a90482335a09cc14f020a1bac09c836f02261c145dd83eb0e961dac468918d112e569466c920702625ef430f93850ad50fae0a78dc486df04e41b7862b13510dbe0a786eb0272336408289a90226053c1b787a3144e1d841da8a8b1b8a11c43b585b5156a377c468856906b3225c2f5861d06b10dbe0a795a48273041409c814f1b410cde64585c1193904e609c83e117d605d43758be5029e32949ec93b3156a211209cc14f020a1bacad24105801a26a45f58705029e041437586f3027230c44c287a9048233642b58ae116b104e62cc814f18621ea41208ca519b20fac19b8138820b26a43758105145106161a08994820b041408986eb029e30c438287a91b462f7409d93d906660ed441c410597d61bac3798105145104e69cf813906621d341f5884506de0db441d81852c4a084463a87f49453053c9ef4105829e30c461b935f0e0a368c652813b273e33640828bf90e6228a261bc14f182130c60a78bba97f30414bf6873b00462aa25f5c3e1029e4e2a5f4c7a30b6928369af83e68b6b3e943b082250f2e420431a85b4829f00344d48a0d17ca053a5cbc7610e02095414b414f8dd21bbc5f48a0d0e0a2e5c0a7860b026a15ac57083ca829f1ba450686ef029e04d41ed94af0ad5053e0a786e90dde28344c283db87b617046ac4be9935228345f2814f0dd21c1408983b50ed62344467918d026a2e465c8920697cb09043d44b91a40204c433694e70f7528360068a0d172226a25eec34102092e46377814f172218ae1a087a9020b21f4bf6937126a23c4c082801f03d6068cba696170c56136c8c74b9182261ba45cb87051aa232e41da813b232126569a8918b1e2525ae09d83550cea5382238c7430ae236f4238485b8d7a25aa11dc3ef0475053e42d800d07c205d43b486ef029e1ab46b58ceb18fe30ec2e68d510662546c33882411076)) (q (ReplayFast.packedGroup 6 0x22f696a88bc8afb0f9417182db015a15f2584c479201a3efa522ca4516122e340998c2c98e7432c3da496b94de428cb1d4397962a0e5a161c567027649e20d9c2c303662034408916910be25ac1aa4c6f8c2e43fa630c3e5014e4c6a471c8e324a237fa591c1331646278a581c8ef00522af2381cf9f0e051f9e83587a70cb2184c30a94bf243247ec3f34ab596062ad24edc9db179129d62fe96cc915f29d462f466b8e9222bca72436d82261a8c69986db18c256dc68786c306621d34335836c98c71da408986db075930fe04692c8960712b424d90d486b332b41ac8ca4930b0e7c581432b8656261261cc3ff0f5e0e7c00682b3012a00ac04b80df02e658dc36e4b1396262f3242ac3d3068260144c1452d85f214b442a90a0986f1d7ca564c35986a4a824b5c2c108392226444918d12d5282e5058d24986b15d439c973508da1442618cf31095a124c7974c2b89263c240be8f1a984f124c7924b9d803a2e72348c1c707cd0b6630887430f46119c8cc854f099e0dcc3c285b30e7a1964b168c2f267a071c1f3810305b20b4447b8b490d2252e2611d723220e196260cc17319ce05c260ac73f043a04ac7f34c11820653d2603c06b011e148c8f04bfd85d23c3a5fcc6db02e92fbe378833a97d70864006823c8b8b0f5c3d283fb0b8a26da5f2d3710e760a725eec54f2b09157e9af855f05c52f6e36d944897af169c2d4821c97ab036c06c841297a303dc69c48e18a3613ac470434b87860d2a5ddc03d26652e2607f91a324460adc274963896d70f0c9dc4b698fe621ac2d2852930220fca119c2d904652cee27e8784964307940f394be95730a841704ab59ea2124c7a94aab830212b40bf8fee95432eec0e84389803e0e22508cba109bd262e2e985c717dd257680e865520f1237e09b8c4e8ba31b5416e45778c2e2ad21d0c76107fe237c80b42b3873e0acc01c424d8e8602049ee824d0726164201cc0390742128c1cf876107fe405c46f8251245e20843c194c703ce269c52895850f51108ebd18ad087271cd455c438d8dd232fa134c14f09b100e61cf8761056641b41ff90170486237c01c826904ce3dfc59d4039873e1d84776922f07fe405c46f90db04a22e6ca6388210f061e042e8824317120acc20a911d03ce269c528975b1f8e2c84b6c838d08460e4c7be8a110072017c550895d1556207c2bb495d86d23bc44c58f9516d6489c4ae457797a215dc5b44bd18dd61bbc608438dac4e0e340b98db12e152f3e01893c295db42342949092871b0e345764bcb810a3bbc78b4aa1a00a3ffc7fb83b330110a5614a8aa084bb097416f4bc783fe128a5e2c6470f2d2eee0f08f7297272b6416e4af18ece2bc25c8c7410f42440a097c345025d2e261ef8820970f08f4b6c951e970304dc6d14b7990ae144a598c3d72a6d2c8e8b581b296272fdc09d8b7096070f744104af58cca065c2248ad9015a21f2579c1892ce92bc61a2964095df05bc0f3842326fd2bb6012916702e52b9e3658f7687eb0b7c171821907e92b8e571847c94630d0c5184ae58c320534abb974295c7053423597428a970374269854b0a1d2b361b98c2f08c12b261a1824d043a5034a5b4ab98e721cf48be4ab580e231e4236814d0b2d164e95084730b2529d663486a118c5114ea068452842b0f5c10a4a59868210249a84a31846253ea514c63f01e10ace41087810f561ebca638fa504020acc0784a1d80ba08f24c2d025202d257e36084a09293184c91848cb8682257a439cc350dba14dc06343f9ad2e0fe22bec2a50af904be2bd812e908b02b44ac483b80765b7a23ac01d005e11d4b2346b1812a4fca2e8c03106860934b0f447da632365a230d19929da0dca1b2c00d08ce46641b994c30b6500a601486db02ea052c23e83e506ca052c23e80b3005213a436d81751076153c1218af30d6217442ee8ae308c226ac578483b92aa583c26981f7107511f623e82430bba26ba23ec14b08fa57ac01444698c3602bc23443658e8601c488591db2c1e54bc04b84d718f208c4333836490870a9440b483b94924cfc1508fbe8df308f410c928a8cd70be437c402980521ac412186ad0cd500a60a586db0052552c05984e902ea232c41d82430bba175c581846115ce26ac57a483b80e2186c233919906e61efc0a68817054a23da3dfc231046e34fc56c4729a41a47aa014c47d00524acc12185dd0bae1bc4564447d8dd21bc44d785d517e9118615b95c910fa09c413a827308c1051630d83d9028a53f423e44619e9e11847ea41458336051236dc00d06b115f630781990af915462a891948cd7366c9598d088c5701c463c44d18c7e13421acc3592d26052a238c62714e90d660a584710c360f7c3d2866b228650bca2287310d4a18ac1ac46a58f4a0f7c1fd95d12a7a54ec518879886b30f7c30d87a5288a50bc81a8fbf06b211e2335c14b07be11c430d95db03f607d43d290fd288a30641128245225e1e62315c3df0c36576c2f5c1fb03ea02cc19294031f7e0a8407884d32bd2583c2a48d1f1e3e54522e2ca592b91144678f86d9055600da23ec4d72a1911c60a581ff0dde5a4c3b48d4d08f911761129028881718ac67a436fa64205c41a4967c86b308641824245844a5f820a5c00d02950576227867682970574358824308ba1ab40a586a314fe05d41ac82450db6) (q (ReplayFast.packedGroup 6 0x2bc41c08ffd00860e5c0d48447212a29fc089886f14aa4b7c87b908d10561254ab887711866423c29b867c90df111c7da83c7211601fc1c0839703523ff40218af10b32078c7bd83431057425453f8025211a12543b8908f10ae015479992ed0cfa1d5e18085372495111e1e3908b07023ff40128eef088b060479943979ffa078c0128e8d10de080c87b89c300262af4089909504ea35140a7438195e216640f1807f078e422c7da853b004a017c1cb8eef088a0e0404b908f088e06a4101815308520ce47bd44479e6603e429d93d10faa477c8468c432d391116799803b00be166429d8445088e110c585908f211a310cbc89150872f0f1c845805f15e201fc7da853b004a425453f8113070200d4222844708862c2c847908d22a258bc27784952daa11f42328d168703017c0f1839705fe10a496f8a19040501fe84283c721163ed407c8089004a3a3400688811dde015484a95e1050e1c74846806b0a3a20ac810817d1ffa431403f815302ae00c408f88c520922e1c0ea82b723460bac84481e5149d01fe1e3908b02fa3ff4846851d00d6009477790950e3a29fc7da8e8d036a41240ea83812106086403f81c9038e00348628785156e366c90c8756956f2414329907517bd22a6105911b110b366c3ab482b83c60f1c8458881004a3bbc846851d210a425438e828700aa20ac7da80f9115208141018649082a60cc44288332e0e0c7484182b717d522a67da8e8d078e422c0068881004a3bbcaf08287212a29fc4548ffd0086078c846851d210a1c7441581a9153213a455b8173006201fc7d94ab79f6a0f1c845882b210a00944408eef212a1c74846851d1ffa010c54c84e9050e16643b8908f08864b5c4629378953303e48f3809e915301548ea811d22a20564862907517ae01fa440c3c7211620ac0068fb501f23a3479982850076510403087c70fa6323c0c08ffd23aa49848a890c50ece06a4b438b069057009424495e11dde12b479943c791523ed21c5c43b21190e0e290851f212e345484942ad856e0aec64d401984e64fe48319083009a19cc10980188443022c84a9085050e1c745c4854305d60b9c44090892106200410c82cf250a458210dc4f51b650486006815681b302241568827056e425c04e82f923c503360068158804b044484880cd07060e2c39d873701b23a340848f33004a0f1c84580d501ba036c53d908501b229447da81091e660e2c39b873d193e04448488e8d23fe1f14412882b09d213bc847844314ea235c82486c3043623540d58ffd0242017c01b88590442418c9d6908284370e2c06d80d5056e0afc15d90632106086c0308a99055920ae64f91ff0f8e1f4c1c587370e7a3a34a0b92c7056e418c0308b06878f035406e80db14f6421406c8a511f6a0424799838b0e6e1cf464f811121223a3427a83c7209220ac8f4941703560adc15f8ffd20c60174583482b81b20424799838307161cec39b8e8d004b009464743c781b2036c06e8a511f6a044484884f501aa29ec84281091e660e2c64f83c7282e2adc64743c787161cec39b873d01b63a3415b82bb078d0e0e08485990706422c08890911e66423402096548707044484883830b4f147484643c7878e420a1c1c5a707160424799882b191e06041c192611ff920ae2d38f330b320e2c64f80dd01b2036c5288fb523fe1f143f9882b204244249df904890570e2c1c1812725b1169e2cc838b0e761cdc39e8c9f0222424406e80db01aa3a3484481031f6a042453d8f33210a0bac2d381d703b64124810908d156e47fc3e2886b137e5a7421c908f14ea3054274882a956f06049908ffd06824c422d3cf330076022464f80f324410e2e65781112122169c845838b11532a54846438b8b4e422c45480d501ba0e2c06d8a7b210a04247998c9f022242448ff94170f8a1f3c15b82bf0576218c44390632106487c9a690970d861b4c8e8908e8b4f22a406a80dd0716036c53d908502123ccc64f85a7282e0adc15f82bb20c6420c0308bea8b53146c84745a79152035406e838b01b629ec0848f330222424406c8e8d191e06047fe8027023a16a42d3922d10b220ac84648a9822213dc848482ba10a418c65a920d258d15162cc969c8717044484880cda126192c849908d02063ed408480cd1946423a066c1091e6600ec06681112122147c64f927d021e42140848f33011201ac08890910a3e327c07980dd01b2035474684e909ea0e2c55b908b2106110c92982e709c21b0c2a2882923ca20ac8fb92111f7632d40ec902100c241240928c188a8b0aec173806b05324eb410790631fce32cc5e881d903ba41240929020871713a427a93350886422a066d0971962022403581112122147c64f80f301ba036474682ed0a8a220c440887f23ee1f4c45480cd2452042465a81dd211241247998ca3204200ec847812518ee13a427a81712c4e422c1c59751043a3f9a65acf333062418a659d1f723d532c60879084995f040c7da4ca983023ff2651cf3300760444848851f2f0a327e0889091095a04247994c9b97d6420a648c795211132364fb9048990f505c96382b70576418c839908298ff0f148414c778142027c15d81a927ee420a63ac7a10eaa4eec9618798985b39743c24b8d8e821e848ba43f587ea10da474c1d1052252f20cdc19b11d10b1623c830f0589) (ReplayFast.packedGroup 6 0x582cb0e818b1a36420ca588d472566425c9e683d120c5065603f8f3303023ff40128c8f03c608140e4820b1d1a5a62036c07f1e66323c0c08ffd23aa078c0339091004a01b432886550a9a49cc0ca842914aa407c101800d07ca576a0cac067212205f6328807f1e66323c0c08ffd23aa5834930406d80fe3ccc64781811ffa47549308767023a078c00c8fb501ea019c8488025040a4b7c0d481b52112582cb0e90491a362a04a589083256601b49e6906282a30034159817680ff019c84887e300fe19540a8817d0b2e0144006817a82fb0544033909100fe194484987e3211605f424484b90eee4254846843b238221b4433800d02ae3ff4364967b0d5a2af20bec15100fe019c84880252cbe02147fe801f001a05f452290210bba078c0b990f71579054603390910fc6422c0a88ffd00fe194484980191f6a42348e0886d10ce13e4bbc41518352019c848807f0ca2424c32a87e32116597c02881b50972153c0069049212a42340ec8a7f2382065443696fb2976200408a9745127608a40c6407f80ce42443f1908b00323ed403f8ffd2cbe014424484b9001a42548468a7f087605440bd81a9036a41240ca96fb022a048c08e902103aa167c11985e50332063480e89a71006201c20a832323be20cc842848324ce19f418390828467019c84882330a6244c2119c5ad2432168a0cac1b52092422c21d806b00323ed4023808900ce424423e95a3271a083c88f91d5212640848e0811b2d5905ee0ab81530246163a0a8c00d039244fc0ab8461296101fe03390910fc6422c012813102fa40840f191192ab201fc3bd861b02a2423c213901882a300647da84f11a9a444c0a8407f826205f48109119004a078c87d9701003255140e8882126410066033909100fe07140db81cd03963ff40bd801909d213fc284908f211610f40ca8f33279612241b9908d02fa148cbbc902110ca5bfc43593971e0611fa0cac07f038a32a200cc07f038a3ff4222817b00fe06dc824808b038a3ff408c8067212200949e5804f0fc6122425c908b2ab24254846858702fa01ac21d90210032078c842855d115214cc389909682f701fc0e5806721220366746910a80ff019c848802500fe3ccc0bd8205191e06047fe88a70a9e03620bdc07f1e66019403390912342422c0e981e103ce07940f1904921264224810808b02f63ff498488a7210a13a427f80fb05d6423c21e85250fbe242203fc06721224f2c0278fcb001a153c2308157223209347fe4067804a019c0ca823300fe3ccc7e588190c26231c192820680ff08cc0ca8067004a01fc10286130d5232a203fc233032a019c0f281e300fe4084103817b24b210bc7fe4233804a0654119807f062a080a03fc19500ce07940f1838f00fe4f2c7e58819120a0d940068b0302ae3ff203fc1e300fd0c561198649032a423428e80670a76009474681f906223ccc62180fd062a470c53395111ffa13a400f805b02f615048459021110610ec0b991df0b3211fa18ace8d004a065411981f9149d0c46527881884670654846806b00ce0094102820703a607840f381e5082a41248499089011608cc40c92cf056e46948424233804a065410281e32042081c0338e8d1e6605ec7fe91432385065603381c51ffa111403381c51ffa08cc0ca824d82fa4082119c067279612240e68e8d03fe08cc9788221a12a1054006908d0a3a01ac84280ff0e3a088484b867d0d2e5d844168835116e21dc35a836d0d6d08ce03393cb091207147fe81b72092046404581a9211a009477786bf2ab23c0c0a14221a10a06dc824808b039607340e2869f0e3a0884215908903ae0bac5c44221850e421407f8ffd209204640d48e8d086e08cc7ee84e921260764110419580ce5c040e6853b25f20652114c5e7211d050e03580251dde09ec84590630876012c2c3923710da219c8d787b12cf608a40a1419580ce4f2cb80890503c606dc82481cb039a07148468091004a3a340bb824d160206547778281211642145ef831506221ee49079092832b019c04881cd279607141268905001a3ff48468e8d212a044c98386532126166c46f8d8c81b3015c0e28f4300a64542033c0d900ce01fe6478f3280cf0dbc0f2908903ce424c0f0904901da0364810806700fe0f1c8458fb501f202240128eef00aa09cc0429095001a418c244817d0b3a42341c08ffd218a06540ab84671f2e494c84784ef2179065602280ed01f206a40ca877100da423c841844311490dbe06c902100fe0f1c8458fb50a760094647817d1e663ff4777913b212a12241cb836f21110e5e846859f14fe0e0c03380f90112076c1cb90931a2a425c33e986f23be5a8a1cbd08d01f2022432583810b42423c277910c8703425c33e871111990dbe17f842904063dcc0128c8f14323ccc53f8eef2129036603f83c7211603648ea8ffd088a078c0b9802b00623a340bb83932c4e47540128eef04e60034a3882b32e02080c30a900f03a24f3c8588bab2bdd03667da81e3070246dc7fe8043264241240d5807f02e200ac1c1801f0b3203e429d8025211a01ac06c908f0ee212240428c4281b3078c8db8ffd00864c8482481ab02e20454019801f006200941cb908903ae46ec84182fb01b20dbc8268202872f078c0b8802b05fe295496f875f0f4611c21c0c59900fe0f1c8458fb50ece)))) (q (q (ReplayFast.packedGroup 6 0x19c32485410a42146c84b908f012e321c1c1908482bf03148d09091004a1aa4033864901fa12b40af417d872e220a0afc4e90a0616a42a040d9a106436484240cd896a44ea062c0670c2a3a34b8a407f8ca2424a033c0191d1a019c126848902be033484580d902fa06a40cc84e909fe3ed402381cf1e6612e41e39095211a408421d859f00fe027c3ea87d123be1fdc5b493ab2212424c84b9049037e1e2459d407f849a057c00c848902fa06a40cc84e901b213fc7da80cd2116011c0e78f33211a019c1e390210b3e0314a188871036a44d403f41cfa3fe03d496d419982be0c5406c417d80ce048206cc06702fa0f1c79980cd2116423c21e815f049a122400c908d0a4606647da91ff09e203643e285990b36218c84984cb0a6207c451b4199838a015c033911702fb423c0af824d091200640129021033212e48468f330b3e05f406c969d1f6a21c4354913509d2442491990490bca078403a4199a11e0334845824d091242540cc805700a201747da8f3320c619cca364199a04255e4810908f049a122400c908d2d3a21c489a9109209206d400c824d09124234b4e8871226a442482480671af505f6066908b003206a467281c51f6903360af824d0912006425a8f33211a0334810859f02fa423c06c969d1f6a21c48d09135037a01fa0becf33211a40842cf819906290336033811d00be03320afc06706de422c02f815f023a03320afc36f2116093424480192042057c048809714fe3ed48479095096e3ccc0be908c82bf4084848815f21260dbc845824d09120064846859f070212dc79981cf2616179489a9109209217f4847923301b213a41194381a04242342cf824d21220dbc84585a702be424c0f380670032009484a82050416003483d81c5036a2f1c8628fb52092277c07c94550d120b9433e81c98a7203c20b3c86b0fe611fc00a816682bf0094033815f204204741e8836f2116017c74681c924c2078c0ac833923b25a64105415f8b3a057c848864b0c3a00641c043d1a122192c30e836f2116017c0338019222e40842ce83818b5a2ce21b7c02506de41240da81e104090dbe1e8909321220dbc810859d00320e04846436f80ce00940f183c7040a0dbc79943d1889e42441268067003200940f383d120420fe4bad820b20f606a40e281b5178e3ed4824859925224cac88443f9849a113c25e43d1897a0f1e08e805101990e5e799801924c90e06aab923686df00640d481c523d23ed21b2c67520c5093603392191b39066600c850909f63ed40ca908e80cf019c8488199048612b489d8f32839f00649859135221222cc824419980ce42442c18489039e0664845908d064609347da908d0332422c24480672122160c00c9237097a21c444885df0c96424c0f381c52eb506660e781990912019c848858308ce118c25b8f33211a08cc19dc323003247fc3e588910f8a1fcc0ca85df211e192c84991d514ea01fc81041cf8332122403390910b0600640128e8d0b324acc846833b029a051cad18eef08c63ccc98591351122177c3259093114e079c0da8fb520920654884908f2042025c0e7850718310cee0338199211a4acc2cc84892122160c00c80250d523ed4126908b096e3ccc98588910bbe192c84981e70409093691b804709ea0fe20ccc199049a019c8488019211a0c8c58c8b390a7e2d02191c59b0b3e424c94f9020849b019c25d805f212a122484880190b325b54126908d0986147400681532dfa045408f90212092075403696a4849b051cb6a8067033212ec02f909514fe424400c8d8300da2c7c5ae41cf89be1394b6680ed20b646dc2d64199a12a29fc03380190c2e466495984671b161cd447b908b098a1dd4006817b23b60cec0cc906304e608648429083057601bc7da41998ce63684211406d80da5e945ad406d8d461f22033c06d0aae0664191908f049a4e34845806d0032019c90c8365039e3ed42788b1b0b822c920e7c01900da0c8c8478199271a093403383651d1a073c2c783932b1a0db6abc902086cb550c59b424d8912422c21e85830b324bbc0e78fb5008e13c422c886510d65a748464067a11e009490c806709723ccc126908c80cf006401290952436157403385312126166c846432380da0c560128314833301b40128199062b14bc2ae4199833212d4799806d004a4234847824d849a424c298855c849b00642cd81950467229c7da42298d5e17820ccc55700db01b484641958936036203fd109209101b603f846700d9062e24d817d8b3e0366bee91fe80db1f8c0368f3280ff0064845966b271a15bc88f88b323aa424c82490210b3a555c8e0406d8936090a033cb3d003753fc5a14019804a019c848807f1e66323c0c081e31ffa475493087670032006c10591831b3a15bc68d948a8037019c848807f1e66323c0c08ffd23aa006401281e3023a006c0e380d88037080c02993ee803301fc7998c8f03023ff4930811d03c6019c8488025031615340be8019012606d420281a0803301b4842807f1e66323c0f180672122062c2a6802502fa29bc84182e70ca2424c32481811ffa47542cc926100323ed407a80651d1a41249c88ad3211e35dc00d417d80ce42440be818b804a019c84880191f6a01fc7998c8f03c606047fe806d210a47549308767023a081410581a9036a105482481952112) (q (ReplayFast.packedGroup 6 0x822090c1e101b217dc00d9385004a02747da80cf212613fc29784c71ffa04847e580b720224684a7a8f3300ee007c845814f01f606842c38ba7210a0f5c9e49406824302740db8fb481b302747da81b72d29033e27f80970bfa07b453a868f0066008c332919b017208949a9409d812e006c7fe8019019e3ccc07a908d093647fc04e904903561fac06c800b0242422a04ec0cf1e660064846849b23fe1f2c44887c710ce1f1443584c7013a424c00d8ffd0bfa04fc883911f211616642c3843b2862404c2f0967b0a561a8c335413f898e033c04e90930bfa3ccc846849b03ce14d407a9091001606a4879969b2262057c81040cf80364234067908b02464244249813e819f423406781412042006c7fe848d033204fc88890928283006c7fe8019004a078c042801f00aa05cc845937d1eb9033e846801b1ffa0064244813f024612e484590950b0e033c81081412126166c8e0886d10e246bc44892cd0bc2412408993208283194480e91192236556459a81130db62cb2067d08d0876006c7fe858700d6010c0448019004a045c2cf81992126079c0df94312026033c33e962502821edc85187f50ffa0cd484188671126084cb3d8c990bc106fe2c3804310da219c27c84588333471c89b91c0827f423400d8ffd0032424400580f9035206ac82481252042057c0cc90930c9604fa0ccc5fd0a6a439c898415f8b3e147400c80251d1a192409f90930bfa189c329864f29120b94a4e81db0f0a0efc844413f8a3a2da443f9302824b0784b4d912922320494ba6937a813b3ccc07a8077a11e006c7fe8f33007a019400c8077212212b4325851f00f260643e287cb10d622440af809d027d057e44f886b0a3e192c84780190a6e423484b859b0e225a8c34089bf0bc61bdc3b58621088248a48b7409d80ee42443258f33095a147c00c801b1ffa00f403c87cf110e150427492530bca3ccc84884ad00363ff400c803d00f21f1444f864b0a3e42342cd862080ef3ccc012852f00ee1574297801b1ffa00f400c80251d1a13a427f84fd09f63ed484584a700f2073c3e281a90356213c3f99049238e43d4104902105ca1054b4c931d21120ebc0ef83f080ef006c7fe8f33007a006403b87c510d61fcc44f91c72042027409fd08b027b4704846409d8c923ccc88385e50c3a025c00d8ffd007a0064012813d212a4234576859b1a62188c84b81df1e16422200ad7dd00f1002e0059085013a3ccc10d801500c2006462182ad11a9002e04e8f33002a424400584af04ea4252005c09d03320adc799821b002a018400d8ffd027e04648248093022e40840058115212203e40218019004a073c8ff84e909de47dc847844310ae29d410c90932106147c3ab901f212e42240ef8c3e813b005400d8ffd027e045c810811920920454848827b212a006413990850e3a07a4b1381712daa044c5b2401580363ff409f81172042046482481e90126045404c802520c6005415b8bab057e421417d832d2c4e0cac0b8401582be425400d8ffd027e046482481172042005484880f9008602743ea91df037e12ac12141bf89124234b138599137d057e0af821b004a3bba0afc15f03333ccc00c8f4482bf0664799801b1ffa04fc08b9021023241240f480150436424407c8043013200640128bab150201dc3e287c710d61f4c9e8908f037e14d484690930b3626fa09fd09100363ff40218019062a04fc0ec8f32827f424427b9091211a147410d824d062a03e400d8ffd00860064012809f15321f543ed91df0fda221c09f85410c9616dc84984850c4e057c25b90950e3a19f41809084849b424407c801b1ffa010c00c908f09de027c3ea87ed027e093418ac4932119093600d8ffd0086424484784ef01f2027c3ed88870a3615042db87712119086e848908b093e4244845801900363ff494887d50fda03e42c3928d002a086a119c51d09ea122c54c41d989ee073a0dfc489004a429462141999e66418c00c95e7210905f628180252672006c90585030886016c23b415f804a015404240d980363ff40d581190f8a1f1c3ff87d3031a006c7fe81ab004a07640eb9093211214d45438a5501b1048e2218055096a29da090c5e5220d033600d8ffd023214a400c859b19c61794883908b018b4704abd928c80ff51f490e88e08037006c8464067801a054a00dc01b2116031403386490032123409085830c22163c091807f2042167cb8c888d10d61fcc5b4969d2212424c646908e80ff019c090801b2302475200dc0c500ce0064846801b212246847da815f211e033479981950b3601fa066c01b019a42420afc01b21224234012815f1e66126c012801b2122057c799844309f603148d08fb5211a017c00c91ff0f9622440be858308ed05f6033864900325c642ef90210b3247520afc4b52149006e00d8121818a048200dd08d0926147406280670c9200940af844300e2423c99c8fb501f213bc0cc85411e66220c00d91df0a89057e2c1908d092606fc00d8f3301fa05f407e84930a3a019c324815f0a823ed4274833a8037160c84684930a3a019c32480190646282c2ef84b70eee223484a886b003612120dfc58b0b064234249851d00ce192400c85990bbe2234447886b11065a7484790750c5214d4b66929b09d23ed407c85408333006425691ff0f9e221c3e387d301ea) (ReplayFast.packedGroup 6 0x4e00d900f03c6012c7fe8019004a080c0bb962729f2460c00990492ffa2af43868cfd03122462024c5990086078c02483a102ed0126846859b2126012402181e3004a082a024c1a91d1a1944329800b260e3ed2021d08d2042167c05e805900363ff481081170096423c846843f0a4601ac04780c52d3a01243fa88790fa648e426685e50d86033484985e7209202ec0d481b71f6a010c04f80f701461ec484282b7041e0a4ca9f9082817707840ee801b1ffa045c025908f0a46023c00c81a50332124c24c908b2122425414091a1017642143f08fb4819b4234025908f2042016406280490fea21e491c85e50ff620743e988012d3a00940f380cf2146420c06c80cd0f2a422409090490346522400f803307a62bfa090c2f1082a07541d983f081b306a409080d9209104860d4801b1ffa024c0db8d151f6a421402180f7013d03660f380252146420c00d8ffd022e4af464840cfa11a012c847843f0a46016402487f510f213343629096819b4594249909081830f14b1140498096423c846902100b2031421f8523090e02f400d8ffd022e01ac0478019004a3a34b12816907e64424bd781d306d2424c82490890126268433e909504f6418c02480c1099a21ec3d9820f0426420c9d28a87078a4e8c2148421085618fc0d2930705c5030601280931342012c74686c30181031600d8ffd022e012c847843f0a4600640128e8d10da21c443c9135099a05a41f991092f5e1b0c1b490932092422404989a1018329cc44593a5078a10ac3c981ee817b4084846804b211e006c7fe80191e6600f41b680bd019a5a7205ecf330936423202cc01b1ffa408408b804b211e42342918019004a13a405e90910182422c2788fb5018a29e402c90930a62033a066c87110ea44d43e793892c49031600d8ffd022e012c84785230032013c7e58a4d035241240ea848d0b3e4a340b387e88183408405e909109d2423401280c11f6a031479984b501b2424c0ee80cc81b319442ac40cd818a3ccc2cf84b500363ff4025908f0a4601ac00c80252c4a1ff43fb88752d3a126484a8281210a156c3eb8533212d0316025908f0032062a060d021017a4244274804b211e4234291801b1ffa006474691a1036e41240ea80c1210a0314799803d01f6126c2cf807902ce1f12062c4b5279503068d081cb039a4bc48859588817b13a400d8ffd022e012c847908d087e01ac0478019004a13bc2758fb52116016c89e940f149a06a482481d5017a03fc84282cb05aa420c831859f2272084c3db40bd83aa006c7fe8117211a012c84780bd0fea1fdc4008c07031a0b942f3909303ce294429c909705da0bcc84282cb210502f60ea801b1ffa423400c859f2c4902ee049802505ca03c4299909705f20bcc63f9088813b13acbbc407794fe009438e8711210a531484b405987e616943fe88752561012e04e8fb500b2013c025909300363ff4012908d0b3601dc05b84e909fe140c848908b246e5a5cbbc40778096424c846859b15da016400d8ffd017a412408c809d1f6a00640d480c5211605f4281812321220c543258a0b19c612dc2f290952a1219f434b8b3c80b3012c84980bd209202747da84c7004a3ccc03b80d901f64244842852f09fe088c846849b00b206a4bdc80cc80b3166c00d8ffd003246840a7908b0b0e08a48e0404b817602747da804b016614140128e8d03ce293a025c01b1ffa02747da80bb0a06422c2c3804b09fe424424f973509d202f482481190032009402c80b503524a343f887ef10d21f2c22f947d1e66030413d866f2129030600d809d1f6a02ec2819735211600947fe80bd2092046427484ff2122016405a81a900324a34025849f0b0e1fc4434836508bd016600d8ffd0b0e012c24f8019009e0164799906328fa1f1c43391af08be41441158ac4817714d400d8ffd017a412408c809d1f6a006401281212116049405d80b92c7206a40118f33251a1fac26f87e901821794954412580363ff4090908b009602f48248119011602747da8025056e0494011804f00b2235c79990630d86019431382e50542420c109829910520e2c3d941258242422cb55853500363ff405e9049023202747da8019004a3a3405b81a9251a1fa43ff81cd024a138c80d844b0bca06340ea81d720424224955925c824b1b0c1f281a92092009474687850c4e0a8484192bf0f1a4222090d6ab013a3ed400d805b088614042c88476819f19442ae40bd813a3ed404b8025019e424405e90930a6a17f40f680f125360b94845849f024206a44fb81a5003e00cc09580b7016a41dc9a884e9056e268417f9097210a14845df4121819e424404e8fb5017a424c29a85fd2536422c00d8ffd003204848108117251a1fa443596a12119048605e9093013a3ed40db969a817f089451e40bd813a3ed40db80bd013a3ed426380cf2122036400d8ffd00323f2c281908b2e6a161c55740bd813a3ed426380cf21220364325851f03523f2c27485032116127c05e85411106477c09e40bd819e424404e8fb50352131c06c8fcb0a06422c24f801b1ffa012c27488190c96147c0c18019017e02f407f9085024a0b2c8bf90212106418c2ce8213079e158444a40d99e6603f403b40cf813a3ed426380251d1a13fc067909301b217dc09081a91f964044799807701f6421497882d72216))) (q (ReplayFast.packedGroup 6 0xbea181c77d25fe0f745ba90cb14a2079c10380b1060646847c343038efa4bfc3c1837f02f50bee354933923250be687a96af021e4ab2177c1e31f5d0b96172944f05ca0bbc370866085df0be417282ef099e419c37285c91aad0b9617282f98dc64b442e48dcc85e700340df42ef922e57c2172cdc30b922d5a151d20719a104fe16a8131001a016409b82a3027e1362151c2d5001a016409b82d7026604c4151861926f20b941778dab0d4e3702177c5c905a90b9608980290d5a1a8c5bb42d792465e346d4413f801e0dcc09f89231b5200a43538d9e85ab01b45ae8b550d5a30ca163c7a30c6e2172161c10915810ab62b78f70853348046684293a5c218cc8ee878b26aa526c2d696bb07a909368598f40846703740718707002508a6173821327a5088e0cb896922ea112457f878b0db105060a081b72195088600683ac841f083c57b421b8e420866089876a841f1ba457c417b82f6165a104c279186108162ec85d32f5507be365952683d34de43bd919683bb103c285414183c20502082d805020904ae095834a83b3079457741d787ca21120e7c6130a95073633388ca8397183426841bf817631a20dac1eb16d506ae39982ee8347264427941a19e2a27120cdc489074d066609d85670312307cab7868a808f011c1194195807e27245fe418d8ade270c8d581ff22a216ba0c5c39f269505f61ee82a72a760fec2e2925103860f320b4c39f04aa2f820b3c56f15c503c63af8f8e80375fcc4a84019a7c2247c31687a30c1203c40b381fd036a5ba43018735003211c400d416781e20034304862d2e8a44b2078c43101e1050e0898059027e050c619415f95a22f3409b8bf6828704dc036413f822636a2078c143027e18b4a5f80f10f461e7452387352dd2078448f8225183504fe0a192e10c5a291c39a96e927521e8c3ce86090bfe37e4a5f800d027e03c407981fd0222042408183ad089a12247c3815b000a40247ff90031e0a3fa480590070112147c17381dd0b4a1f720adcabd029623ba0a1c62d0f461824b99891f0c5a1e8c304814303ca03c41cd87352dd2080c0dc87a32cee0e6a09fc91f0f4604fc52a815b14120e6a0adc91f0c5a1e8c30481439f0a196209fc10f0c5a1e8c3048a470f3a1cd418085ff0a6e04fa0a0c1b72c6504fe48f862d21ea031cb2d96e881e318b43d186090cb204fc31681ff0c12056c0fc88ff0f46247c695879d040203c43848a470e6a5ba4b58803309c252fc7c18ff50a9e16e209fc7a301da0374077862d02b618240ff88ff0a6e11c43ce872b2d3104f6b84952682535f4c56e412590aa1b6a091c7530585048632893fc823304a42d54117858e2d8a082c3f72b3503f63c28731079103e610081f902ca34ec07840d9adca0c0a067c7632d7e586a066cabd2ab50316309890e817b18eca5f40bb817a313405d94a0817b317405e8c57134a1bbc4a48c3a817b564405dcc5d146602f406292ff017502f606780cd18ba052c05e8c57123a119caf940cf817a315c0678c2f06e5033e62e814b017a315c48e95f2819b31740a580bd18ae2474af9861702f60dca062c7a318ae02f43d19596817b19242e0868d2566313205dc5b518b9028e02b811f037a054a04ec6e9013a028a05cc61b07ca02cc474881681471bac37483e0813b512403fc913129250ca03cc749115a1a1203bd7510b550166bd688ae809703ec9d6803f245501260f2975a8087183c0cd40258c2618540a7401b94920066316839b061a291a00ad27f23d5004e48a8c368017012c847801b1ffa006484685230086004c00a81a9001600943f1908b028255642c3943109722c9c43690952daa46bc59a928d0226045492e4025a11a3ccc24d801b1ffa00f4009804b211e423400c97de8017004c846804b211e006c7fe801921220124b4e88750f9e002c799803d11cd002e025908f00264234024969d10e22244436886710f20054012864900363ff40d4800b1f6a06dc8248119039607348488043087e148c04780190f7a02742ef85e30286422c2c190951a66044c361925d099a00cca3740498086423424481411885009600a81a900163ed40e6909100863a3401280fd01fe3ccc84292f12e010096025908f00264234b4e88750f9e00540d4800b1f6a072c0e681b72122010c00d8ffd00320094aa78f330f7a5c0402484e909d602e484583251dde0882024c0430032006c7fe804b211e004c846969d10ea1f3caa78f33002a06a40058fb523be220c4368879036e412408c909103c6148c047963d0a86424c03b8143212900560098043211a012c847801b1ffa0064024909100b244647998c43007a03f400a405980924244009804303c64234025908f004a3a34324805900f23ed407c84ef2f6e12240a040799f960c4428692f280b30124848804b211e42342918f3318860162024c0430092194432a909300f2078c025908f00363ff400c8025040605dc0b8932126f24c4c093904926ea179c363407980921944012804303c6405c10140498026010c025908f211a10fc00d8ffd0032009488c8f33007a065424d8fb52d3a27cc8d0887110ce422c44897790b0e13a42f094f50209004e02181e3004a012410280490b32010c0f18e8d02ee0e4c00940598096423c00d8ffd003200f407e807f00f2422c3e788870a8213a4277913d1f69) (q (ReplayFast.packedGroup 6 0x1cec3c486d685df07a40a98345001a062c2b7941c83d3062c02f805d00ae46ac0f492b30c2e331c28b84d30abd07a60c5805f05de062c02e814d04d1062e0c5823703d10be636c94150db907a60c5856f103e054c1a08253029e07a426c4253803a4d7c05689592a46318455c8cbc8317270c0a9834506860d0439d935f0ade062c7f9803705f2094c42b86d70dba0a8408582fb0c324bfc6308639261a0b2c17e8303039210cc1c2828486075214b04954085fb0d141a084dd2c12466a17dc9c305f6081a0f4c7670ade0dd40f442fba6be062c17d410ba796042c04242fb9fe6260a129c15306864d7c0c58ff304a50a1e1438b988317054c39d97fb03150be6231937c8317054c1a1825302a60d0c1a289c30e760be417e82fb10ae1b5c3ca93790ef6062c10342fda6be15bc30c974303a2215c16786dc85f715bc7f242f98ade0be40f6960885f3054c1a28341270a466a0a9c1530ade270cae3922f040d0bd6aa5803682a7412c333866505ea4d7c0a982f9006e289caa542f98ade017c02e814d2cd60bbc13441538ece003417a832526be15bc3a194390afe05340a942f58ade051c168858f0ef60bd41ff818a85eb051c16882f082a750e43658859080e054a178d181040d0bbe977877b265d0b4600681570b1a23e2166d29505bd08e62518763059a05948ad8f6704710b3639e8938802708cc3af8eff00261c24812404980924962164ce510f0907260f381c8858f439c3fc93e70b210a6e0f3975a852f0674104c56f041257b2145c6eb0dde329211cd3211fd616b2104c57b0066007c2c9419d855a055a08bd55307d9037e62686e91895034e06f811722760f743be92ff040e1e0c1bf90cb01a62dd43a18b21297e293c528865101aa06740f78f5881bf034c590811707ba1df497f82070f06432c06980df16ea1d0c5278a510222043c90c877d25fe1d0c3be878306fe1b2c00c91270eaa137c88a805f02a6581c13c85d0822f0f743be92ff040e1e0c06980df0e86403c9c291930ede1cd439e87731642293c06a8117184611b447b827904da52e208bc3dd0f064d7c3be92ff01a6081c8078b210d761d0c527811101e61dbc39a877301be4d9c9e782ef07ae15d4b5887390dae1b743ca82a5048640f455a820913e22e7c08b82391e3a126c81c4239895a34d208bc21105ea076c06591f9237e1f1408b82391856469c61342399ec2301c7b44117955646d2069c28b01be045c83283dd0efa4bfc103864916ea432c9af82b704861b04007823922460b4452880d3058d08e61ee877d25fe081c3c1837f0ca24d9c11c8fa50fc608845a9428b81be045c83283dd0efa4bfc865885305165f8c4cb428b8efa4bfc1ee820700320f5c3c1837f056e053ca4082872f061bac6f5912b0c0e594a143cb25187a35945708cba847305ec0588cc6822f08e4145811707ba037c3be92ff040e19245ba90cb0f060dfc9af82b704862dbc14b876101a643ac11082cd05920a1a14bc0df0efa4bfc1ee8b752196081c1eb82970da63c843cc865114c622fa069c6c30e661d8436c90c104421e443c7800f218e42e485490d1206201ac178808d0a52077c2d286251142228c8f280d3053603cc87a87e4852f1df497f878306fe2b9c1ee8207012e037c5ba90cb05a60a5c17c81e5279e2f8c45f42f98efa1d0c3cc86cf2c0e403a11cc117012e037c3be92ff07ba2dd486582070e6a15cc2ba8239052e0b4e52a9058852f025c5c982c714a108e62b896210e6a025c15286d311ee1e642368a6304710a2e08b907f01bd045e1ee877d25fe081c06f811705160a5c360825504750a5e1ee80df0da60b4c164828504421b043b2829685a71e0c0848bcb04de1cd414b86c0822f0a2c08b93cb05020b7208bc2d305160f7408b82dd0efa4bfc08187831582081a08bc27f022d0b4e3be92ff07ba081c3c1865126ce0794182428b87ba1df497f820707ae1e0c1bf97e3046e09e408b8ff5220e05ea08bcb4d0485037e08b877d25fe0f7410387830516403c2b9857501be2b0406a8ad881bf0f74103877d0f0619449b380df15b10a2e08b877d25fe0f745ba82070f060dfc02e817b051619443f1936703ca0c0c3be92ff0f060f749b3837f00ba054c01582d31f9a0c143c1877d1f9a3e9452b822117d90a2e3be878306fe4bfc08b83dd21960a2c36584e724d2081c89189a885171df497f83dd0032081a08bc77d25fe0f745ba90cb040e0f5c3c1837f05f2045c4788f970c5e29ec52882dd270a0ad4018912c822f045c3be92ff07ba081c3c1837f02f6464caf189a8822f0bec3be92ff07ba081c3c181170ca24d9c0f2830305fa0c0c3be92ff0f060f749b3828b01be3f34182ca570d810a2e3be92ff0f060f749b387e30516037c7e68fa504410bf63be92ff0f060f749b380df0fc60f5c1bf93c7158e0b74132971308da41e439a900f02a600c417e430395aa26a217ecfa514ae0bf208bc2fb0efa4bfc1ee8c73029e045cacc8d7c85873fb477d8f26822f0f743be92ff05860bec1eb90cb16ea0be4103933718e61e0c08b8ac10eaa043c16e92990609045e3be92ff029e0f5c3c1837f26be52046a48303022e37a2181cccb0b8e2bea08bc18906060c4408b813318b50c46793905f092e4172181d65318b50b0e10387830efa0b0a17dc77d25fe0f7410383030206) (ReplayFast.packedGroup 6 0x19b446888d9108e232443084171972159c8b98d62819f00a43d440a59cb6393c38a8e5e81470a8c62a40679f9e2892031c02b00464d7c3a18991019e018c00d812f0c325a4c05280672642028c550825301660b2c3ec80e505f1028e033812f1322033cb49954b0e86008c031801b0ebe00342b7814d028e028c17a8859054a2b5a033d35f025e264406796932a961d0c011806300361d7c2b78ae52dc203c40a382f510b2210c03340f18c32264407840a5a6be04bc4c88619019e5a4caa587430046018c00d856f014a042c57296e1018200dc0a380f1a39e5214078410b819e04bcb4987430046018c00d8991001a4d7c2b7812702165d0a093c14d028e028c0b482f48217029409780cf0e86008c031875f001a00ac12992d2814b04bc4c880cf2d26552c3a1802300c6006c3af856f08f24da410e8c7880931d0c067935f2286509c00983290092029499140498e86008c0678063003608cc015935f0f4a599cad684df20ca00348a1942700260ca40a089910ebe01242ab82df1f96090c969895e8037003400d40498256033c9af87432286509c00987a52b5a599c060823300c605044c8875f0056008c26f8037009215bc3a1879530fa049c0784049a0ca0ca400686d704864b4c02482e30216041c4af40498652450c02484250f4a0ec42f9404984ee0122095c0cf26be00343a19143284e1e94ad6823300c626443af802b0046410cbab879b0aae1c241908c97053629441718279046e090c96984a080c7033c9af80630f4a5a4c30f4063819e0a9c4c8875f0056008c9af856f0e86018c30b95ad1c5602ac4b4821d2a422bfc4b18c790f1a05b47c74063819e0a9c9af816725fe018c9b883cd0e765b5a031c0cf02ce45cc060802b1322155c0a083ef001e1b0401182212a964bfc00682b72642064c0b7873b02562aa49a9829d08ba110c3c480a700c505be0b380cf1322552c2b7874315ea53420b6c2a7291a4dc41e68349081a05c20b3c7430ebe15bc0678241043a059c30596e1151a4c7a0b3c0cf054e00ac9af856f00ee1dec2c8858f18fa549c39d8443053901de153875f26be2b2c4db84d5081a1e5414f807717c905063d092ff025f008c0158140819f00ac01180cf0f4204bc30c81418ebe003414b412fa6be56b40158dca819f008c54d817526be319a015c0230e864acc097846b0282586c06780310056049c2df89a882830504011816702da1b6c0b7416d82ce2a940a092b313ce05b41e54169a42a0b8a0b3c9912566008c9af856f0e8605a40be814b02ea1864ae3954b02ce051c3c295f701821e2431e817101e105f60a0816fa56613620b4c141001a4acc011856f09b205240b4816f19422d2c6f88c9d1bda0cc43538839026204ccae38bb482df1bac9f84169a29e31ec58e8f6b026204ccae38b9482932e2c0df41418f4222ea097d5a305e200349be856f025e0174a0e811d28ae568c9af92ef028250e48aa80232a8e46049c692b30e861d7c50a817d2b3a28440a4816905aa13640b6c5db2f7d05a6a2b813102d213647b5828a82d3515c09882870db63dac63d4149ab3a515c0b494b100de3f3c0a48c3c82d309dc13c84c0829304a42ed8c5482830c94ad182f0825f4bbc3bd88bb2566568c13440c1806a019e33380668163025417c4067854a0be2017d33f05c5008e0338053004615bc30c95210e861d9c017821d02a602c41b1904b067a365a029c0b1004600bc0a987670ade1d0c029836305e1014e0588053004600bc0a987670ade1d0c82583631ac2008c0a9935f0ade1654a59877b025d02c6011823704aa15bc01787430ece008c10e814102d200ac0b780c101621d0c3b3802f02da0e6430b8af1083e0bc2060c02f20961d0c3b380230ade08740a0935f02d209540b683990c2e2bc40b7802b02a616540a480c103164c7c8539436831707ac9af9535034905be015862a82d34d7c0a095ad0c2e00bc4a398070cae258a097c39f064a30441fa40238046019e0a9947e8047008c0b48067138604bc30c8206825f15bc033859081831d9c0b6812f01820e62011c99d0d82008c2b780672541008e9af8067138615bc3a1816f2e86090c0119595176d05be01781530ece1d0c486904a804700bc0a987670e86412c486802f2096019c0a9876726be15bc3a197430942042c011816e80cf019cb6240b1a09640b41684067a6be3fcc01787670ade1d0c0b6806700be48b42398037281a205c1684067ab4626740a9938d00ce02c430b95e280cf05b4033416f8cd208d401084528163053c6be402f82a60d041a1802f02824d7c2b780b1103e017481b414182a626a2017d35f0e8600bc9ca8141005e4bfc1034141930a0504aa58153284e038c070833926f215bc836870f13be5a4c8a84141a6be50ec017c56f005e194c7f2402fa6be00bc58a9439086a552a017c7430ef6450c017834102a64d7c103814103b207140c580eb02de079494a825d071d07663bd8207005e0d040a9935f0ade3ddc18181d9149a062e1058f7301b60b320a0c77b0686081c1a081530ece4d7c2b78743028100be1a283430866552c0178036828340dc55888a702820c0a017c343005e10cc3bd820702ce1d9c0c584651e0d062e3bd92ee82a715bc006815306860d140c581e905de215ca0e42ef82a6062c9af856f0e860bbc2c687851fca))))) (q (q (q (ReplayFast.packedGroup 6 0x24b203ac1670f42006c00180870116023c0468075101a203c4049169117245c48f880a9268a17b42f780330c3a1c8c2b490b5277628d44eb86f5018a01dc3668a428153059c006801b000624fc4cd8a39216a04ec4f0917907ae26ec1d18f8c80eb003400d80030116022403a893f133606c451c40758006022c04481af001a249c49b88e500ea04dc495816d0b7a24b42c4893c809f263485a89ce803702a400d8167000605a400680190f42249c4c4898d18aa0f5c9a39667102200cc42f9359009d02a600d816702d2022c04480a9017a1e8406189cf07ae599c4fa81b102764baa061c0a902ce1e8405e801b0e8205a49a3880d102245a442f91792a0228ec20e84190262089c18783e9297e4e144eb83d726ca49dc17140bd8036059c3a080190f42030c66889bd07ae02f49b240c382ce1e8400d87410186182c0a0936513ba170c10740c38036030c4eb85cf11e5030e0b387a10e820f5c9b2860d017a004600889b28153006c0b38003125a1e841eb9667015102f6a9b85f529c502a60018019128224dc2e788e48037000c00d800d124e05b40548937026e2392054c0030036003405e89268037006c054800d0032315405ec69d02d902a600d808b0112003400c8c5529aa5eaa00dc08b011a4d1c40491f1216a0ee41f4801a809f003405e85b7133100ce00689928037059c00680bd1332170c09440118dde2702001c16702d205bc01980ef0f42000c52e81611472173c483400380661e84006801b00062e340b0804f0f4202a42e78010815326f462a81612f56242c03ac08b011e4d1444c95a6809f259c3798a1e802323ac5c686f311f9000e00d8033181e070400183c500221b4c86e4011811e022414b81b70007022c04780a900ea00cc1a0875b01de0f643a0800303a2186cb028a10800708cc3a0803306821d6c5d081eb01de006c60781c10daa54742c082ab010e00dc02780af12760e8c2cc80110006022c79190530186415a119c03307b227620f5c0330c3201d49bc8d4080eb00cc07781eb0746022c047808920aa3f440c9807483d7006c0198c0f03820aac1a0875b01de1d04043808b01122e8436a9607006e015c1d188b31f410706502803281df00cc00d8c0f028a031e06389610dd625fa063c6ed0de628aa054c3a320a900ce00d80870eaa1e84019955d01de02a4a5f93bb273607040f58bd5018d07ae20881b883831b4c15841b994a246c20daca07025b1b8450140a98066006c07780a9025a46c2054d55d0f421d543a0808b0112436c15886d50da643740f9971f14de5aac2fc80a90c8e3e6c7d394cd22ba3e8a077c0330f421d5400d874101de0ac436993bb21ba222cb8f40ef806603bcaae87a10eaa1d040da85fd03da4ee4508861b03721e120ddc6e912ed06d6044808d297e4e6c0f5841307463ef2019c01b006604b63d08741260d03be3d087410382070c3c240338f421d543a0808f011202347e18f81056200cca5f90dd0bf643847b240338112023c0468fc31f020a5c9d2401b8e82023c044808d046609740dd801b00663f0c7c094bf27764e6c6db81b5006204b4c3e82b48067557400d825d04661d0401991b10eaa2e44a5f81b5142100ce00d81bb04ba528c9dd401b83760974119808b0112023400d81ed03e63e047ce94a321b9006e12e8755037608cc3a0808b011202345c880ef0a6a55fcb66864700662e8400d84dd1f3a3e84a51837121b903be3aa87411f024ee42fd873f01de191c0a0800d04d229c451f85cf122103be044808f011a3f0c077853918823f8c7ec8a7d264a19ec7dc8fe104da3f420ddcb8d04ba08cc3a081bb0eaa5574aaf8a11054e0a1c1e191b0850f021cae482a7205246c429b8286837708cc7c083e50e821e840dd8784852f0e8c7e8428783264cfa12ec3e50e821e84a28423387ca1d043d0945104661e8400680b304ba4bfc134c28704d21bbc51142698116023c1349344850f1bbc50f426984d21bbc4c74269913a213485a86ef13a5097611987a1001a022c04789e514be267c85a884b25fe226c9a28a3e8467021c11983e5015a029c12980b31351094e9b882a706920f3420680be848300344c642338f4208ca11ac6ef0dd228aa119c1c307ca4a4a0b7d66102d200340b786b90466021c30a86511f9908ceae683d914fa18543d387410116022404686592c5a07f498381b91f3a428c86d8fa7043b3e6c3418fa282df05bc09741e9876e261a0b7c16f2b9907660f4897683171bb40bec6f1151105be1ec81d907b2022c046817d02de0f6430a869126f105f61ec818b0c2a05f4119821d13ba171c4e84233810e022c047896d12ae42d40b6884b0262226c9c2900f12e21cd49ae861d20f10876045808d281608ac0f4c6ed151107660ec812f825e25320ecc18b026e05b44ab86ed13d9069637089e8831723ac376891a82fb022c046816f92ce275ca05822b147d05b69b990b482d3515c0b3ca8f0dd22a9a097c6ed134503c607282430bae03c2095c7390aea15c42b980c11552075c01b412780525efc2e686ef00521ba46a840e58dde049c07280291aaa172458d41278dde039401485c10bb62c62085c57d0542029c3208a2881e300a4bdd40e58dde2fe401480cf00561da4bb3914f0db600a400686e91aa233ac1d28a3306621d34374802902960f948f6876b044e) (q (ReplayFast.packedGroup 6 0x42d40b640c7931254044d64079908e4634045808d0e420eec1a8898880e3000c0788140806700340198071025d00ce03c80710066000c0068afd18aa018c2e08998816b01d4045808f00c6010c4cc8ced133501e6006884702d201c4096800280e301c41a68847026e01c442390b50dd227b2038c071028a031a038c14500060d34019918d00ea02240468071044e540403c846d08ce1be45f5815d214e044c7e282791f7901e6019918d00e2089c1aa813106a21c9c0a289ff00f101c6019861700ea05148c6807108da461405a84d700f3225c045808f00f102d630b918d08da461444b808b011e331c02b89ff00f303bc37885ef12e101c60198071010e00cc0018617028a211c85a8897115601d4361808b011e02240aa87250e4e0cc403c82ab11ee02d487f815d089e119c0898249023e00141a786771f5a3e644bb8a5f0da60f1437685f11f6214b47d5411f8c2e021c03a8079055643fc045808f1c0a140c7fc834f208902d603c91c3010e01d41558037023e1d0c027841500061da404580891f023e8436986d504423e9c6ca960714fa0df410e407986621c940438139030a02d48d8811f006e01e40ae418580ea021c045808f011a413c36e811f089102d603a808709a6057403c8037028e047c05a919f01b606e20aec185000504e619887250c2e000c043813902ba140c87f8079030b00a44e0415d811e0234837834f200104e6044808d1f520d3c00240798006044c03a8087006204e433382590a2208fc53e86f500f105560a2803300ea021c0aa88f7039a000c01481d882ab00cc8c6835302624a820a2c04f11b221848c68075010e0a9c0a289690cc601d4027822706a20cbc9ac9350828b01d48c6803300060f5c04381450086599c0a782272a460d441979371033e24943c38a3c828b013c001803311b221848c68075028a089c4ca814f0e7a0cbc39d8353099234da0a2d18d112e0d44393823501df022c04785ef14bd00ce423807502aa006c0778a1f0066275c1f58145147d00ce85a8032828b03bc0aa8a1f003623644308a390066225c8c6808b011e061411394b506a103be0aa801b11b2218444b880b00ea000c045808f011202349a281b7037603bc52f800d017a030c0d882a7005224fc08980b31f7e3f1413f8fbc81df089c077800d028903be03a83eb09ae211c8c688ab00060d341a880ef026e00a439295e9022605720ddc08f0116225c9a28847101601d40448a23001a263c85a81b113a6010c49941b7811e022c44b9345108e01d400181b7029e288c02189d3216a00344c741b7811e022c44b9345036a297c0c2800d0179061603a8003009e0d340618185005106d642380750006023c04484d707d6003409b814501de00a4059847902263f8413f8fd0828b000c4cf812d8dd202ea00dc1d9025a076437889610036023c0458897268a25c4423880b00ea022485a81b112ae051449041558dde05540d2c6f312ed05be03a8003029e297c0218169801a04da0aac155001a267a0aaca3f011e022c44b9345108e202c03a8089069a06c452f813700862512096c6f112cd01d603a86e3153a1ba403ad4d31505013e02782270259013e03a8003009e2a2436d800d1346022c046940b10aa27b2096c0750006013c54486db001a268c3b087a5025a021c045839f245e4bec776897f02aa08ac82040758006013c03a816904321b6c3b586a714fa000c48885db0b9217545388a531bde28fa0b4c003009e1d343a48a7d02d205b4006975d18b505b6006898682d3000c3a48a7d0e961d34027816902da26e44d683fb20861c0437089c682db05a4001874914fa013c5dc804f034a000c3a4975d14f905a685a884b113605a4374871f025a013c045808f14be405c30e85f082d342d4425889b00061d3438f812d02cf022c04785ef137504b60b3804f0f3e000c027812d0db6294c2e4891082cf000c027812d0db600344cf8003009e04b436d801913ca29c40b685cd02624e1451f412d8006044c03a804f025a5d743b5874914f904b646082e480eb013c468884700ea04b2077c8471016022c04490b501dd05064e09501133d04de869899e8187225c423808b011e02f409b90b5018504de44b884713ae42d405e412d80061da4544812513da42d417940c3a68a278205ec08b011e02f203ac8d1108e013c00180750db6030c37087a5001a0f740438a83133e42d44f283fb0b8a0a9c4db923b038603f2077c1b11259030e00186db0dda25da05ec993268a266a03ac04f0dd201d2054c1570e865caa03ac8d1108e00344cf90b510aa2792027ca07015200340da80c3139e02f4498800300ea044c4c6804f02da212409d88d313ea1dac011874b13f1030e52c8074817b02f4468884700ea281c006804f14b204b205ec00300ea044c043876b0e9627e4b24802313fa17344fa40758482281c03a80a98dda256a03ac34d1402000c4d8874d02ea281c045808f02961ab43b588d1108e225c027804313f64d142f789f50ad2018c4fc401b801a2532001c18b000625fc0c581bb0007006c0018169040d006e0b387a10eaa003400d87410006021c045808f011201d4308936520f21874054889d0bda24fc4cd89e1216a212c40881ae8153003403a81670f421d0430893650006022c0448813109a02a485a81af124d02a60458089035e) (ReplayFast.packedGroup 6 0x63205bc0670db65322033c0b700ce531ca45406780ce044c121839f218e124c86640b787fe1d8405b87a501d2038461c8a1681d31ebc00682b2816f2a1407c819e80cf090c074875d00ce0ffc80b8b9b0f5e5772033c6db29921b6c0748145029e019c13c88fb11da03e2033c3dd1a7609e411b8c47040202dc4298097287a019a0a2c0e91a76184c0a280d528463bccbed9143225d051607c80e98ed21b02073c0e9001a039c049802d012a0074a17823d029e36c460740e781ce18ec00c800d056606ea074c0e70c760b9430783df01ce190431f81fb01d21e94a179445044a34f43cc40e981ce1ea430783df0c8218fc31d80190f4a05143c2870923de3d9a073c1cb01ce07ec07489730f4a34f477f879d0e6a1db411240e989b62b0c7bc40e78f4a072c0e081c30f36100c07387a90f4a07040e581c30f36100c073814f044e006480b86db001a03a43b483dd2cce1c14bdf85cd145e0b5c8f641c38f4a405c36d80190ebe070c1ee81d88387072c39a81c283b3599c66b41cd851631ea0e5c1c1181e26a43d2860d22862884397872b039618043cd94ad1a7a0ca49d78b092769070e9b787a883830fec54b83d313061b6c00c879f1b4106ee36d8da083731d3c2b241b7853231520dac3d9081506c62da81a597921bb405d418b84aa589cbba4185843206140c58c81030a2e5c172418b830a0b9410c87490e961ba45cb8dc8830b06144c8818b033f5774121418b830a008c481418592fa086404e83b482fb253c4ba416f8e5a5f62001c003244105b6001915682d3000c3d64167800647d20aec003234503761f2861500324f6ca2280dd0e5a1e5c36c81538c6a25aa0a2d35722ed04be6e886ed180102f66ef80878dd2010c0438d910ba62d1a043c6e9010e376402185d9168d021e02189911b6a171c5a340438086021c05e8dea818700ecac54087810e030c6ec85db168d030e097800d14d6030a097c6db1bbd021e2b58087048600346298ddf199e29ac08f80290666044c0978d91028a2ecc2e685bb1bb259246da41458b9a04ec9c3412f801a29ac03182d91b6a17046ec4087823e15ac6ef802914b2021a08fcc050de2377a043c6e31bcd010e077811f0086090c09786e9010d037606d80dd1491021e0a2808714c2003430982d915b5051653087a307ae021c30995ad15b504be3748dd3025e018c2e08dae825f374c2e68d8e810f1bac6ae40438182010c0a2812f245e05540a98227192a500c04c8b450baa2c8c04396931761054e900883d11b21dac0a986fa82ab1a7c69986ad0d4e41fc6ed41538bb61ba45a24145999a04be91786da80870fec9c18043025e5764172412f817a0fec9c1804307ba04bc0a2913f0e6e56ac8a5875d07f61e94387879d2c56563a0a2c12f07f64e0c02183dd0f4a32ac50b953b07f61e943cc85392c964b8c03183fb270648bc11c41418dfe053a09cd5ad013904be1fd9383025e1b6c02181378dc23772097c76106821a92021c3fb0086238a08fc0bd023d02e605c87c324d5047e3748de081df1ba4063c6ed1805030e3d782b2818300343748c50817b566412140b5816a0af415f8e9e816b39cc15d8e7481371614728408f83c6351a046ca6906ba490a045c2d5110a53dc0d086a11865022604490af0e3a433a044c7110e2642b2043c6e91b1d01e6a9d918707a658aa03ad599044101c600c8df2809f174c121404387f60f7c3d285c5054e427481480a7079a07b41124033826202e200dcc3d16f6026c5e6401187fa269a001c0030036234400882190e9229f45cb80748023013c02180030022006c468874d0ed61a9c53e86ad006601d41f78976809f1bb4021c003003623440218a7d29ca2a22021c03300ea0fbc0be897e806700cc4f68003006626b400d88d10e9a1dac35689e48067006c468884100ea000c02780110e9a59943b5823f0d3e00cc006921b13461a9c53e4033811a000c02780110116502c113801b11a21d343b5869f240a0c3c4209665047e10543b48b2880230574008401b801a006c03a807914b201d40388227003601e443e80ef0066000c3b480870112053c02180ad018603043b583ef001e11f416b4089815601d203cc847009e022c03c808903d22622044c07900e2089c077801b108e463403a8003010e42d44eb89ad22f204c409b8029029604acae3407980e2089c077801b0066211c00182190e9601e485a89d700c6277203cc0751326054c4cc40718066000c03c8089017a00448c68071017a023c0019501016a052c4cf40b58036225c05a408f932654044da40898112023c05e918d0006052c0a04089811e02f403a801b054e013c20a80030ed2022404680b304423ef2061c89700061c7c3a68166817b006c52c8074811f00cc001807980f2211c8c6804f0116031a038c071011e022c44b93450b06006c8c68075018602f452c9501137501c608f801900664634001807100f301e410c411f8032006c8c6807514b201c2077c0ef011e022c44b93450036211c03a8003029e05bc377898f144642d402189d281df160c00d8075015606d4061401b81de006c37781a481df0034019884700ea000c077811f129a25fc4bb90b50d5a53944ab876b14fa1d343a5865f12a654ac4b6411f8dda268c1158a8881df062c019918d00062534a8083510436254a063c0c7076e))) (q (ReplayFast.packedGroup 6 0x32746f88bb51bda04ec3538f6a81471da405180b78b9a0b5a051c0a3029632843b588d111b2463442388612ada533c11380b719ae28345179615082e340a051c14b0b9a311204ec033001a02740a78227030a0494468409d802600cc056800d014650b404e84e9030a236443088d1231a202c46781130176369c6d18ba519821d2432d841924022e8c3dd82eb238a158c0d7818303125bac6c840a3830a23448c6803300ee00342e68c5527f6028a056c077015a2c3205fc00d025902de5c28b7c815b01fc42d80770066052cbb38cd6814f0d1cb774033816e00cc03b961502fa024e15383d9014e0b84ae48327046e024c5f2809704a5024e15383d9014e0b8411b95c9064e024c05f40a787b2024405380ad04a602fe0cb8193017d02de06b80770066049c009800d0ed205f45178cd7155a340c3a6976701ce1dac46888d9231a218408585cd016e368c65f80e91a9d042e62a92b92f7d039e3b496f905ae1a9c8c440d780ee5852019c07f00ee1da40198a5906c100ce06b8013030a236443088d1001a00cca1680e702160e34074d18d0dd203a4622410b830a236443088d1231a02ec66080e9a5464802073c0e717ea1bc46d140e78dd25002019c03300ee00342e68c548067035c0c288d1108e463403b800d01ce089c2e68b5f19a200cc05140e7830a23448c685cd036d035e06b80770b9a5efa06ec3e505b6042c17140d7816e35443748d4e816f1bbc3758da280ff027456f4077801a01dc05b83e5019e037403f80d681bb01dc05b800d07ca033c30a817d24621e8c0fb81fd044a037206bd64905c9033e30a95da816f02dc0d187a8816f02dc06780d7013a567a06bcc85016e00a450d40b780ee1ea4607895500ff07f45f4407780fe02dc0c288d1001a01dc04e81b12b4a2014378888917e901fe0d1807e816f01fc30989552462052ca19407f8f5201de13084f300ee01fc52c814f001a0614468918d0e0a089c006920106aa4f5c97b407f80ee0614468918d001a01fc17284f3029e089c62d92010f8101fe03b87a3003200941eb858908120d045988cab0f32062cb9d407780261da40be823b00ee01fc16b85d505a901fe006876901ae052c8f6822700fe053a03bc14b003200343d1817d004a30846418c9516fe16ec0cc8c8b18da068c03b4025804a02dc006870481af02740df4025804a02de0a08116804b045c012875f0b7602dc06b86f10751035e2dd80d6816f045c01285bb002603a405b87a30ec21d7c39580e702ca052c5d48ae91916331409d939e822f045c3aa80250b7a5f5208bc7550ebe4daa074c7550ec205f43ae8c3301d202dc00c875f2a2e00943a3872b022e06340d58f91290204ec0919279261d048e6538dc7024637820d5c7550ec205f4a83418d82fa003463241178ec2045c0bec01302e900960be87550eba009461980b70032364c3b08c890ebe36340068c491b4a196c3a888372a0905f600687550ebe02dc00c802518921d846448d931b4a1d74619865b1b1a1d4441b87a30e5605945d389e32fa9059630a9100804b00940a080b70f461d840a586150e56440450d402582821d8405b87a30e5600346418c4502ca47b41138a1b004a44040a741658eba1d5416b41418ec21d7c01494328273003405d40e78e661cdc07341178eaa35f2074c65b0cba3802073d3510f224d4a05bc75f0eaa57ec05b86e9152502de3af8761024e335a033d7d52f82170c9b54049a8ae004c26c40398d06002a009c03903ea02dc607803901d2186c3d283df0f0a1cac87e806701ce01241fd97f90025012601c80e90c361e941ef87850e5643f405b80670092039c476801383f61e940098225048a2f12074c7a9016f019c02480e9022e02da09ac79b0a721e6208bc7a500725a44033804907be039c0fd8135022e08942f587990f3a563c5a781aa826b1e949a540e980ce012436d80390f4a0fec0fd93e901d224a4b48801319ad03a60248067016f0b940318bda80cf07fc01c404980720f7c917898303fe05f4b49890080730124917806701d204d461c818511a2463405b800d02724acc23386172c8e00e209cc1b115762fc490341358092061446880b7001a053c1138125a31a03e43829201026903e60a78227231a1c149009474809303a405b80670f4a012407c87070e1204e447687a90c26153c09241398db6012407480f90e0e2a94a1989132aa10496b16910481f3012436d91dd01f22a94a1940f98f5201248ee80b711da1b6c074806701ce1e94309854f039e58b49bd8d2b2c761cd48cc943280931b6c6d080670db62f6c02487690f5226bc95981a081d3019c07c80e905ca2f6c092890281d303a43d2876107fe285c07c83fc824b019c01582e481f326a407486132c860b92074c0e907fe049417286330b5a50d407c412581d20ffc0338c0f05ca00ac5ed40e98f4a03a40f38a5681d3303c1ee875d0f4a1e6452b8165016e039c917832528461c2c08189a712ca050205bc0b7024a0f4c3d287a9027226bcad6924e816f0fec1e980e70f4a26dc074875f19561b9c074956b0c860fecbfc864506420f4c3d280e70ebe32ac8128103208602dc0a080671dda26dc0c690f3291a277a0c6d03b04be051635e957281d31e941e983fb136e0b9205bc3fb1a26592c6a3406780ce1b6c05b8243001a2baca94875f0c66) (q (ReplayFast.packedGroup 6 0x12a06bc01501f6025475988a70b36161472740978e524b1a04ac01501f603d471a4027802a0a22008c72d0e561de40088095012e038436e8a16802314c400e8015004e01340088ed31c4e3aec74280fb02224444328855d091213a403d87c70fa6219c9638e4323ae3b8421e84590efe1e043bc87450b0e02660378c2c80231d043608489003a009c0268015134e194421384e901323ac47598e1701ce393c06b8e3501ea47ac906801081cf0604a354099803a009c02680e7013239f2073c01d004e01343a086c1091203ac07d807b0f8e1f4c4d38651084e13a496380ed01ce38f2076c01d004e013404c40eb803a009c02680991c3d01360938e1d009a384204cc9a70ca2109c27487410d821224013801d0132384473d80fb00f61f1c3e988672ef239240088e2f01af03ac8e140118ca2027c0d480108133269c3288427004e007404c80d701cf039c075c65101660042073c6510e861d041b040d789d21d043608489003a00543c0874505c638ec705843b01f601ec3e3886708b6035c37495d681331d0c3a080150f0202641718360804f1d0401384b30d81009e00e80151c4e3aec74280fb007e44444d386510912109c03d84e90a121f1c72187d3258d0076396872b0ef21d14073806101aa009cbfd86f90dba0a84075801d04f2097c395872d0d3203143a08c33025a009cbfd8f8481d7269c3cd4027803a09e412f87410e561cb434c80c5186604b429987430e1e03ac186813b029219fc70f80ed05aa022c72b817f25c2009c7344149803a097c39582790e5a1a643a0813b018a30cc09685330e1e0c3407587431c2603b416a808b01d205fc97080271cc504ee3bc801d01ce097c39582790e5a1a643a080c5186604b4299870f061a1e6c3c0830701b6005475d8eab0ca215742848e4305be0aec1bc412d9dba607a079c5990b0903b634f874101da04fa074ce570cfe392a073c0e701d21302076c72d0e5655d2074c2790039039e00e82790486039c0968e2681cf039c252824281cf007413c8243025a387206ac743088613ec23b401d803a00543c087451c323afc06a8263042e3b24b6c8ec1093a039c33c867b1d9614cc185870f01d25ed46fc82de81d3386400a8eaf01f61cb476186dd059e38dc01d88dd0b3e023c73340e79d7e3b0400a8eaf01f61dfc3c087790e861d1407392d708863b0c5dd94bb0591039e00a8eaf01f63afc27d814128523b0a06ac01d1d7e386400a828d0966090c24d8ec080d30ba4123968c80831cac3bc89f0803b007400a877f0f021de43a187451d5e386476582ed008201a41468ec9042e1c4c25496df056e2874164858703022cca034ce19003a098c00580151d5e03ec765872d0e561d047ef8ec109120bda00ec015003a0a3439587311d5e38640058ec101f60104248843b04865a3435e87c50f8e21ac8e08ec70f2a0e4475e80691bf23a84940820d06d6045473381f102f21664930809a80d3386400a8eaf01f61dfc3978ec3126a16642cf8e672752181488f401d8a661cb43a28263042e0c2c00e90d7059e035436e80690e1d035622784c12e350076185821704c6005400e80d520e63abc70c8ec91c6e3a8415d82e70e32518206ac0150e621e043bc8743056e0b7c6fc8827006619e4ae28ec9203203cc227801501d23abc70c8e37265201043e387cd0fa622d405086eb0d6d007600e825b00d319e476480151d5e38647608ec30082452200ec44f0efe14543a082551d9238dc76184f1229d005600e80e70d3e0054396872b0e82035200ec01d00d1039e00e80e680d3099c1328e18803b04ec13f8ec1027609fc00a8243092e3b1400a813b003a5f9c076806882833afc2848e3681db0074076413b802a090c09d849b1db504ee00a84b1048504b625884a71da5049e020803f1cf503a6074842d1c3d03a6247849d1c39039e0938e2704fa3b22071c2430efe1d0c7728e2709163b4c2378389165601545bc40d58d32003a00ec0150e861dfc23a88f501c600543a1877f08ea29fc06a82430f023fcc2ad827504e65f9200ac78101ce29fc00a801d01d23fca00ec01501ce025439680970dba1e04398909f012200740168745047a3a8471b8e77057a2a7c370897a802b039c04a872d012e1b743c08731213e29fc04884890e82099413e827f04e23a6c7138eab1c863a147f98295057a00544bc836917f1043e66b8a9281cf043c396872b0ef21d043a1803305a6039c238835b1535049e13f82811c31049601997d481db1cac3bc80ed05a5048e3a08a9a822f031436f410b84565ec2074c2751d91039e395877905fe0c043cc40d78e865852062c743006502eebf282428173384c70f86831c5102de76284971d8102b609880b8813b3e942bb8b0f04ae077203fc6e900ef027403f80331b4a566403b409d813a00cc6d287a11176090c1028b2c813b5eac59685c31b0901fe01995e51b4901de0198da51482009403b8633018a1f9cb8985ad023205c203bc243165a171c6c2403380fe01dc019809d14b25852051c0b7037d00ce01980ad00ee003405d801300ee00cc0a580ad1942027400680a3145e039c2e68d031b4631145d191ed0626089c0558bf2816f276c61440a3801a00cc056814b0ed205240a7822702961da405b91ed039902760098033015a01dc006809d014602ee0a58c552f56) (ReplayFast.packedGroup 6 0x1c747738ec500221a7c76b849d048612fc00a932d0f02097c02d803f260a4ccc3e38edf0fa614dc22197b51c820b8c963925509d206a4516801d2a71002600d867900220114244807d04be01b400a932d0cf222c445b886b0f9e01ec982800900b6230c73e407d8cf2006c008804509123b1403e88b1116e21ac3e78ec128820024461407d891219e43a180330d6d01b635b86b50e8a318a02dce8104be3b12022c243093a12bc76b401b8022388c00d8243092a387a013d7b52e2e388200dc69f09860046008869f01d6006c260401d829e035200dc011004e011453f801500fa006c02d91b9003a025c4d380d71d71007600a8781003a025492282db00221a7c0758101020e1d0c02d801b00fa009c0228a7f0e5a1cac3a080fb016a00fc03681c501923b64925808f0a9a1a4c04540c98a62038205ac0fb1cfa01b401e81c51c91025602d91b9003601f400e801101d6025404b80b51cfa38bc01d806c816b025400a878105c61d0c7d984890e821d1401f968d0f8e1f4c0368e3d057e49540d4981b029e2c4c72b406d89121d048a488dd0cf2480c2de806c812f00740088027008a03ac244869f002a3acc73a803f11ba4ccc2cf86791cca275412d405b803601f400e801101d6009c022848914fe1a7c00a87410e8613a42a785490a120d5c04a81d300b63acc73a803f11ba4ccc2cc95fb0d42043a02dc09500b639f471785230076000c46e82ed05d6166c7438e790f2a3a0a02dc03f2d1a1f143e388630fa64b1c71e91490a4610fc33c867b099a59cc722401b80fa03ac244801d002a006c27484fb0a1239fc75a80971c7d006e03e801d002203ac0138045091229fc34f80150e86006c08381012f6a016c76a8e7f1d6a11dc01f968d08721f1443580c91dc614cc070401b8e863ecc03e801d002203ac0138045091200543c087410e8a0b8c05a981b029e033cb8880cd1cea38d47278a130036042c58940cd803a053c00a878105c61d043a18745019a004400e814f004e03ac244869f002a0a3c06a924d1cc10356361869f0e561d043a1874500960afc5898c1728863932067c0150f020b8c3a087430e8a39fc75a8e3f1cb20afc58940b5812a00540d480b51cfe3ad471f9305241a495205ac77f0f02033c06a407d803a004401380450efe1e0403e8e212f6a13ec06a80b5019f3474abb40458d3e1cb4395830b0d26011203ec07d002203ac07a8a7f0d3e033c083810101c329242ae40cf80fa03ac70f801d1c22005470b84890f021d043a182e31c160afc05a81a924aa1f548ef969d0b3257ba05ace11002a385c70582bf0f020b8c3a18fb30e821d14c0d814f1626383203ec0eb1c3e10fc29180f5003a384400a8e17004e122400884e90a12382c96387d50fa2477c43193ab2e2e133471486790d860c2c387406b9c2219cc70e404d802a02d471a8e2f057238ca022c24b04a20102013c0110d3e0074013401180221cb429780eb0a661b5c2a489a8802303b407584890022007406780e10966013408a812300fa00543c082db10d646fc093806b0e821d0c07d968d2f9a01143e68e911d1220cc80991c100960ae40c885991d321b0c6eb865105ca302a093ce7121c639ca035ceb31d163ac421d806a822b0074075801101da033c07084b3009a048c08a807d8f8a1224b46807c822b12cc244886b024e04547518ea5238210ec75484810a561e547564127891239f473d843b23821204741852b0f2a3a1a08ac86b104a019424480150426049c7598eb10876404c0b485990b3e0454732838728a5049e244872b0e821cbc07d804b05ce08a415c807b0d860ebc3e68833062e10544e586bd0b620b9461940e18912005475d8e8509823b6c07d803f00f61f1443597171dc25c44070812382222a1a067c0eb019e007433c8011098200541bb82891e720c2401691b903ca0d5a067c7410e86049c251801d002203ac2598679019e1cb4395872f0b3216c42c280c50276324c091821f0db104ee00a82852426395c7248e551c96472472f4127803a004407584b3019e155409381f314de1cb436c80150f025e3a093c72b0ef21e5a067c77f0e561e043a087430e8a1cbc3ca80330b56049c2a79079019e252c52541278e821d0c25140ed80221cac3a087430e5e387c0768795006638942d5859b14b63e12076ce2701da039c05c40f59c3e1cb439587310e821cbc29785330a62152471086d71c4a16ac69482e50b36356a076c0eb1c4e1d043a186bd006630ca075c01d048603ac7b78e11002a385c12187810e821d0c237850905c603b470540eb803a090c07a80ea81ef389c073c26d1c31011600a8eb32f9a3a4a008c011003a011407386bd1d09039e022801101ce1af471340e7808a004407386bd1db5039e01f8011008a122433c80150e5a1cac07b84b31d763b3c34c950f01f60bac185807b01ce04443e28ee910d6189cb8b8ee081ef00449f1804481cf077c073407d891200543a2807b00fa02540c0806f1c9d01ae1089410808b007412180eb0486007400a874301ea385c70d8e1f05d601ac2468e1d08de13ec28484e91c42382c291804501ee0afc8ac81df2222389207ac243002a1e043a08743094e126c7688eb308de14241718e3d01db0afc0cd40eb9c22126c73e40118e561de4008879a81c3038475540e7893614a400140e18d86)))) (q (q (ReplayFast.packedGroup 6 0xadc0038e8f05d60c6c41891f723d601ec01e803a800f1d14174831b106247dc8fc930523d601ec003803d007e39247298bcf06d649747234041802a4cb43bf87810ef20c7441891f723f24c148f5807b000e00f401d95b1007e392413c80e9185900fe3a1874502ae49840e28e2d019638e201dc7430e8a38c40208e4a802f00540088001265a0074121801b0006005c14486bd008a00ec03d958b2dbe1f3c74b80d105da0b9c44385431d3a3a246fc84ed1d2900ee3a2803d007600fc724806f1c5d01160628044802f009c001874304f2005c74d8059056e49ec04681132efa392a02cc02704f2000c00b8e9b00220054000932d003a1d0c3a2927b02265df4725815703520714718804780764f148f54017804e00540088001265a007400d82e9002e0c6441891f723f2016436840458e8218c2013c0150002007400d8003050a002c3a08745037e1dfc3c087790e86009c164803d2b161bc45c08b58804f1d0c3a2805d02b2055c5e781c5056e030c71b40018022388c0008e1d004e011470687430e8a055c0d48e1f008e0714705405986d249ea022c027000238743a087430b0e00cc6d640278036004438d8e2280030044711801b00021c7402c8e268003006c0138061008a382c02d80031c260ba40088e2301fe00743a18319106a221c0328231000213a42778fb31fce3882000c781002a011400e80111c46006c07f80271c16018402d80031c260ba418c882f0fa620d4443806505be5aa4050923f0a3600047148e210cf237e2032c7410e8a1d0cb6e8bf5183a13a42e6854680b70adc15d8beb1c29011601397c7008a004471197b51c42006c0018e1305d203fc00e871d063220c48ef8e1f0cfe5c5a02cd7c5004d0116bda802700c21d1415b86f92f8a0044711801b0e82389c38e8d330d0d009e00891a90036000c00e87410e86387c01380b9008a016c2cc859f00b22f7c707831303c60544580405b84861d142c2806f1c19016600a87810e821d0c2cc859f0b3657bc7078e250206078c025d0a305b5011600a80031c22384c00d872b0f021d043a1872f05c6382c15f881b2bde2ff42cc83691ee2605a013c01d0006387c7098e110422006cbe58b3f1046382c43a8026803b004400e8e230926387a00ec011095a126c76b401b8022005475b8e17265a006c3a187410249006e00d87c70fa6005400e81811c9d007600a87430e8a52ec0ab81a9003a38d401d9291013e3ac4274928e803b1d0c3a28040803700543a1874502d63ac4256930523d601ec73a8e35007a393c757808d2976055c059928e8013000c00880151c463a5c75b8e81265a0f04be640038012004400a87410e8a000c75b801b1dca0164062801d00b6011411582b91c063a9c18990eb073e3432022c015002200243a0800300363b9400e825f0f021d0c3a2804505c60b6c87581431cb601060e28156803b00440018ec4803709b476240038006005e15b8741022d000e020826d003a00540088017265a00243c08003082a0e7c87582db008a3aec7428eab007e0b9cbe8883123ee5f9403d4003808209b400e8015002e00243c087410e861d1400d90eb06ee0dec00180c5008a050c171806b00960194724406b802a1d0c7278065838a3dd2025c7410e3a19c47014003802a004499680651d763a147678e6d007e0bac0ed816d1dd637e405d8ee10912146c001401b808209b400e8015002200243c082db008a5f94020826d002a00243c0801d05b6011475d8eab05ce005c742803f00224cb43958779260a012c3e286c32dbe209438a801b1dd609441bb973a808b1d040628c168037005439587791d763a1475593ad003608a43618eeb075e0c2c8a288da8083005400e8009002e0044996828f018a1d043608e77002a3abc2448041002a1c6c7574041a60a1f3c443803f0e821d140df8e0304565b7c06886ef0a85007600b80090022005412f801d1d5e097c1318ec9018a2e3c10b8015265a1c7403582b7008201141678ebd1c6e0bac41d406b8e82380c3bf87430e8a5b6486b8ebf0a2e115a022c2910e8a1d0402c822707d210249538ce08083097c1318ec90e3a1d040628c3324061d1402c8251042e089c75082e700820fa46498e670e82380c32d83690efe1e04a9a8ce1240247cc41b818303aa046c8b881b91ba2059c6b8851b0a3e17a402140419d421cb439587310f021de43a083c92c7e3af467083b31cde285c3cd81a70bfa1b7200ec2170012010200bc01704be386200bc00901ce389c0628741002a385c0088e230e3a380c551874500b203fc3c0828f1c2201acaeb822b05c60b6cbda90eb1c420ddc1bd851b1c36383c17581db02b9002600480f70022022c00a8011002e007400486790f023b9476d97e500da3b2412f8044803700fc38a82ed05825b7a00bc015002201f4996824f003a002433c874501163b9476d950f2fca01b428e96d926623a1401f968d0f8a1f1c43588152e2e3b84bda801b1d56005c02586e3045d022e35e826d016e090a03ec00901ed01b6bf28394808b0b8c74297b5007e5a34770923d244900760048011002a3aec75b8e171d66125c35e82428013007400a800904be3aba00ec01d002a002470b80111d6e12bc34f86791cea46b43e6828f116a01b200ec0150012004438b8eb680371b4c2b640098cf2004400d80090e26) (q (ReplayFast.packedGroup 6 0xacc2308c2f040d005eb448a9a802b00cc000801501e2052c3d1899102ca00a437886ef1f2617245f34015a992090c019899115d500460009162801f176412140078002001c3d080870a4e00440078c0302ca4bfc03b85cf1ba5003e37680bc800f001c944800f000f005c08f800d002e314c0038d01292e377c008801b030a29644688ccf231a0ccc1a88227002a1bbc6b1401ba92e005c6ef80290ad5005e3748017001a001c0088cff18a2006c66680ef002a14f200dc0110126031a00bd49702aa089c060949723da1ba464a818511a246349008ccd14b2031a00ac0ad0589004600a86e900222d1a00acb450023010c2ee94970022005400b89c30035005e00887a7001a005c00dc0870b8e36ba00bc759265e067200ac5d3010e363a008c0bd002a1ba40088042802b1bf46ec40118bb22d12007c6e9026d002e01182e4801300047c440078026525a001c00706d2052c00193bc800f0da4001814b000e33dc2e48b04800f0da40a58003000e50b42ea8b04800f342c30b92b304861acc007800d1851000e1b4814b0e9a1da4001800d0066001c30b80090ed62364430800b00c6028c007d7591ed5002e1b4814b001a002c62585c90251002e1b4814b02ea000c003800923da089c0058dc51356331405594468017001c001800900663dac0988850801300cc33c836902961a9c35582432566474c6d5400780661ea4031814f044e0da400680030296001c8f68704800f1a9ca3c400380061a7c1b4817520fe0da40a580330ed237ec0078ab3256651a2001c369029605d400191ed044e053c00389ab19aa02ac606400786d205d48f68227029e3dac098874d02961dac4688897108e00cca78924720ca185c14884c721da001c66693791576331411d90e919a1001e3808f9f1869000e1b4800d029631640ba87010cbe000c62a85c10bae312cbb18242800705d411d81a480031cbc3a187410ef21e04395877f0002000c00380090972543c00580070002002425c80032a1e00543a0874317be2cbc096826b1d963abc3898ec88013001c00080090e8600441e384bb0002001c001872b0e821d0c39782830d7a09bc7658ec10b62006a008c001000e000c3a087430022166400b82830d7a09bc7658ec1003700e45974017800e002425d40118002001c0048489000600543bf87810ef2161404d8e5f1caa029413b826b050639247259583185900260008007096e000ca87877f0e561e043bc87410e861cbc004800b8b3216c42c283c71cbe395c616979d001500260008007096e000ca878015096a1d043a18bdf165e04b413580891d91001e00080110fc6002400180010e5a1cac3a080070036005c007401b84863b4c2468eda802f09ac34a40118006090c3a080072a1e003c76d84931dc900260048ec500061cac3bc91110f2d00260048242801719ec619400780060004395874104de05ba001c001000609dc00885850b32005c00580c50006000400a87810e821d0c3a297d5157a128c2de8c491b4a0a0c0418e85000e08ac0fb804b02bd005e008869f00061cb43958741002e1a6409f401784d60002008c00300020a0c0058001002a1e043a087430e8a005c171801102ae020c00d84a32bde07dc0268d4721465aea00dc00b00021dfc3c087450e86020c001826b2df6047401881572bb652ec028801505c61cac3988741067e5e9c4d090a30732013493d81ff157d004600a8781002e0b8c00580c5000600043bf872d0ef21d043a18c2d002257bc1358145182d005e005877f0f021de43a280990002000c135800b018a1cb439587410e8a1a64619806f01d1004600a8e491c9e0afc002400b84860314001800100e600543bf87810e821d0c3a2810904ee44ec0428b9d2796008402a828305c6002c0af8abd009a1ef418382af0da6078428a87031a3e114400780e31da1002e00a878105c61dfc3bc8741185a39247278e55000a19cc15f8c12800f3ba476d859b0b09000e00180010e561d043a187450e5e128c2cc85b101360474b7d4003800e090c0018ec50013124c760400780063b1400a8eaf00021dfc3c087790e821d0c3a280071d9212dc760962d0cb23afc08490a31d420314bea8a951c6e01bc13d82c91cee0b6c15c815e800f005475780031d8a1c7453f80010efe1cac39887810ef21d04b1686590212428c4d081c9086e3af407e830b0722594469987032f39000e000872d0e561d0400184b91d923b04003800b0d3219fcbce8c32800f000400184b91d9229fc00a8eaf0e821d0c18589432f4e1c645ef40038a66000408680151d5e1d04121855b000609ec3608e771d8209bc33c800b167e12340a0400384863b2424c8ec08003005c000801d0036000c00887410e861d140038e970012396c0ab803b03520714740822d1c810026004801b0022000c0038e97002e0054000932d003a1d043a18745007a5e6409f807b1dca1f1413c91bf1d0206541b4822102b610940fa8ecd1fb639ac07981508013004400180071d2e005c000801d0486006c39687410e8619e40a280090076396c01384a28077005499687430e8a055c04681a9038a0adc0238e40804f1d043a18745007a01a41b4822103fe056a003c01b0e36001a00bc0110036001c38d8ec4800f00540088001265a007400d80030e821d140138017082a0e7c21283590082) (ReplayFast.packedGroup 6 0x46cc31f8789267e063c11b80dc8057429c26d8fe7005d006e019802b00360f94513402b801600cc00d802b1b41006e00d8032806f002c0e640358c2600fa014c0170029008652c8014803f15c42b98739016204aa005c6ef0dd200cc010800b0c221e8c01a8029003d002e014800b197203c4005802114b226a2014c1390052002c0a5814f0a320612014c021001600cc03183e5008a0f6a00fccb9001700cc01080290016007c0108237005228c402b82430226061446880bf044e51dc22a844f0d3604c48c69201006e1ba466089ef18dd00de0148a590041007e014802114b2004c02d8b7300ba02fc0198029006e007c0108a310c2e0614468918d240e04c49ee4037817e0d34019805b15ce00a40108a31030a23448c6803708da017490381312e69017610780570bba090a02dc03300420f9440b8ff3054a15da02bc017006500b61ef861b00390086374802d0de20084604402d8066264437486f10835006e00b87a88033006c0068c5f003200b400d4049802e171c121401996b62ef409980190c22012402b8cdb007e343402d81b31825016e1eb803c80af2b8400340498c9201c200cc64900e2001c0248cdb0dbe006426c40499b4a31ac5de401b8dbe2d6c00d8063034100b63d18bc10076279a00cc3d700850016309802c8003015c02d8049224e4864000806100ca5664121827f00720014299806700ba041c1de801880cf2ffc2e38ace800b016c893806100ca00e4acc8243243209fc02480012776019c083855300ba0014567406780b6449c030806500721934acc8243243209fc00080191302019a030c06100cb18cc90c87550f4e57542d6811906bd018602d80390002515c0328553117a153c12186130032018403385c712dd019ea2b875512b90186000926c8033016c12680490eaa0174030809100323f32032c0010f51001600286ef0b8e2f9a030c06100ca019c15c849b20f9019e24d90aa80cb129c030c06500c20ae42468f3e80cb3cb415c8f3c80bb093402e80651e5a0afc77b406580c20afc2468ef880c31234797405d894e126c83e82bf1fad016e8938283243100060008049a43209e489340399eb212f412140018002486413f912680031d54358803905ba0f8c487800120f2006600c863702a5000690c912705060e8c0009599048604447ac40398072184c30a91270d7e0124b8986370fcd0126024934080731ac448780190eaa3f3431b863514a2036c4b58039102e015c89392190d7e0a0c121855b1eb1015e90c83a3000100e635894570eaa1e9c4ae8b108003449c90c945700321d543d3807504fe09e41218b210002048450786350c9e00e45ba8c750826294402b801d0dfe034c23740578f4e515c3aa8b210002283c01c800d0c9e0f9c00e4039a8ae486403a800d0eaa000400c803908de015c0eb87a880731e9ca2b921900ea1d540008121052600645908a0f0c6a07f44b5864f2e1e090c893828304f209fc23c803d300e00e43da81c7125e08945a4900f135e27ac4c54001ab9e0002002c5c717f500065909457243201d412187a7001a1aec893828304f209fc3aa8b752196080c5288111052630c406c87e70c9e00140f7805f006a000405485130daa016c4f5805d0b8e1ba45fd405d8b8e2ffa02dc00d00b900163aa87a728ae486403a800d1642080c088829301b2449c13c8283048630c41368b9f21962dd4528827f0032001c30e864f00b613a401a800500bb04a42bc8b5904562b3a002c061000a01742e395de800b04cc00281ad030e2aaca2f847b1e1101862e380de80b7193c3aa87a728ae486403a800d1642080c088829301b2449c141824321962dd452880192e4611bc16383cb00b6171c5b0405b80b601741618133000a171c5558f0d1ab101762e38bac80b7171cbca40598032001a000c0012539015e00092d280ab000409e405180024502026c0012201012e0008ac8808f00042bf404580024f6a021c0011f2101060008f64807f0004532403d8002498a01dc001220500e60009306806b00049b24031800235da016c001207d009e0009060803b00043c24017ab32005c00e8027256600740334027804e4acc01c401d86e6185c5ee8057003a009e01384670c2e00b40ff83ab2c8e0b62016c03b006200b401a84670c2e00f415287bf102d00f636f8017256603946d0403b802e05f49c78467006200d418f95068063119c30b96470aed009e9c78027006200ec00084670aa2185cb2391750b2a3ddc39c8575007a43fc01f80b3181e06d43c58510807f591ca6581b5055621ca01ec61708ce165439e8f770aa20f6423480af0a92532c0e8819321ea082c15481048077185c23380272c8e4e3c2bb8001029a119c30b964707b200d401d94cb0556088c053403b87b202cc0de80a7181d00c6af58027802e4acc01880270073004c0728003066d00c6000846706e63e442d983d72385006e00d97d4804f00345668a9b271e119c30b92b3004e165439a873d00f2081a013d38f0dbe02ac8aa8214803737cc2e18dc6802f4acc00b82e5002e4acc00d854f16d900862ed89ae8037185c2339647003615445f484670036476c00b968925662fbc6d0401b803600762338617001a05ea00dc467010212f200bc01708ce006cb4486172c8e15dc51886de8037185c2338597001a4acc30b84672c8e))) (q (ReplayFast.packedGroup 5 0xec033964900d5006600186e9110900562cc806d17bd004609a8a368017018c00593790ef622ec008400b8eb2002c15640118eb20824005c0110ef64cbc0054011a6f2002c977805f28ae008c2b7801129d20b44aa58015181e051c02f8767004615bc82d84490062010200ad51d0892303a008d5d50017008c03040078dd2014a002d457000e00140054007800e00140088c39002a184c3d5801d1dea073c100912f0f3a07e4112401580f20016a2b800500c9001e028945700ba1eac0169457000e0e7c00a801b000a1bb400f401580b2515c034800d0c66005402585bd009200da00ac6130f56009c03b807500ae5b8c8bc4007a8ae1eac0ff807d0c2600549a582010ca200d428780810032001c005401980ae006402286ed008d0066b2980330dda00ba00ac07d00f607fca2b8069001a015c1f481f3000a01643198de307fe10043ca817730062f8c0148019002a0d4a014c1bf0096058c01f4015906e20fc8f8801514da01345798016802b0054579802881030034037407da8ae0174028c7ab0c9e014203dd457064a018203cd45700b901de036804680eb01b4017405783fe515c0019457001a1ba402b406380c60182038c02b00e21642039c5cb0485001e26b800680e3182c003406f837e01b6374800280330ccc19880288007000c00c406b800604ba034c0032fa9019e0018a9080cb000c26c406180061b7a02ec00316cd016e0018abc80af000c303405380063742026c0031995012e0018c4e808f000c5e1404580062dc201fc003184900de0018c488067000c5ec402f80063382014c00318e100860018cc2803f000c5e9401b800632b200bc003175d00560018b828027000c5d3400baa0e000e00a8033001a002c00180170052090c009891d15d5004e0018033002e067a001c7a9002a0034005801b003e000c0c280f911a1000e00a80130036000c01b401f803e00cc0318b6c803f0f5c5138032803700cc00b80150052014c1b34015803e006c0178015181d006e005801f006636e400d89cc802b008400d87610029008600f801b002a008439c97fb007e01142a98be8808b007c021801f0e725fec019856f0aea006c00a86190efa58b40b9809c807f00cc00d80210ade5522010c01f0066006c00a801300960084017954b0aed00be1f28042804300cc00d80150096007c0108576805715c40034021801625e43768a8a803f00cc30c801f0f4601343d4401f8066006c00a876113520614468918d002600343d48021003e552ca0c970b0056075c023832f0e0a0d4c0988b168057006c01989a90f52007ca0c970b00260f94aa5801514621864026876d0056) (q (ReplayFast.packedGroup 3 0x1c40018006800b001400a8001003e0084005858f007200ac1ce800680270a0c009402384f2004a004c27f0025001e004800680072c8400140218f42000a00fc7550005007600482068037449c0014019809e003cbd54017ab32000a00ac99d0005004e90c800280231afc0014009a8ae000a003ca0f002249c451b40058c32000c3089457040d00060008003800a000c005800700d200140248064800b00340378019000a00643d18065002600240304013801a006c02d801900b20054012801300ca003400b804d141a010a00bc0650c2601643d1800d0332005c506803c80270084b2980128037006400a87a300ca) (ReplayFast.packedGroup 2 0x6c0088003009e01cc00286e900022d2a002c00116a1000e0018011000a2ccc0008018800b01fc001c003000a00840b040038036000c00b80230012001423c8001135e003c5af400580020072001c00b002a007c010801700260004006800500aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39349 : (runProg 6 (evenMask 217) (s39349,get4 s39349 0) p39349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h76 h80 h84 h99 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39349 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3443,Z7112,(R u1 Z3 1)⟩,⟨(R u80 Z804 80),(R Z4447 u114 114),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u127 Z1588 127),Z5283,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2344 u125 125),(R Z5858 u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u84 Z183 84),Z3690,Z7567,(R u84 Z183 84)⟩,⟨(R u84 Z1015 84),(R Z4678 u114 114),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1788,Z5464,Z1788,Z1788⟩,⟨Z2630,Z6382,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z361 71),(R Z4012 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R Z4829 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1955,(R Z5629 u120 120),Z1955,Z1955⟩,⟨(R u127 Z2862 127),Z6735,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4244 u120 120),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1378,(R Z4963 u120 120),Z1378,Z1378⟩,⟨Z2131,Z5753,Z2131,Z2131⟩,⟨(R u126 Z3206 126),Z6893,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3505,(R Z7217 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z4518,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u80 Z1635 80),(R Z5321 u114 114),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2422 u63 63),Z6006,(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨Z270,Z3752,Z7634,Z270⟩,⟨Z1053,Z4716,Z1053,Z1053⟩,⟨Z1830,(R Z5494 u114 114),Z1830,Z1830⟩,⟨Z2667,(R Z6454 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z421 65),Z4055,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,(R Z4855 u76 76),Z1210,Z1210⟩,⟨(R u7 Z1987 7),Z5670,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z6762,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z646,(R Z4302 u120 120),Z646,Z646⟩,⟨Z1427,(R Z5015 u114 114),Z1427,Z1427⟩,⟨Z2200,(R Z5775 u114 114),Z2200,Z2200⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6922 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R Z7310 u28 28),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R Z4568 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1674 1),Z5374,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u127 Z2443 127),Z6082,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3824,(R Z7746 u28 28),(R u7 Z304 7)⟩,⟨(R u54 Z1089 54),(R Z4772 u76 76),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5548 u120 120),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z6542 u28 28) u99 99),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z464,Z4095,Z464,Z464⟩,⟨(R u121 Z1274 121),(R (R Z4873 u76 76) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2052,(R Z5696 u114 114),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6831,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z686,(R Z4347 u114 114),Z686,Z686⟩,⟨Z1484,(R Z5051 u120 120),Z1484,Z1484⟩,⟨(R u44 Z2248 44),(R Z5802 u114 114),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3333,(R Z6975 u99 99),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,Z7489,(R u65 Z71 65)⟩,⟨(R u84 Z999 84),(R Z4628 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1739,(R Z5409 u120 120),Z1739,Z1739⟩,⟨(R u121 Z2547 121),Z6178,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3881,(R Z7821 u99 99),(R u71 Z325 71)⟩,⟨(R Z1127 u118 118),(R Z4797 u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1920,(R Z5584 u120 120),Z1920,Z1920⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6666,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z499,Z4211,Z499,Z499⟩,⟨Z1337,(R (R Z4898 u76 76) u120 120),Z1337,Z1337⟩,⟨(R Z2082 u120 120),Z5728,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6864 u99 99),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4391,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u126 Z1544 126),(R Z5252 u114 114),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u44 Z2266 44),(R Z5826 u114 114),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3385,Z7025,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3451,(R Z7132 u28 28),(R u1 Z7 1)⟩,⟨(R u80 Z808 80),Z4474,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u127 Z1592 127),(R Z5295 u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2377 126),(R Z5869 u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3708,(R Z7588 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1019 84),(R (R Z4683 u114 114) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1818,Z5471,Z1818,Z1818⟩,⟨Z2643,Z6402,Z2643,Z2643⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4022 u76 76),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1172 71),(R Z4839 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1963,(R Z5639 u114 114),Z1963,Z1963⟩,⟨(R u127 Z2866 127),(R Z6741 u99 99),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z609,Z4259,Z609,Z609⟩,⟨Z1385,(R Z4985 u114 114),Z1385,Z1385⟩,⟨(R (R Z2161 u46 46) u58 58),Z5757,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 Z3245 127),Z6898,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,(R Z7241 u99 99),(R u65 Z27 65)⟩,⟨Z873,(R Z4542 u120 120),Z873,Z873⟩,⟨(R u80 Z1640 80),(R Z5346 u114 114),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2428,Z6026,Z2428,Z2428⟩⟩,⟨⟨Z288,Z3763,(R Z7650 u28 28),Z288⟩,⟨Z1064,(R Z4724 u120 120),Z1064,Z1064⟩,⟨Z1834,(R Z5500 u120 120),Z1834,Z1834⟩,⟨Z2672,Z6482,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z428 65),Z4060,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,(R Z4860 u76 76),Z1222,Z1222⟩,⟨(R u7 Z1995 7),(R Z5677 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6794,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z652,Z4308,Z652,Z652⟩,⟨(R u84 Z1435 84),(R Z5023 u114 114),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2234,Z5781,Z2234,Z2234⟩,⟨(R u126 Z3303 126),Z6947,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R Z7322 u28 28),(R u1 Z43 1)⟩,⟨Z943,Z4582,Z943,Z943⟩,⟨(R u65 Z1703 65),Z5380,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z6114,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z309 7),Z3835,(R (R Z7753 u28 28) u99 99),(R u7 Z309 7)⟩,⟨Z1104,(R Z4777 u76 76),Z1104,Z1104⟩,⟨Z1879,(R Z5556 u120 120),Z1879,Z1879⟩,⟨Z2735,(R Z6562 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z476,Z4114,Z476,Z476⟩,⟨(R u121 Z1280 121),(R Z4881 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2057,Z5703,Z2057,Z2057⟩,⟨(R u57 Z3020 57),(R (R Z6841 u28 28) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 Z691 80),(R Z4358 u120 120),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1495 u125 125),(R Z5202 u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u44 Z2252 44),(R Z5808 u120 120),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3353,Z6983,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3641,(R Z7502 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1003 84),Z4636,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1751,(R Z5415 u120 120),Z1751,Z1751⟩,⟨(R Z2556 u114 114),(R Z6206 u99 99),(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u71 Z329 71),(R Z3982 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R (R Z4807 u76 76) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,(R Z5602 u114 114),Z1924,Z1924⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6702,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z517,Z4216,Z517,Z517⟩,⟨Z1341,Z4926,Z1341,Z1341⟩,⟨(R u57 Z2095 57),Z5734,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,Z6869,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z742 71),Z4407,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1553,(R Z5262 u114 114),Z1553,Z1553⟩,⟨(R (R Z2316 u46 46) u61 61),Z5833,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,(R Z7043 u28 28),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3456,(R Z7155 u99 99),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z4488,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1598 127),(R (R Z5300 u114 114) u120 120),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2386 126),Z5974,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3729,(R Z7592 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z4688 u114 114),Z1023,Z1023⟩,⟨Z1822,(R Z5478 u120 120),Z1822,Z1822⟩,⟨Z2657,Z6418,Z2657,Z2657⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4027 u76 76) u114 114),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1191,(R Z4845 u76 76),Z1191,Z1191⟩,⟨(R Z1973 u118 118),(R Z5650 u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2884,Z6746,Z2884,Z2884⟩⟩,⟨⟨Z625,Z4274,Z625,Z625⟩,⟨Z1389,(R Z4999 u120 120),Z1389,Z1389⟩,⟨(R Z2185 u108 108),(R Z5765 u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3255 127),Z6905,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R Z7255 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z891 84),Z4548,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u80 Z1649 80),(R Z5360 u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2432,Z6050,Z2432,Z2432⟩⟩,⟨⟨Z292,Z3793,(R Z7698 u99 99),Z292⟩,⟨Z1073,(R Z4742 u76 76),Z1073,Z1073⟩,⟨(R u44 Z1838 44),(R Z5526 u114 114),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2680,Z6502,Z2680,Z2680⟩⟩,⟨⟨Z440,Z4071,Z440,Z440⟩,⟨(R u57 Z1239 57),(R Z4864 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2012 71),(R Z5684 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2953 121),Z6801,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4319,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1458,(R Z5030 u114 114),Z1458,Z1458⟩,⟨(R (R Z2239 u99 99) u108 108),Z5791,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3319,Z6958,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3609,(R Z7346 u99 99),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),(R Z4598 u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1723,(R Z5391 u114 114),Z1723,Z1723⟩,⟨(R u80 Z2489 80),(R Z6130 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨(R u7 Z316 7),Z3859,(R Z7766 u28 28),(R u7 Z316 7)⟩,⟨Z1110,(R Z4782 u76 76),Z1110,Z1110⟩,⟨Z1899,(R Z5566 u114 114),Z1899,Z1899⟩,⟨Z2758,(R Z6602 u99 99),Z2758,Z2758⟩⟩,⟨⟨Z486,Z4194,Z486,Z486⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4886 u76 76) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2069,(R Z5714 u120 120),Z2069,Z2069⟩,⟨(R u57 Z3033 57),(R Z6849 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z703,Z4375,Z703,Z703⟩,⟨(R Z1499 u125 125),(R Z5219 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2256 44),(R Z5814 u120 120),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3372,(R Z6995 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3647,Z7510,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4651 u114 114),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1760,Z5429,Z1760,Z1760⟩,⟨(R u54 Z2573 54),Z6350,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3988 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),(R Z4816 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1931,Z5613,Z1931,Z1931⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6717,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R Z540 u76 76),Z4223,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1368,Z4935,Z1368,Z1368⟩,⟨(R u121 Z2115 121),(R Z5739 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3119,Z6884,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z749 71),Z4416,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1577 u63 63),Z5270,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2321 u61 61),(R (R Z5840 u114 114) u120 120),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3420,Z7054,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,Z7203,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z4502 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5307 u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2393 126),(R Z5990 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z247,Z3737,(R Z7605 u99 99),Z247⟩,⟨Z1046,Z4702,Z1046,Z1046⟩,⟨(R u44 Z1826 44),Z5484,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2663 u99 99),Z6438,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4038 u76 76) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),(R Z4850 u76 76),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1977,Z5663,Z1977,Z1977⟩,⟨(R u54 Z2891 54),Z6756,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z632,Z4279,Z632,Z632⟩,⟨Z1393,Z5010,Z1393,Z1393⟩,⟨Z2189,Z5770,Z2189,Z2189⟩,⟨(R u127 (R Z3259 u125 125) 127),Z6918,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R Z7273 u99 99),Z35⟩,⟨(R u84 Z904 84),Z4559,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1659,(R Z5367 u114 114),Z1659,Z1659⟩,⟨Z2438,Z6066,Z2438,Z2438⟩⟩,⟨⟨Z296,Z3806,(R Z7739 u28 28),Z296⟩,⟨Z1077,(R Z4747 u76 76),Z1077,Z1077⟩,⟨Z1863,(R Z5539 u120 120),Z1863,Z1863⟩,⟨Z2700,Z6522,Z2700,Z2700⟩⟩,⟨⟨Z457,Z4084,Z457,Z457⟩,⟨(R u121 Z1265 121),(R Z4869 u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2023 71),Z5691,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z6815,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 Z681 80),Z4335,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5043 u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u44 Z2244 44),(R Z5796 u114 114),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3326,Z6965,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,(R Z7360 u28 28),(R u65 Z67 65)⟩,⟨Z958,Z4614,Z958,Z958⟩,⟨Z1734,(R Z5403 u114 114),Z1734,Z1734⟩,⟨(R Z2501 u108 108),Z6146,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u71 Z320 71),Z3864,(R Z7798 u99 99),(R u71 Z320 71)⟩,⟨Z1119,(R Z4791 u76 76),Z1119,Z1119⟩,⟨Z1909,(R (R Z5574 u114 114) u120 120),Z1909,Z1909⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6642 u99 99),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z490 u76 76),Z4200,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1322,(R (R (R Z4891 u76 76) u114 114) u120 120),Z1322,Z1322⟩,⟨Z2078,(R Z5722 u120 120),Z2078,Z2078⟩,⟨(R u121 Z3047 121),Z6858,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4384,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1536 126),Z5233,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u44 Z2260 44),(R Z5820 u120 120),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3378,(R Z7016 u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z163,Z3663,(R Z7522 u28 28),Z163⟩,⟨(R u84 Z1011 84),Z4668,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1764 u114 114),(R Z5451 u120 120),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2613,Z6366,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z338 7),(R Z4004 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R (R Z4823 u76 76) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u54 Z1943 54),Z5621,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2848,(R Z6724 u99 99),Z2848,Z2848⟩⟩,⟨⟨Z545,(R Z4232 u114 114),Z545,Z545⟩,⟨Z1373,(R Z4949 u120 120),Z1373,Z1373⟩,⟨(R u121 Z2123 121),Z5745,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3200 126),Z6889,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u80 Z794 80),Z4435,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1582,Z5278,Z1582,Z1582⟩,⟨Z2332,(R Z5853 u114 114),Z2332,Z2332⟩,⟨Z3427,Z7062,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3445,(R Z7118 u28 28),(R u1 Z4 1)⟩,⟨(R u80 (R Z805 u76 76) 80),Z4455,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u127 Z1589 127),(R Z5286 u114 114),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2345 u125 125),(R (R Z5860 u114 114) u120 120),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u84 Z186 84),Z3691,(R Z7568 u28 28),(R u84 Z186 84)⟩,⟨(R u84 Z1016 84),(R Z4679 u114 114),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1789,(R Z5467 u114 114),Z1789,Z1789⟩,⟨Z2632,Z6390,Z2632,Z2632⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4014 u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1167 71),(R Z4831 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1957,(R Z5632 u114 114),Z1957,Z1957⟩,⟨Z2863,Z6737,Z2863,Z2863⟩⟩,⟨⟨Z599,Z4246,Z599,Z599⟩,⟨Z1379,Z4964,Z1379,Z1379⟩,⟨Z2136,Z5754,Z2136,Z2136⟩,⟨(R u126 Z3209 126),(R Z6894 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3506,Z7227,(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z4523,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1637,(R Z5324 u120 120),Z1637,Z1637⟩,⟨Z2423,Z6010,Z2423,Z2423⟩⟩,⟨⟨Z272,Z3754,(R Z7636 u99 99),Z272⟩,⟨Z1054,(R Z4721 u120 120),Z1054,Z1054⟩,⟨Z1831,(R Z5495 u114 114),Z1831,Z1831⟩,⟨Z2668,Z6462,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z422 65),Z4056,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),(R (R Z4856 u76 76) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1990 7),Z5673,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z6769 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z647,(R Z4303 u120 120),Z647,Z647⟩,⟨(R u84 Z1429 84),Z5017,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2206,(R (R Z5776 u114 114) u120 120),Z2206,Z2206⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z6925 u99 99),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R Z7313 u99 99),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z4575,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1692 65),Z5375,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2444 127),Z6094,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z305 7),Z3825,(R (R Z7749 u28 28) u99 99),(R u7 Z305 7)⟩,⟨(R u54 Z1092 54),(R Z4773 u76 76),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5549,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2719,(R Z6546 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z465,(R Z4098 u114 114),Z465,Z465⟩,⟨(R u121 Z1276 121),(R Z4874 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2053,(R Z5699 u120 120),Z2053,Z2053⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6832 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z687,(R Z4348 u114 114),Z687,Z687⟩,⟨Z1485,(R Z5054 u120 120),Z1485,Z1485⟩,⟨(R u44 Z2249 44),(R Z5803 u114 114),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3341,Z6976,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3620,(R Z7491 u28 28),Z88⟩,⟨(R u84 Z1000 84),Z4630,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1740,Z5410,Z1740,Z1740⟩,⟨(R u121 Z2548 121),Z6182,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3974 u76 76),(R Z7824 u99 99),(R u71 Z326 71)⟩,⟨(R Z1128 u118 118),(R Z4803 u76 76),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1921,Z5588,Z1921,Z1921⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6670,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z503,Z4212,Z503,Z503⟩,⟨Z1338,(R Z4899 u76 76),Z1338,Z1338⟩,⟨Z2083,(R Z5729 u120 120),Z2083,Z2083⟩,⟨(R u121 Z3058 121),(R Z6866 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4396,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u126 Z1545 126),(R Z5255 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u44 Z2267 44),Z5828,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3386,Z7026,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3452,(R Z7134 u28 28),(R u1 Z9 1)⟩,⟨(R u80 (R Z809 u76 76) 80),Z4478,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u127 Z1594 127),Z5296,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2380 126),Z5954,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3715,(R Z7589 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1020 84),(R (R Z4684 u114 114) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1819,(R Z5475 u114 114),Z1819,Z1819⟩,⟨Z2644,Z6406,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z366 71),(R Z4023 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z4840 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1965,(R (R Z5640 u114 114) u120 120),Z1965,Z1965⟩,⟨(R u127 Z2868 127),Z6742,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z620,Z4260,Z620,Z620⟩,⟨Z1386,(R Z4988 u120 120),Z1386,Z1386⟩,⟨Z2171,(R Z5758 u120 120),Z2171,Z2171⟩,⟨(R u127 Z3246 127),Z6899,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3524,(R Z7249 u28 28),(R u65 Z28 65)⟩,⟨Z882,(R Z4543 u120 120),Z882,Z882⟩,⟨(R u80 Z1642 80),(R Z5349 u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2429,Z6030,Z2429,Z2429⟩⟩,⟨⟨Z289,Z3776,(R Z7660 u99 99),Z289⟩,⟨Z1067,(R Z4734 u76 76),Z1067,Z1067⟩,⟨(R u44 Z1835 44),(R Z5503 u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2674,Z6486,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z430 65),Z4063,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),(R Z4861 u76 76),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1996 7),Z5678,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),Z6795,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z657,Z4314,Z657,Z657⟩,⟨(R u84 Z1438 84),Z5025,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5783 u120 120),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u126 Z3306 126),Z6950,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,Z7332,(R u1 Z44 1)⟩,⟨(R u84 Z944 84),Z4584,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1704 65),(R Z5384 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u44 Z2459 44),Z6118,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R u7 Z312 7),Z3839,(R Z7754 u28 28),(R u7 Z312 7)⟩,⟨Z1105,(R (R Z4778 u76 76) u114 114),Z1105,Z1105⟩,⟨Z1893,Z5557,Z1893,Z1893⟩,⟨Z2738,(R Z6566 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z483,Z4116,Z483,Z483⟩,⟨Z1282,(R (R Z4883 u76 76) u114 114),Z1282,Z1282⟩,⟨Z2058,(R Z5705 u120 120),Z2058,Z2058⟩,⟨(R u57 Z3021 57),(R Z6843 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 Z692 80),(R Z4360 u120 120),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R Z1496 u125 125),(R Z5205 u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u44 Z2253 44),Z5809,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3355,(R Z6985 u99 99),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,Z7503,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),(R Z4640 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1753,Z5421,Z1753,Z1753⟩,⟨(R u54 Z2561 54),Z6214,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 Z330 71),(R Z3983 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R Z4809 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1925,(R Z5605 u120 120),Z1925,Z1925⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6710,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z519,Z4218,Z519,Z519⟩,⟨Z1358,Z4927,Z1358,Z1358⟩,⟨(R u57 Z2100 57),(R Z5735 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6875,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4410 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1554,(R Z5265 u120 120),Z1554,Z1554⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5835 u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,(R Z7046 u99 99),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3458,(R Z7156 u99 99),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R Z4490 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1600,(R Z5301 u114 114),Z1600,Z1600⟩,⟨(R u126 Z2388 126),Z5978,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3732,(R Z7594 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1030,(R Z4698 u120 120),Z1030,Z1030⟩,⟨(R u44 Z1823 44),Z5479,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2660 u99 99),(R Z6422 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4028 u76 76) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1197,(R (R Z4846 u76 76) u120 120),Z1197,Z1197⟩,⟨(R Z1974 u118 118),(R Z5657 u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2885,Z6750,Z2885,Z2885⟩⟩,⟨⟨Z628,Z4275,Z628,Z628⟩,⟨Z1390,Z5002,Z1390,Z1390⟩,⟨(R Z2186 u108 108),Z5766,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3256 127),Z6906,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,(R Z7256 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z892 84),Z4554,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u80 Z1651 80),Z5361,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u127 Z2433 127),Z6054,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨Z293,Z3795,(R Z7705 u99 99),Z293⟩,⟨Z1074,(R Z4743 u76 76),Z1074,Z1074⟩,⟨Z1856,(R Z5529 u120 120),Z1856,Z1856⟩,⟨Z2683,(R Z6506 u99 99),Z2683,Z2683⟩⟩,⟨⟨Z452,Z4079,Z452,Z452⟩,⟨(R u57 Z1242 57),(R (R Z4865 u76 76) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2013 71),(R Z5687 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),(R Z6808 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4327,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1461,(R Z5033 u120 120),Z1461,Z1461⟩,⟨(R (R Z2240 u99 99) u108 108),Z5792,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3321,Z6959,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3611,(R (R Z7355 u28 28) u99 99),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),(R Z4599 u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1724,(R Z5394 u120 120),Z1724,Z1724⟩,⟨(R u80 Z2490 80),Z6134,(R u80 Z2490 80),(R u80 Z2490 80)⟩⟩,⟨⟨(R u7 Z317 7),Z3860,(R Z7769 u99 99),(R u7 Z317 7)⟩,⟨Z1113,(R Z4787 u76 76),Z1113,Z1113⟩,⟨Z1900,(R Z5569 u120 120),Z1900,Z1900⟩,⟨Z2761,Z6622,Z2761,Z2761⟩⟩,⟨⟨(R Z487 u76 76),Z4195,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4887 u76 76),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2071,Z5715,Z2071,Z2071⟩,⟨(R u57 Z3034 57),Z6851,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z705,Z4379,Z705,Z705⟩,⟨(R u126 Z1530 126),Z5220,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2257 44),(R Z5817 u114 114),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3373,(R Z6996 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z7513,Z141⟩,⟨(R u84 Z1008 84),(R Z4652 u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1761 u114 114),(R Z5440 u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2576,Z6354,Z2576,Z2576⟩⟩,⟨⟨Z334,(R Z3995 u76 76),Z334,Z334⟩,⟨(R u7 Z1145 7),(R Z4817 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u54 Z1934 54),(R Z5614 u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6719,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R Z541 u76 76),Z4224,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1369,Z4940,Z1369,Z1369⟩,⟨(R u121 Z2117 121),(R (R Z5740 u114 114) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3120 u108 108),Z6885,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z751 71),Z4430,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1579 u63 63),(R Z5271 u114 114),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2323,(R Z5841 u114 114),Z2323,Z2323⟩,⟨Z3422,Z7056,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,Z7204,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z4504 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5308,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u126 Z2394 126),Z5994,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z267,Z3739,(R Z7613 u99 99),Z267⟩,⟨Z1047,(R Z4710 u120 120),Z1047,Z1047⟩,⟨(R u44 Z1827 44),(R Z5485 u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2664 u99 99),Z6442,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4039 u76 76) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),(R Z4852 u76 76),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1981 7),Z5665,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u54 Z2894 54),(R Z6757 u99 99),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z635,Z4283,Z635,Z635⟩,⟨Z1421,Z5012,Z1421,Z1421⟩,⟨(R u44 Z2194 44),(R Z5771 u120 120),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z6919,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R Z7276 u99 99),(R u1 Z36 1)⟩,⟨Z907,Z4562,Z907,Z907⟩,⟨(R u1 Z1663 1),(R Z5370 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2439 127),Z6070,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨Z297,Z3818,(R (R Z7741 u28 28) u99 99),Z297⟩,⟨Z1079,(R (R Z4748 u76 76) u120 120),Z1079,Z1079⟩,⟨(R (R Z1865 u99 99) u108 108),Z5540,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u84 Z2701 84),Z6526,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z459,Z4086,Z459,Z459⟩,⟨(R u121 Z1268 121),(R (R Z4870 u76 76) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2030,(R Z5693 u114 114),Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z6818,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 Z682 80),Z4339,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5044 u114 114) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 Z2245 44),Z5798,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3327,Z6971,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R Z7370 u99 99),(R u65 Z68 65)⟩,⟨Z969,Z4616,Z969,Z969⟩,⟨Z1735,(R Z5404 u114 114),Z1735,Z1735⟩,⟨(R u57 Z2509 57),Z6150,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3866,(R Z7800 u99 99),(R u71 Z321 71)⟩,⟨(R Z1124 u118 118),(R Z4792 u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1911,(R Z5575 u114 114),Z1911,Z1911⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6646 u99 99),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z491,Z4203,Z491,Z491⟩,⟨Z1326,(R (R Z4892 u76 76) u114 114),Z1326,Z1326⟩,⟨(R Z2079 u120 120),Z5723,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3048 121),Z6860,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4386,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1539 126),(R Z5241 u114 114),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u44 Z2261 44),(R Z5823 u114 114),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3380,(R Z7017 u99 99),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3665,(R Z7532 u99 99),(R Z164 u20 20)⟩,⟨(R u84 Z1012 84),(R Z4674 u114 114),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1771,(R Z5458 u114 114),Z1771,Z1771⟩,⟨Z2619,Z6370,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z340 7),(R Z4006 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z4824 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1951,(R Z5622 u120 120),Z1951,Z1951⟩,⟨(R Z2849 u63 63),Z6725,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z548,Z4240,Z548,Z548⟩,⟨Z1375,Z4950,Z1375,Z1375⟩,⟨(R u121 Z2125 121),(R Z5747 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3202 126),Z6890,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 Z798 80),Z4439,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u127 Z1583 127),(R Z5279 u114 114),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2334,(R (R Z5854 u114 114) u120 120),Z2334,Z2334⟩,⟨Z3428,(R Z7085 u28 28),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,(R Z7128 u28 28),(R u1 Z5 1)⟩,⟨(R u80 (R Z806 u76 76) 80),(R Z4458 u120 120),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1590,(R Z5289 u120 120),Z1590,Z1590⟩,⟨(R Z2346 u125 125),(R Z5863 u120 120),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R Z189 u76 76),Z3694,(R Z7578 u28 28),(R Z189 u76 76)⟩,⟨(R u84 Z1017 84),(R Z4680 u114 114),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1790,Z5469,Z1790,Z1790⟩,⟨Z2635,Z6394,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z363 71),(R Z4016 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R (R Z4832 u76 76) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1959,(R Z5635 u120 120),Z1959,Z1959⟩,⟨Z2864,(R Z6738 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z602,Z4248,Z602,Z602⟩,⟨Z1381,(R Z4973 u114 114),Z1381,Z1381⟩,⟨(R u44 Z2140 44),(R Z5755 u114 114),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6895,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3517,(R Z7228 u28 28),(R u65 Z25 65)⟩,⟨Z859,(R Z4532 u114 114),Z859,Z859⟩,⟨(R u80 Z1638 80),Z5325,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2426 u63 63),Z6018,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z285,Z3756,Z7637,Z285⟩,⟨Z1056,(R Z4722 u120 120),Z1056,Z1056⟩,⟨(R u44 Z1832 44),(R (R Z5496 u114 114) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2669,(R Z6466 u99 99),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z424 65),Z4058,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),(R Z4857 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1992 7),(R Z5674 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R Z6772 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z649,(R Z4304 u120 120),Z649,Z649⟩,⟨(R u84 Z1431 84),(R Z5018 u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2207,(R Z5777 u114 114),Z2207,Z2207⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6926,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,Z7314,(R u1 Z41 1)⟩,⟨(R Z941 u20 20),(R Z4578 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1694 65),(R Z5376 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2446 127),Z6098,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3830,(R (R Z7751 u28 28) u99 99),(R u7 Z306 7)⟩,⟨(R u54 Z1095 54),(R Z4774 u76 76),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z1870 u108 108),(R Z5553 u114 114),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u54 Z2722 54),(R Z6550 u28 28),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z472,(R Z4099 u114 114),Z472,Z472⟩,⟨(R u121 Z1277 121),(R (R Z4877 u76 76) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2055,Z5700,Z2055,Z2055⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6836,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u80 Z689 80),Z4350,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1487,Z5197,Z1487,Z1487⟩,⟨(R u44 Z2250 44),(R (R Z5804 u114 114) u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3351,Z6980,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3632,(R Z7494 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1001 84),Z4632,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1743,(R Z5412 u120 120),Z1743,Z1743⟩,⟨(R u121 Z2550 121),Z6190,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3975 u76 76),(R Z7825 u99 99),(R u71 Z327 71)⟩,⟨Z1129,(R Z4804 u76 76),Z1129,Z1129⟩,⟨Z1922,(R Z5592 u114 114),Z1922,Z1922⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6682,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z514,Z4214,Z514,Z514⟩,⟨Z1339,(R (R Z4901 u76 76) u120 120),Z1339,Z1339⟩,⟨(R u57 Z2086 57),Z5730,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),(R Z6867 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4399 u114 114),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u126 Z1546 126),Z5258,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2295,(R Z5829 u120 120),Z2295,Z2295⟩,⟨Z3388,Z7037,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3454,(R Z7145 u99 99),(R u1 Z12 1)⟩,⟨(R u80 (R Z810 u76 76) 80),Z4480,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u127 Z1595 127),(R Z5298 u114 114),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2382 126),Z5958,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3725,(R (R Z7590 u28 28) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1021 84),(R Z4686 u114 114),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u44 Z1820 44),Z5476,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2646,(R Z6410 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z367 71),(R Z4024 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R Z4842 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1968,(R Z5641 u114 114),Z1968,Z1968⟩,⟨(R u127 Z2869 127),Z6743,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z621,Z4263,Z621,Z621⟩,⟨Z1387,Z4992,Z1387,Z1387⟩,⟨Z2180,Z5759,Z2180,Z2180⟩,⟨(R u127 Z3247 127),Z6900,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3545,(R (R Z7250 u28 28) u99 99),(R u65 Z29 65)⟩,⟨(R Z885 u20 20),(R Z4544 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u80 Z1644 80),Z5353,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u127 Z2430 127),Z6034,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z290,Z3784,(R Z7692 u28 28),Z290⟩,⟨Z1070,(R Z4739 u76 76),Z1070,Z1070⟩,⟨(R u44 Z1836 44),(R Z5506 u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2677,Z6490,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z431 65),Z4067,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1232 u120 120),(R (R Z4862 u76 76) u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1997 7),(R Z5681 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),Z6798,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4315,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1443 u76 76),(R Z5026 u120 120),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5786 u120 120),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3317,Z6953,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,Z7334,(R u1 Z45 1)⟩,⟨(R u84 Z945 84),Z4590,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1706 u99 99),(R Z5387 u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2482,Z6122,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z314 7),Z3854,(R Z7761 u28 28),(R u7 Z314 7)⟩,⟨Z1107,(R Z4780 u76 76),Z1107,Z1107⟩,⟨Z1894,(R Z5560 u114 114),Z1894,Z1894⟩,⟨(R Z2745 u61 61),Z6582,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z484,Z4191,Z484,Z484⟩,⟨Z1288,(R Z4884 u76 76),Z1288,Z1288⟩,⟨Z2061,Z5710,Z2061,Z2061⟩,⟨(R u57 Z3022 57),(R Z6845 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 Z693 80),Z4362,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1497 u125 125),Z5206,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u44 Z2254 44),(R Z5811 u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3357,Z6990,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3644,(R Z7505 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1005 84),Z4644,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1756,(R Z5425 u114 114),Z1756,Z1756⟩,⟨(R u54 Z2567 54),Z6226,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z331 71),(R Z3984 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R (R Z4810 u76 76) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u54 Z1927 54),Z5608,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6713,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z535,Z4219,Z535,Z535⟩,⟨(R Z1363 u28 28),(R Z4931 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2102 57),Z5736,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3115,Z6876,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z746 71),(R Z4411 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1564,Z5266,Z1564,Z1564⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5838 u114 114),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3415,Z7047,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,Z7176,(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z4492 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1606,(R Z5304 u120 120),Z1606,Z1606⟩,⟨(R u126 Z2390 126),Z5982,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3733,(R Z7595 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,(R Z4699 u120 120),Z1032,Z1032⟩,⟨Z1824,(R Z5482 u114 114),Z1824,Z1824⟩,⟨Z2661,Z6426,Z2661,Z2661⟩⟩,⟨⟨Z387,(R Z4030 u76 76),Z387,Z387⟩,⟨Z1202,(R Z4847 u76 76),Z1202,Z1202⟩,⟨(R Z1975 u118 118),(R Z5660 u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2888,Z6753,Z2888,Z2888⟩⟩,⟨⟨Z629,Z4276,Z629,Z629⟩,⟨Z1391,(R Z5006 u114 114),Z1391,Z1391⟩,⟨Z2187,(R Z5768 u114 114),Z2187,Z2187⟩,⟨(R u127 Z3257 127),(R Z6907 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3551,Z7263,(R u65 Z33 65)⟩,⟨(R u84 Z901 84),Z4555,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u80 Z1652 80),Z5363,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u127 Z2435 127),Z6058,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z294,Z3799,(R Z7713 u99 99),Z294⟩,⟨Z1075,(R Z4744 u76 76),Z1075,Z1075⟩,⟨Z1857,(R Z5536 u114 114),Z1857,Z1857⟩,⟨(R Z2689 u20 20),Z6510,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z453,Z4082,Z453,Z453⟩,⟨(R u57 Z1244 57),(R Z4866 u76 76),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2018 71),Z5689,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z6811 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 Z679 80),Z4331,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5036 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2241 u99 99),(R Z5793 u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3322,(R Z6961 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3612,(R Z7356 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z952 84),(R Z4610 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1726,(R Z5397 u114 114),Z1726,Z1726⟩,⟨(R u80 Z2495 80),Z6138,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨(R u71 Z318 71),Z3861,(R Z7777 u99 99),(R u71 Z318 71)⟩,⟨Z1114,(R Z4789 u76 76),Z1114,Z1114⟩,⟨Z1903,(R Z5572 u114 114),Z1903,Z1903⟩,⟨Z2764,(R Z6630 u99 99),Z2764,Z2764⟩⟩,⟨⟨(R Z488 u76 76),Z4196,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z4889 u76 76) u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2074,Z5718,Z2074,Z2074⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6853,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4382,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1533 126),(R Z5229 u114 114),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u44 Z2258 44),Z5818,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3375,(R Z6999 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z156,Z3651,(R Z7515 u99 99),Z156⟩,⟨(R u84 Z1009 84),(R Z4662 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1762 u114 114),(R Z5448 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u54 Z2579 54),Z6358,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z335 7),(R Z3996 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z4819 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1937,Z5615,Z1937,Z1937⟩,⟨Z2825,Z6720,Z2825,Z2825⟩⟩,⟨⟨(R Z543 u76 76),Z4228,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1370,Z4944,Z1370,Z1370⟩,⟨(R u121 Z2119 121),(R Z5741 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3121 u108 108),Z6887,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u80 Z787 80),Z4431,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1580,(R Z5274 u120 120),Z1580,Z1580⟩,⟨Z2325,(R Z5844 u120 120),Z2325,Z2325⟩,⟨Z3424,Z7057,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R Z7205 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z4506,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5310 u120 120),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2401,Z5998,Z2401,Z2401⟩⟩,⟨⟨Z268,Z3741,(R Z7616 u99 99),Z268⟩,⟨Z1049,(R Z4711 u120 120),Z1049,Z1049⟩,⟨Z1828,(R Z5488 u114 114),Z1828,Z1828⟩,⟨(R Z2665 u99 99),Z6446,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4042 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1208 u20 20),(R (R Z4853 u76 76) u114 114),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1984 7),(R Z5666 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2897,Z6759,Z2897,Z2897⟩⟩,⟨⟨Z641,(R Z4290 u114 114),Z641,Z641⟩,⟨(R u84 Z1422 84),Z5013,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 Z2196 44),Z5772,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z6920,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3570,Z7308,(R u1 Z37 1)⟩,⟨(R Z915 u114 114),(R Z4566 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u1 Z1666 1),Z5371,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2440,(R Z6074 u99 99),Z2440,Z2440⟩⟩,⟨⟨(R u7 Z302 7),Z3821,(R Z7742 u28 28),(R u7 Z302 7)⟩,⟨Z1082,(R Z4749 u76 76),Z1082,Z1082⟩,⟨(R (R Z1866 u99 99) u108 108),Z5542,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u84 Z2702 84),(R Z6534 u28 28),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z461,Z4087,Z461,Z461⟩,⟨(R u121 Z1270 121),(R Z4871 u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2042,(R Z5694 u114 114),Z2042,Z2042⟩,⟨(R u121 Z2963 121),Z6821,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z683,Z4343,Z683,Z683⟩,⟨Z1475,(R Z5045 u114 114),Z1475,Z1475⟩,⟨(R u44 Z2246 44),(R Z5799 u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3328,(R Z6972 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R Z7377 u99 99),(R u65 Z69 65)⟩,⟨(R u84 Z997 84),Z4623,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1736,(R (R Z5405 u114 114) u120 120),Z1736,Z1736⟩,⟨(R u57 Z2518 57),Z6162,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3868,(R Z7801 u99 99),(R u71 Z322 71)⟩,⟨(R Z1125 u118 118),(R (R Z4793 u76 76) u114 114),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1914,(R Z5578 u120 120),Z1914,Z1914⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6650 u99 99),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z492 u76 76),Z4208,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1328,(R (R Z4895 u76 76) u120 120),Z1328,Z1328⟩,⟨(R Z2080 u120 120),(R Z5726 u114 114),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6861,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z723 7),Z4387,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1541 126),(R Z5244 u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 Z2262 44),(R Z5824 u114 114),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3382,(R Z7019 u99 99),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3670,(R Z7539 u99 99),(R Z165 u20 20)⟩,⟨(R u84 Z1013 84),(R Z4675 u114 114),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1773,Z5460,Z1773,Z1773⟩,⟨Z2620,(R Z6374 u99 99),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z341 7),(R Z4007 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),(R Z4826 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1952,Z5623,Z1952,Z1952⟩,⟨(R Z2850 u63 63),Z6731,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4242 u120 120),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1376,Z4952,Z1376,Z1376⟩,⟨(R u121 Z2126 121),Z5748,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3203 126),(R Z6891 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 Z799 80),Z4443,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1585,Z5281,Z1585,Z1585⟩,⟨Z2336,(R Z5855 u114 114),Z2336,Z2336⟩,⟨Z3430,(R Z7097 u28 28),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3447,(R (R Z7130 u28 28) u99 99),(R u1 Z6 1)⟩,⟨(R u80 (R Z807 u76 76) 80),(R Z4459 u120 120),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1591,(R Z5292 u114 114),Z1591,Z1591⟩,⟨(R Z2347 u125 125),(R Z5866 u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z194,Z3696,(R Z7581 u99 99),Z194⟩,⟨(R u84 Z1018 84),(R (R Z4682 u114 114) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1791,(R Z5470 u120 120),Z1791,Z1791⟩,⟨Z2640,Z6398,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z364 71),(R Z4019 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R Z4836 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1961,(R Z5638 u114 114),Z1961,Z1961⟩,⟨(R u127 Z2865 127),Z6740,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z603,Z4255,Z603,Z603⟩,⟨Z1384,(R Z4976 u120 120),Z1384,Z1384⟩,⟨(R u44 Z2151 44),Z5756,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3242 127),Z6896,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3519,(R Z7238 u28 28),(R u65 Z26 65)⟩,⟨Z864,Z4534,Z864,Z864⟩,⟨Z1639,(R Z5337 u120 120),Z1639,Z1639⟩,⟨(R Z2427 u63 63),Z6022,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z287,Z3757,Z7641,Z287⟩,⟨Z1058,(R Z4723 u120 120),Z1058,Z1058⟩,⟨(R u44 Z1833 44),(R Z5497 u114 114),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2671,Z6474,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z427 65),Z4059,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),(R Z4859 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1993 7),Z5676,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6773,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z651,Z4306,Z651,Z651⟩,⟨Z1433,Z5019,Z1433,Z1433⟩,⟨Z2228,(R Z5780 u120 120),Z2228,Z2228⟩,⟨(R u126 Z3302 126),Z6931,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,Z7320,(R u1 Z42 1)⟩,⟨(R Z942 u20 20),(R Z4580 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1695 65),(R Z5379 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2449,Z6102,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z308 7),Z3833,(R (R Z7752 u28 28) u99 99),(R u7 Z308 7)⟩,⟨Z1103,(R Z4775 u76 76),Z1103,Z1103⟩,⟨Z1871,Z5555,Z1871,Z1871⟩,⟨(R u54 Z2729 54),(R Z6558 u28 28),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z473,(R Z4110 u120 120),Z473,Z473⟩,⟨(R u121 Z1279 121),(R (R Z4880 u76 76) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2056,(R Z5702 u120 120),Z2056,Z2056⟩,⟨Z3018,(R Z6840 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z690 80),Z4355,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1490,Z5198,Z1490,Z1490⟩,⟨(R u44 Z2251 44),(R Z5805 u114 114),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3352,(R Z6982 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3633,Z7501,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1002 84),Z4634,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1749,Z5413,Z1749,Z1749⟩,⟨(R u121 Z2551 121),(R Z6194 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z3976 u76 76),(R Z7830 u99 99),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R Z4806 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1923,(R Z5595 u120 120),Z1923,Z1923⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6686,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z515,Z4215,Z515,Z515⟩,⟨Z1340,Z4921,Z1340,Z1340⟩,⟨(R u57 Z2089 57),(R Z5732 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),(R Z6868 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4400 u114 114),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1547,Z5259,Z1547,Z1547⟩,⟨Z2310,(R Z5832 u120 120),Z2310,Z2310⟩,⟨Z3390,Z7039,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3455,(R Z7153 u99 99),(R u1 Z13 1)⟩,⟨Z811,Z4486,Z811,Z811⟩,⟨(R u127 Z1597 127),(R Z5299 u114 114),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2384 126),Z5962,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3727,(R Z7591 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1022 84),(R Z4687 u114 114),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1821,Z5477,Z1821,Z1821⟩,⟨Z2652,Z6414,Z2652,Z2652⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4026 u76 76) u114 114),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1182,(R (R Z4843 u76 76) u114 114),Z1182,Z1182⟩,⟨(R Z1971 u118 118),(R Z5644 u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2874 u120 120),Z6745,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z624,Z4271,Z624,Z624⟩,⟨Z1388,(R Z4996 u114 114),Z1388,Z1388⟩,⟨(R Z2183 u108 108),(R Z5762 u114 114),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3254 127),Z6903,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,(R Z7252 u28 28),(R u65 Z30 65)⟩,⟨(R Z887 u20 20),Z4546,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u80 Z1646 80),(R Z5357 u114 114),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2431,Z6046,Z2431,Z2431⟩⟩,⟨⟨Z291,Z3789,(R Z7696 u28 28),Z291⟩,⟨Z1072,(R Z4741 u76 76),Z1072,Z1072⟩,⟨Z1837,(R Z5518 u120 120),Z1837,Z1837⟩,⟨Z2678,(R Z6494 u28 28),Z2678,Z2678⟩⟩,⟨⟨Z436,Z4068,Z436,Z436⟩,⟨Z1235,(R Z4863 u76 76),Z1235,Z1235⟩,⟨(R u71 Z2007 71),Z5682,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2952 121),(R Z6799 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4316,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1447,Z5027,Z1447,Z1447⟩,⟨(R Z2238 u108 108),(R Z5790 u114 114),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3318,Z6957,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3606,Z7337,(R u65 Z62 65)⟩,⟨(R u84 Z947 84),Z4594,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1712,Z5388,Z1712,Z1712⟩,⟨(R u80 Z2484 80),Z6126,(R u80 Z2484 80),(R u80 Z2484 80)⟩⟩,⟨⟨(R u7 Z315 7),Z3858,(R Z7762 u28 28),(R u7 Z315 7)⟩,⟨Z1108,(R (R Z4781 u76 76) u120 120),Z1108,Z1108⟩,⟨Z1897,(R Z5563 u120 120),Z1897,Z1897⟩,⟨Z2757,Z6594,Z2757,Z2757⟩⟩,⟨⟨Z485,Z4192,Z485,Z485⟩,⟨Z1296,(R Z4885 u76 76),Z1296,Z1296⟩,⟨Z2067,(R Z5711 u114 114),Z2067,Z2067⟩,⟨(R u57 Z3032 57),(R Z6846 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z696,Z4371,Z696,Z696⟩,⟨(R Z1498 u125 125),(R Z5216 u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u44 Z2255 44),Z5812,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3359,(R Z6993 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,Z7506,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1006 84),(R Z4650 u114 114),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1759 u114 114),(R Z5428 u120 120),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u54 Z2572 54),(R Z6254 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u71 Z332 71),(R Z3986 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R Z4811 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1928,(R Z5611 u114 114),Z1928,Z1928⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6714,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z538,Z4220,Z538,Z538⟩,⟨(R Z1364 u28 28),(R Z4934 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2112 121),(R Z5738 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3118 u108 108),Z6881,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4412 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1574,Z5268,Z1574,Z1574⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5839 u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3417,Z7048,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,(R Z7178 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z4494,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5305,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2391 126),Z5986,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3735,(R Z7596 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z4700 u120 120),Z1044,Z1044⟩,⟨Z1825,Z5483,Z1825,Z1825⟩,⟨(R Z2662 u99 99),Z6430,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4036 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),(R Z4849 u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1976 u118 118),Z5661,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u54 Z2890 54),(R Z6754 u28 28),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z631,Z4278,Z631,Z631⟩,⟨Z1392,(R Z5009 u120 120),Z1392,Z1392⟩,⟨(R Z2188 u108 108),Z5769,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z6910 u99 99),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R Z7265 u99 99),(R u65 Z34 65)⟩,⟨(R u84 Z902 84),Z4558,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1654,Z5364,Z1654,Z1654⟩,⟨(R u127 Z2437 127),(R Z6062 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z295,Z3800,(R Z7716 u99 99),Z295⟩,⟨Z1076,(R (R Z4745 u76 76) u114 114),Z1076,Z1076⟩,⟨Z1860,Z5538,Z1860,Z1860⟩,⟨(R Z2691 u20 20),Z6514,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z456,Z4083,Z456,Z456⟩,⟨(R u57 Z1248 57),(R Z4868 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2019 71),(R Z5690 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6813,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 Z680 80),Z4334,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5042 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 Z2243 44),Z5794,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3323,(R Z6964 u99 99),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R Z7357 u28 28),(R u65 Z66 65)⟩,⟨Z954,(R Z4612 u120 120),Z954,Z954⟩,⟨Z1729,(R Z5400 u120 120),Z1729,Z1729⟩,⟨(R u80 Z2500 80),(R Z6142 u99 99),(R u80 Z2500 80),(R u80 Z2500 80)⟩⟩,⟨⟨(R u71 Z319 71),Z3862,(R Z7780 u99 99),(R u71 Z319 71)⟩,⟨Z1116,(R Z4790 u76 76),Z1116,Z1116⟩,⟨Z1905,(R Z5573 u114 114),Z1905,Z1905⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6634 u99 99),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z489 u76 76),Z4199,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1317,(R (R Z4890 u76 76) u114 114),Z1317,Z1317⟩,⟨(R Z2077 u120 120),(R Z5719 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3046 121),(R Z6856 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4383,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1535 126),(R Z5232 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2259 44),Z5819,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3376,(R Z7009 u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3661,Z7520,(R Z162 u20 20)⟩,⟨(R u84 Z1010 84),Z4666,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1763 u114 114),Z5450,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2584 u58 58),(R Z6362 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4002 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R (R Z4820 u76 76) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u54 Z1940 54),(R Z5619 u114 114),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2832,Z6723,Z2832,Z2832⟩⟩,⟨⟨(R Z544 u76 76),(R Z4231 u114 114),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1372,(R Z4946 u114 114),Z1372,Z1372⟩,⟨(R u121 Z2121 121),(R Z5744 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3123 u108 108),Z6888,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u80 Z788 80),Z4434,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1581,Z5275,Z1581,Z1581⟩,⟨Z2330,(R Z5850 u120 120),Z2330,Z2330⟩,⟨Z3425,(R Z7058 u28 28),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R Z7208 u99 99),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4515,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1633,Z5313,Z1633,Z1633⟩,⟨Z2402,(R Z6002 u99 99),Z2402,Z2402⟩⟩,⟨⟨Z269,Z3750,(R Z7633 u28 28),Z269⟩,⟨Z1051,(R Z4712 u120 120),Z1051,Z1051⟩,⟨(R u44 Z1829 44),(R Z5491 u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2666,Z6450,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z418 65),(R Z4044 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1209 84),(R Z4854 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1986 7),(R Z5669 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),Z6761,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z644,(R Z4291 u114 114),Z644,Z644⟩,⟨(R u84 Z1425 84),Z5014,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2198 44),(R Z5774 u114 114),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6921,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,Z7309,(R u1 Z38 1)⟩,⟨Z917,(R Z4567 u114 114),Z917,Z917⟩,⟨(R u1 Z1672 1),Z5373,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2441 127),Z6078,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z303 7),Z3823,(R Z7743 u28 28),(R u7 Z303 7)⟩,⟨Z1088,(R Z4768 u76 76),Z1088,Z1088⟩,⟨(R Z1867 u99 99),(R Z5545 u114 114),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u84 Z2712 84),(R Z6538 u28 28),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z462,Z4091,Z462,Z462⟩,⟨(R u121 Z1271 121),(R Z4872 u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2044,(R (R Z5695 u114 114) u120 120),Z2044,Z2044⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6822 u99 99),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z684,(R Z4346 u114 114),Z684,Z684⟩,⟨Z1476,(R Z5048 u120 120),Z1476,Z1476⟩,⟨(R u44 Z2247 44),Z5800,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3331,Z6973,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,Z7383,(R u65 Z70 65)⟩,⟨(R u84 Z998 84),(R Z4627 u114 114),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1738,(R Z5406 u114 114),Z1738,Z1738⟩,⟨(R u121 Z2544 121),Z6166,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3875,Z7810,(R u71 Z324 71)⟩,⟨(R Z1126 u118 118),(R (R Z4796 u76 76) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1919,(R Z5581 u120 120),Z1919,Z1919⟩,⟨(R Z2771 u125 125),Z6654,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z493,Z4210,Z493,Z493⟩,⟨Z1336,(R Z4896 u76 76),Z1336,Z1336⟩,⟨(R Z2081 u120 120),Z5727,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z6863 u99 99),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z725 7),Z4388,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1542 126),Z5248,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u44 Z2264 44),(R (R Z5825 u114 114) u120 120),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3384,(R Z7020 u99 99),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3689,(R Z7547 u99 99),(R Z166 u20 20)⟩,⟨(R u84 Z1014 84),(R Z4676 u114 114),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1787,(R Z5461 u120 120),Z1787,Z1787⟩,⟨Z2623,Z6378,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z344 7),(R Z4010 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R Z4828 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1954,(R Z5626 u114 114),Z1954,Z1954⟩,⟨(R Z2851 u63 63),Z6734,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4243 u120 120),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1377,(R Z4960 u114 114),Z1377,Z1377⟩,⟨(R u121 Z2128 121),(R Z5750 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),Z6892,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 Z800 80),(R Z4446 u114 114),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u127 Z1586 127),(R Z5282 u120 120),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2342 u125 125),(R (R Z5857 u114 114) u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3441,(R Z7108 u28 28),Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39349 ok39349)
