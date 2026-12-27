import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s32481 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98959939239960) (lf 90117) (lf 90117)) (node (lf 11879620745) (lf 864790091347263540) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082829) (lf 1144030862041186388) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105537) (lf 6272523563778688778248) (lf 2105537) (lf 2105537))) (node (node (lf 112711552835717) (lf 123152148201496) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369129474381430800) (lf 954863182198407222) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12618104419007622332438) (lf 1130525561388253192) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277089) (lf 828744804740546580) (lf 3277089) (lf 3277089))) (node (node (lf 118209782145171) (lf 864776897476165660) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814629402) (lf 116555346772026) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 193520556818512) (lf 138001058578458) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375445) (lf 8781505956480817807402) (lf 3375445) (lf 3375445))) (node (node (lf 35736342732817) (lf 94565114003500) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161633475) (lf 963882476215304264) (lf 14161633475) (lf 14161633475)) (node (lf 974899) (lf 1130525563669954602) (lf 974899) (lf 974899)) (lf 85769020735495))) (node (node (node (lf 1597603) (lf 100062672109592) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 9371864822732938641460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 1008926170412744794) (lf 7449731147) (lf 7449731147)) (node (lf 3547567) (lf 7674584199774221926408) (lf 3547567) (lf 3547567))) (node (node (lf 3288473609) (lf 774704902646890524) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 963870382661222454) (lf 12282388643) (lf 12282388643)) (node (lf 1835220) (lf 1130514566540247052) (lf 1835220) (lf 1835220)) (node (lf 3260721) (lf 6272631657866327261206) (lf 3260721) (lf 3260721))) (node (node (lf 10404369013426366930954) (lf 9371864809538799108124) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 69823350956079) (lf 6845923386) (lf 69823350956079) (lf 69823350956079)) (node (lf 9445746397716005126304) (lf 1130507970812559392) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375457) (lf 1071971072872398928) (lf 3375457) (lf 3375457))) (node (node (lf 1335331) (lf 954857686116761644) (lf 1335331) (lf 1335331)) (node (lf 116561924366468) (lf 117654858416200) (lf 116561924366468) (lf 116561924366468)) (node (lf 1859763) (lf 1130534360165761072) (lf 1859763) (lf 1859763)) (lf 116553870163979))) (node (node (node (lf 13221568645) (lf 105559827677208) (lf 13221568645) (lf 13221568645)) (node (lf 3288702989) (lf 1008905279289163828) (lf 3288702989) (lf 3288702989)) (node (lf 6107603027) (lf 139646433312868) (lf 6107603027) (lf 6107603027)) (node (lf 3244303) (lf 1071957875511640072) (lf 3244303) (lf 3244303))) (node (node (lf 7748434236364146507923) (lf 810733701679185948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 100062672502838) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853197) (lf 1130507970007253012) (lf 14832853197) (lf 14832853197)) (node (lf 3244351) (lf 828753601639006240) (lf 3244351) (lf 3244351))) (node (node (lf 88521223397517) (lf 1008892085283848220) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441187619047604256) (lf 7896125303430559924288) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7449960523) (lf 138001058660388) (lf 7449960523) (lf 7449960523)) (lf 3506547)) (node (node (lf 55528894275619) (lf 94565114363948) (lf 55528894275619) (lf 55528894275619)) (node (lf 40136939708425) (lf 7114375240) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114783959) (lf 1103496270666399806) (lf 17114783959) (lf 17114783959)) (lf 7114129415))) (node (node (node (lf 79791760533807327459983364) (lf 112156897542168) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 100062269489206) (lf 3288719399) (lf 3288719399)) (node (lf 186922681647172) (lf 1103475376321282056) (lf 186922681647172) (lf 186922681647172)) (node (lf 3490073) (lf 8191020978444014092300) (lf 3490073) (lf 3490073))) (node (node (lf 99516339626117) (lf 85766739279900) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 112155286896698) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451407) (lf 1130507970141470742) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227975) (lf 7305793448880598712356) (lf 3227975) (lf 3227975))) (node (node (lf 8117414157133615890572) (lf 7822230229749414133804) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595480224) (lf 981890278997311552) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61030076833839) (lf 1103489671985922086) (lf 61030076833839) (lf 61030076833839)) (lf 3506559)) (node (node (lf 10847144907794593103878) (lf 864790088797077556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 112157031956556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007229) (lf 1130525565549002822) (lf 2007229) (lf 2007229)) (lf 85766739034136)))) (node (node (node (node (lf 286727) (lf 981883680853491736) (lf 286727) (lf 286727)) (node (lf 1351817) (lf 918833285130944564) (lf 1351817) (lf 1351817)) (node (lf 121510062301325) (lf 981902373625217110) (lf 121510062301325) (lf 121510062301325)) (node (lf 3195139) (lf 828744803935240200) (lf 3195139) (lf 3195139))) (node (node (lf 112161729912964) (lf 6845923352) (lf 112161729912964) (lf 112161729912964)) (node (lf 1581233) (lf 100062672257078) (lf 1581233) (lf 1581233)) (node (lf 14967038151) (lf 1130488178260787212) (lf 14967038151) (lf 14967038151)) (node (lf 3211559) (lf 6493992585651732906004) (lf 3211559) (lf 3211559))) (node (node (lf 13745439023113) (lf 954848888547246108) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 117654455763002) (lf 12953559213) (lf 12953559213)) (node (lf 193520556703776) (lf 1130514567479771162) (lf 193520556703776) (lf 193520556703776)) (node (lf 3539285) (lf 882809992917844030) (lf 3539285) (lf 3539285))) (node (node (lf 53328528744465) (lf 864785693569187884) (lf 53328528744465) (lf 53328528744465)) (node (lf 46734412161093) (lf 112157300195400) (lf 46734412161093) (lf 46734412161093)) (node (lf 1666396739890462770) (lf 1130507971886301232) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 94564711235591))) (node (node (node (lf 1409359877) (lf 4832313368) (lf 1409359877) (lf 1409359877)) (node (lf 1409195) (lf 954862084163272756) (lf 1409195) (lf 1409195)) (node (lf 1712209) (lf 1144034160576069722) (lf 1712209) (lf 1712209)) (node (lf 3227913) (lf 7674593206973476683784) (lf 3227913) (lf 3227913))) (node (node (lf 5436219409) (lf 774704904928591900) (lf 5436219409) (lf 5436219409)) (node (lf 169328347856932) (lf 981884781036519478) (lf 169328347856932) (lf 169328347856932)) (node (lf 1558297154224275530) (lf 1130534357749841932) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424565) (lf 828759098526138390) (lf 3424565) (lf 3424565))) (node (node (lf 120407060603027) (lf 954848890023739420) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216672815) (lf 7114375226) (lf 69823216672815) (lf 69823216672815)) (node (lf 6913024035) (lf 1130512368859136032) (lf 6913024035) (lf 6913024035)) (lf 3514795)) (node (node (lf 11208532131) (lf 963864884968865836) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 119853479051336) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007221) (lf 138001998348358) (lf 2007221) (lf 2007221)) (lf 8053538823))) (node (node (node (lf 11074183301) (lf 1144019866924613656) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 98963160858676) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586579) (lf 1103458883646619656) (lf 6107586579) (lf 6107586579)) (node (lf 3178773) (lf 5534689831825006821388) (lf 3178773) (lf 3178773))) (node (node (lf 46732801122323) (lf 819740897981153308) (lf 46732801122323) (lf 46732801122323)) (node (lf 30239992635415) (lf 1144014369366933558) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101304989) (lf 1130525562193559572) (lf 15101304989) (lf 15101304989)) (node (lf 3375425) (lf 855785095008075808) (lf 3375425) (lf 3375425))) (node (node (lf 88521223348365) (lf 85768752889884) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691421857) (lf 918839884214009920) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181262891) (lf 1103490771363348516) (lf 7181262891) (lf 7181262891)) (lf 3424633)) (node (node (lf 10773348923200854310916) (lf 819754092120686644) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1477220814650114056) (lf 8265096220299510841420) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 25233924214) (lf 1103490773510832196) (lf 25233924214) (lf 25233924214)) (lf 6845923339))) (node (node (node (lf 1122436) (lf 116554944118808) (lf 1122436) (lf 1122436)) (node (lf 4228243499) (lf 1144014369366425654) (lf 4228243499) (lf 4228243499)) (node (lf 14295916741) (lf 134702523547656) (lf 14295916741) (lf 14295916741)) (node (lf 3244315) (lf 6493929530858903093260) (lf 3244315) (lf 3244315))) (node (node (lf 810733704834072708) (lf 1008892084880883740) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 123151745351738) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913288357932668993614) (lf 1130512368188047382) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3457353) (lf 828759099599880230) (lf 3457353) (lf 3457353))) (node (node (lf 1826977) (lf 9371756731943835041836) (lf 1826977) (lf 1826977)) (node (lf 4765294659) (lf 1008911876761583680) (lf 4765294659) (lf 4765294659)) (node (lf 69826438291503) (lf 1103496269055787046) (lf 69826438291503) (lf 69826438291503)) (lf 98959536357383)) (node (node (lf 12215181474) (lf 1008905279020417076) (lf 12215181474) (lf 12215181474)) (node (lf 14631403723) (lf 112158239965260) (lf 14631403723) (lf 14631403723)) (node (lf 69826438225983) (lf 1130517869235929162) (lf 69826438225983) (lf 69826438225983)) (lf 85768618082328)))) (node (node (node (node (lf 548883) (lf 98963160465432) (lf 548883) (lf 548883)) (node (lf 1515657) (lf 98963160629300) (lf 1515657) (lf 1515657)) (node (lf 990904631520952460) (lf 117654590095446) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3260675) (lf 7231844327605877866504) (lf 3260675) (lf 3260675))) (node (node (lf 385035) (lf 7114375192) (lf 385035) (lf 385035)) (node (lf 3557187619) (lf 918834386655871030) (lf 3557187619) (lf 3557187619)) (node (lf 14430036119) (lf 1130496974353940492) (lf 14430036119) (lf 14430036119)) (node (lf 3162411) (lf 828759098391920660) (lf 3162411) (lf 3162411))) (node (node (lf 1261021641035644936) (lf 85768618442780) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12684992669) (lf 119853479051322) (lf 12684992669) (lf 12684992669)) (node (lf 15101321377) (lf 1103472079396962336) (lf 15101321377) (lf 15101321377)) (node (lf 3359067) (lf 891820490707484740) (lf 3359067) (lf 3359067))) (node (node (lf 10625756950164750401552) (lf 94564711465004) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 97926090784102505085681668) (lf 1008922871206674504) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2007219) (lf 1130512369932877872) (lf 2007219) (lf 2007219)) (lf 864791188308672523))) (node (node (node (lf 2483134469) (lf 6711361560) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 963869283015376948) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 1144034160576233562) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178765) (lf 7231916385199915925512) (lf 3178765) (lf 3178765))) (node (node (lf 5570207763) (lf 810733698726395932) (lf 5570207763) (lf 5570207763)) (node (lf 101716973740181) (lf 9371927874227233570870) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765570287405265141786) (lf 1103469879568367636) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3408183) (lf 8191246163922941165590) (lf 3408183) (lf 3408183))) (node (node (lf 18143888236557) (lf 963856088875843612) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732696719070832541742) (lf 139646433427514) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 6778806309) (lf 1103503965234642976) (lf 6778806309) (lf 6778806309)) (lf 3457383)) (node (node (lf 11476983971) (lf 981879283881033772) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 123152013983816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121147479) (lf 138003608961118) (lf 8121147479) (lf 8121147479)) (lf 105560230330375))) (node (node (node (lf 188423) (lf 119852807815192) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 98964100431924) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 1130485978969063432) (lf 14295916691) (lf 14295916691)) (node (lf 3162391) (lf 6124985642184786214924) (lf 3162391) (lf 3162391))) (node (node (lf 29139004465157) (lf 8043600157037493141532) (lf 29139004465157) (lf 29139004465157)) (node (lf 11437512784544503578662) (lf 963875879145439290) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 1130491477466808342) (lf 1826911) (lf 1826911)) (node (lf 3522881) (lf 936849888300892192) (lf 3522881) (lf 3522881))) (node (node (lf 121506840682637) (lf 85769021341724) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197744801) (lf 954868680830386240) (lf 141300197744801) (lf 141300197744801)) (node (lf 876621) (lf 1130525563267301412) (lf 876621) (lf 876621)) (lf 3539321)) (node (node (lf 12148121765) (lf 7822239241346715402292) (lf 12148121765) (lf 12148121765)) (node (lf 50032947060803) (lf 9371900864724097204300) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056411) (lf 1130525565414785092) (lf 2056411) (lf 2056411)) (lf 139646433263623))) (node (node (node (lf 614411) (lf 1144030862041055256) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 8043645207327418089526) (lf 7449600047) (lf 7449600047)) (node (lf 14295802005) (lf 1130511267736879112) (lf 14295802005) (lf 14295802005)) (node (lf 3375389) (lf 828753600296828940) (lf 3375389) (lf 3375389))) (node (node (lf 954862087519248516) (lf 85769960505372) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106115288719541) (lf 139646433034298) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321435) (lf 1103503964563554326) (lf 15101321435) (lf 15101321435)) (node (lf 3244363) (lf 909828290939273254) (lf 3244363) (lf 3244363))) (node (node (lf 1564823) (lf 819749697295401004) (lf 1564823) (lf 1564823)) (node (lf 6644392003) (lf 105560230625344) (lf 6644392003) (lf 6644392003)) (node (lf 1958065) (lf 1130534359494672422) (lf 1958065) (lf 1958065)) (lf 123151744958471)) (node (node (lf 1368229) (lf 98964100038708) (lf 1368229) (lf 1368229)) (node (lf 44535388921869) (lf 981901275053113428) (lf 44535388921869) (lf 44535388921869)) (node (lf 9445881521099734106334) (lf 1130534361910591562) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 1144000075715018776)))) (node (node (node (node (lf 1335429) (lf 864791188308672536) (lf 1335429) (lf 1335429)) (node (lf 58827026571307) (lf 7896125296833490157620) (lf 58827026571307) (lf 58827026571307)) (node (lf 6376005711) (lf 117654858547286) (lf 6376005711) (lf 6376005711)) (node (lf 3326211) (lf 6493992579054663139336) (lf 3326211) (lf 3326211))) (node (node (lf 2214731789) (lf 139646433427480) (lf 2214731789) (lf 2214731789)) (node (lf 3959840787) (lf 954863183272247350) (lf 3959840787) (lf 3959840787)) (node (lf 15034138836) (lf 1130507969470382092) (lf 15034138836) (lf 15034138836)) (node (lf 3326251) (lf 936849887495585812) (lf 3326251) (lf 3326251))) (node (node (lf 50031738724379) (lf 8043699236229295472668) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244527) (lf 123152013983802) (lf 35738356244527) (lf 35738356244527)) (node (lf 17248821457) (lf 1103478676466827296) (lf 17248821457) (lf 17248821457)) (node (lf 3244383) (lf 999907981276201030) (lf 3244383) (lf 3244383))) (node (node (lf 15100813469) (lf 918828888695078956) (lf 15100813469) (lf 15100813469)) (node (lf 116561924366530) (lf 1144030862041055304) (lf 116561924366530) (lf 116561924366530)) (node (lf 2023603) (lf 1130517867491098672) (lf 2023603) (lf 2023603)) (lf 100062672109579))) (node (node (node (lf 4630814725) (lf 139646432919576) (lf 4630814725) (lf 4630814725)) (node (lf 3020251173) (lf 981883681659109428) (lf 3020251173) (lf 3020251173)) (node (lf 15101206733) (lf 123153356243040) (lf 15101206733) (lf 15101206733)) (node (lf 3293453) (lf 882806691161735176) (lf 3293453) (lf 3293453))) (node (node (lf 10403094675) (lf 7822230220953321111580) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 100062404050998) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029609626) (lf 1130496974890811412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391803) (lf 828753601236353050) (lf 3391803) (lf 3391803))) (node (node (lf 1279039888305635348) (lf 981870487788011548) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 17114325175) (lf 105559827742784) (lf 17114325175) (lf 17114325175)) (node (lf 61029808136231) (lf 1130494776941264932) (lf 61029808136231) (lf 61029808136231)) (lf 3359091)) (node (node (lf 15235113123) (lf 94564845912108) (lf 15235113123) (lf 15235113123)) (node (lf 14362927298) (lf 6845923400) (lf 14362927298) (lf 14362927298)) (node (lf 8523800631) (lf 1130511271360757822) (lf 8523800631) (lf 8523800631)) (lf 117653516124167))) (node (node (node (lf 13745036271621) (lf 139646433034264) (lf 13745036271621) (lf 13745036271621)) (node (lf 846773498580123788) (lf 918834384642457654) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569923) (lf 1103472077786349576) (lf 14698569923) (lf 14698569923)) (node (lf 3293463) (lf 7231790286609372577804) (lf 3293463) (lf 3293463))) (node (node (lf 83418980732527781374738436) (lf 819740901202378780) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015777091735) (lf 105559961894970) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701911) (lf 1103478675795738646) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227973) (lf 828753601907441700) (lf 3227973) (lf 3227973))) (node (node (lf 8117288054694580748428) (lf 1144000075715772444) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197630113) (lf 963875880085143616) (lf 141300197630113) (lf 141300197630113)) (node (lf 630829) (lf 1130500274633703462) (lf 630829) (lf 630829)) (lf 3359103)) (node (node (lf 810742502000967812) (lf 819754094939258932) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979607107) (lf 981896876067078220) (lf 58829979607107) (lf 58829979607107)) (node (lf 2105589) (lf 1130514570432561222) (lf 2105589) (lf 2105589)) (lf 810733698323546136))) (node (node (node (lf 81000833945388945089052676) (lf 119853881704472) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215908654132681342992) (lf 864791191127326774) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641470487) (lf 1130514566271811592) (lf 52232641470487) (lf 52232641470487)) (node (lf 3522845) (lf 882806691430170636) (lf 3522845) (lf 3522845))) (node (node (lf 10256632912558071889926) (lf 7822284264148849655836) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105565532897460) (lf 112157300195386) (lf 105565532897460) (lf 105565532897460)) (node (lf 17114587351) (lf 1130493676758532122) (lf 17114587351) (lf 17114587351)) (node (lf 3178833) (lf 7305793449980110340134) (lf 3178833) (lf 3178833))) (node (node (lf 1318945) (lf 918828887084318764) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 105561170198592) (lf 15235326147) (lf 15235326147)) (node (lf 1712305) (lf 1130511270018580522) (lf 1712305) (lf 1712305)) (lf 8053260299)) (node (node (lf 12416508041) (lf 7822284277342989189172) (lf 12416508041) (lf 12416508041)) (node (lf 5436448837) (lf 9371954912317672259668) (lf 5436448837) (lf 5436448837)) (node (lf 2105599) (lf 1103512765488545886) (lf 2105599) (lf 2105599)) (lf 94564711235608))))) (node (node (node (node (node (lf 155653) (lf 864790088797028376) (lf 155653) (lf 155653)) (node (lf 1450149) (lf 864790091615698996) (lf 1450149) (lf 1450149)) (node (lf 112713566560397) (lf 116556286476372) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248821441) (lf 6493884492663606050824) (lf 17248821441) (lf 17248821441))) (node (node (lf 112711552966797) (lf 123152416636952) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460909) (lf 981884780365283382) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856248573974) (lf 1103512759717183496) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3178789) (lf 828747003763834900) (lf 3178789) (lf 3178789))) (node (node (lf 14429905047) (lf 864776898415689756) (lf 14429905047) (lf 14429905047)) (node (lf 1414164371814563866) (lf 116556286296122) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 193520556818464) (lf 1130507970409906202) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391829) (lf 7305793455477668479024) (lf 3391829) (lf 3391829))) (node (node (lf 53328528777233) (lf 1144008871808286764) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235375299) (lf 981896874993221704) (lf 15235375299) (lf 15235375299)) (node (lf 811091) (lf 1130534359763107882) (lf 811091) (lf 811091)) (lf 94561892663303))) (node (node (node (lf 106663500726404) (lf 100063611633688) (lf 106663500726404) (lf 106663500726404)) (node (lf 90068884532267570048622602) (lf 8043735278220454035508) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 1008926171352268890) (lf 6375989319) (lf 6375989319)) (node (lf 3383707) (lf 828753600028393480) (lf 3383707) (lf 3383707))) (node (node (lf 5435957257) (lf 7895981168451274506268) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 963870382929657910) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 1103496267310956556) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 6493992586751244533782) (lf 3309873) (lf 3309873))) (node (node (lf 10404369013426299748362) (lf 8043735265026314502172) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 34638576148527) (lf 7114358842) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913040483) (lf 1103489671583268896) (lf 6913040483) (lf 6913040483)) (node (lf 3408225) (lf 7305793463174249873470) (lf 3408225) (lf 3408225))) (node (node (lf 2617548835) (lf 9371900847131911159852) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 117655797940296) (lf 1630279) (lf 1630279)) (node (lf 1728691) (lf 138001461477438) (lf 1728691) (lf 1728691)) (lf 6711361547))) (node (node (node (lf 10000375941) (lf 105559961894936) (lf 10000375941) (lf 10000375941)) (node (lf 3020201997) (lf 1008905279691817012) (lf 3020201997) (lf 3020201997)) (node (lf 6107619411) (lf 139646433427556) (lf 6107619411) (lf 6107619411)) (node (lf 3260687) (lf 7231979435594699227144) (lf 3260687) (lf 3260687))) (node (node (lf 1220629) (lf 810733701947621404) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 1144014369366786102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832853149) (lf 1103489670777962516) (lf 14832853149) (lf 14832853149)) (node (lf 3277119) (lf 828759099197227040) (lf 3277119) (lf 3277119))) (node (node (lf 86322065875085) (lf 1008892085552283676) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 8265060184905422045248) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449960491) (lf 1130507971080994852) (lf 7449960491) (lf 7449960491)) (lf 3252619)) (node (node (lf 29140078338053) (lf 94566053920812) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120453641) (lf 8053932104) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114783927) (lf 1130517868430622782) (lf 17114783927) (lf 17114783927)) (lf 112157300195335))) (node (node (node (lf 9740205138888510980100) (lf 112157300195352) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 100062403706934) (lf 4228259887) (lf 4228259887)) (node (lf 186922681647124) (lf 1130496974085505032) (lf 186922681647124) (lf 186922681647124)) (node (lf 3522841) (lf 8781316788803793485836) (lf 3522841) (lf 3522841))) (node (node (lf 117108525670533) (lf 918820090991296540) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 116553870278714) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364418639) (lf 1103489670912180246) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260743) (lf 7674728330355460833316) (lf 3260743) (lf 3260743))) (node (node (lf 1319067) (lf 810742497637990444) (lf 1319067) (lf 1319067)) (node (lf 9445602264933327044768) (lf 981890279936835648) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826438324303) (lf 1130511269750145062) (lf 69826438324303) (lf 69826438324303)) (lf 3539327)) (node (node (lf 10847144912193109417990) (lf 98960878813236) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410282221763) (lf 112157300392012) (lf 120410282221763) (lf 120410282221763)) (node (lf 1810621) (lf 1103512763877933126) (lf 1810621) (lf 1810621)) (lf 954848888546885656)))) (node (node (node (node (lf 155659) (lf 1008905279020367896) (lf 155659) (lf 155659)) (node (lf 12416589961) (lf 963869282075738164) (lf 12416589961) (lf 12416589961)) (node (lf 990906280989769924) (lf 981902374564741206) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3219847) (lf 828747002958528520) (lf 3219847) (lf 3219847))) (node (node (lf 139271) (lf 7114358808) (lf 139271) (lf 139271)) (node (lf 1466419) (lf 100063611781174) (lf 1466419) (lf 1466419)) (node (lf 16577716439) (lf 1130491476795719692) (lf 16577716439) (lf 16577716439)) (node (lf 3227943) (lf 828753600833699860) (lf 3227943) (lf 3227943))) (node (node (lf 18143619768329) (lf 963856087936204828) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559197) (lf 117654858416186) (lf 12953559197) (lf 12953559197)) (node (lf 15101321437) (lf 1130517866014703642) (lf 15101321437) (lf 15101321437)) (node (lf 3359063) (lf 891817192172601406) (lf 3359063) (lf 3359063))) (node (node (lf 53330676293657) (lf 9371810775139363586092) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530505183301) (lf 112158239719496) (lf 55530505183301) (lf 55530505183301)) (node (lf 2023669) (lf 1103489672657010736) (lf 2023669) (lf 2023669)) (lf 1144008871808172039))) (node (node (node (lf 2483101701) (lf 116553870163992) (lf 2483101701) (lf 2483101701)) (node (lf 11544125602) (lf 954862085102796852) (lf 11544125602) (lf 11544125602)) (node (lf 53331750412361) (lf 1144034160576086106) (lf 53331750412361) (lf 53331750412361)) (node (lf 3260681) (lf 6494019600652427411464) (lf 3260681) (lf 3260681))) (node (node (lf 1204243) (lf 774704905868115996) (lf 1204243) (lf 1204243)) (node (lf 169328347856916) (lf 981884781170737206) (lf 169328347856916) (lf 169328347856916)) (node (lf 1558297154224275482) (lf 1103464382010146836) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3506485) (lf 855785094336987158) (lf 3506485) (lf 3506485))) (node (node (lf 119857237680274) (lf 954848890963263516) (lf 119857237680274) (lf 119857237680274)) (node (lf 11732417495893935570990) (lf 139646433280058) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 7181459523) (lf 1130514567882424352) (lf 7181459523) (lf 7181459523)) (lf 3539297)) (node (node (lf 11476967587) (lf 963864885371519020) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 119853881704520) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023543) (lf 138002266783818) (lf 2023543) (lf 2023543)) (lf 8053538827))) (node (node (node (lf 13221666949) (lf 112155286896664) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059277) (lf 98964100382772) (lf 103915460059277) (lf 103915460059277)) (node (lf 14430150867) (lf 1130480481410842632) (lf 14430150867) (lf 14430150867)) (node (lf 3195157) (lf 5682263784414951669772) (lf 3195157) (lf 3195157))) (node (node (lf 29139004497941) (lf 7084369465202851627036) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307581975) (lf 105557948629050) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804045) (lf 1130534358286712852) (lf 14832804045) (lf 14832804045)) (node (lf 3408193) (lf 882806692772347936) (lf 3408193) (lf 3408193))) (node (node (lf 103914654638229) (lf 85769021325340) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691389105) (lf 9371864829330008408128) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030076801067) (lf 1130512369127571492) (lf 61030076801067) (lf 61030076801067)) (lf 3449251)) (node (node (lf 11611185315) (lf 7084369478396991160372) (lf 11611185315) (lf 11611185315)) (node (lf 1477224663142154248) (lf 954875277900152908) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 25233924214) (lf 1103492972534120516) (lf 25233924214) (lf 25233924214)) (lf 7114358791))) (node (node (node (lf 106507) (lf 116555078336536) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 864791188845625398) (lf 7449468971) (lf 7449468971)) (node (lf 14295916693) (lf 138001058430984) (lf 14295916693) (lf 14295916693)) (node (lf 3277083) (lf 6272586616372495335436) (lf 3277083) (lf 3277083))) (node (node (lf 954848892909928580) (lf 85768618328092) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 6711476282) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913288357382577635406) (lf 1130514567211335702) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3490121) (lf 855785095410728998) (lf 3490121) (lf 3490121))) (node (node (lf 1269911) (lf 819749694074175532) (lf 1269911) (lf 1269911)) (node (lf 5033730115) (lf 1008911877701107776) (lf 5033730115) (lf 5033730115)) (node (lf 13503516619794991923246) (lf 1130517866820010022) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 105557411430407)) (node (node (lf 11879637157) (lf 98962757861428) (lf 11879637157) (lf 11879637157)) (node (lf 14631395522) (lf 1144026463994724428) (lf 14631395522) (lf 14631395522)) (node (lf 1720444884563640414) (lf 1103503968053215306) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 85768752300056)))) (node (node (node (node (lf 548899) (lf 98964099989528) (lf 548899) (lf 548899)) (node (lf 828759099600830600) (lf 98964100153396) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 990906280989720716) (lf 117654858530902) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3285391) (lf 7305631303900850290696) (lf 3285391) (lf 3285391))) (node (node (lf 647175) (lf 8053899288) (lf 647175) (lf 647175)) (node (lf 3557187603) (lf 918834387595395126) (lf 3557187603) (lf 3557187603)) (node (lf 16577650839) (lf 1130500272888872972) (lf 16577650839) (lf 16577650839)) (node (lf 3195179) (lf 855785094202769428) (lf 3195179) (lf 3195179))) (node (node (lf 1261025489527685128) (lf 85769021095964) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 864795044384964764) (lf 119853881704506) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101305041) (lf 1130493677161185312) (lf 15101305041) (lf 15101305041)) (node (lf 3391835) (lf 909834889216999492) (lf 3391835) (lf 3391835))) (node (node (lf 10625756967207516209168) (lf 94565114118188) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 97926681115941660810297348) (lf 116554944118856) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056439) (lf 1103492971191943216) (lf 2056439) (lf 2056439)) (lf 100062269456391))) (node (node (node (lf 4630618117) (lf 6845579288) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 963869283418030132) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396576851988690042896) (lf 123152416669792) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3195149) (lf 7305703361494888349704) (lf 3195149) (lf 3195149))) (node (node (lf 1812127763) (lf 7084360458003596869660) (lf 1812127763) (lf 1812127763)) (node (lf 103915996995733) (lf 1008906378800791606) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610245001371) (lf 1130491477332590612) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424567) (lf 8191264178321450680342) (lf 3424567) (lf 3424567))) (node (node (lf 15944730714125) (lf 963856089278496796) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575607) (lf 963875879145504832) (lf 12953575607) (lf 12953575607)) (node (lf 55531981545509) (lf 1130525562998865952) (lf 55531981545509) (lf 55531981545509)) (lf 3285391)) (node (node (lf 12013854883) (lf 981879284820557868) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 123152416637000) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147447) (lf 134706147819630) (lf 8121147447) (lf 8121147447)) (lf 105560230330379))) (node (node (node (lf 319495) (lf 6711476248) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 1144013269855191092) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 1130488177992351752) (lf 14698602707) (lf 14698602707)) (node (lf 3211543) (lf 6493920523659648335884) (lf 3211543) (lf 3211543))) (node (node (lf 46732801187861) (lf 8264961085922410414108) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 981890277923356730) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034775) (lf 1130493676490096662) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 7305793446681575456800) (lf 3547567) (lf 3547567))) (node (node (lf 103914386137229) (lf 1144000075715624988) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557105825) (lf 954868681233039424) (lf 106115557105825) (lf 106115557105825)) (node (lf 876589) (lf 1130534359360454692) (lf 876589) (lf 876589)) (lf 3187075)) (node (node (lf 11611185285) (lf 7896026217641687826484) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 963882477154910284) (lf 58829979623499) (lf 58829979623499)) (node (lf 2105595) (lf 1103512763743715396) (lf 2105595) (lf 2105595)) (lf 139646433263627))) (node (node (node (lf 1155085) (lf 117654858416152) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 8265006136212335362102) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 1103490769484300296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3391773) (lf 7453232280287582666764) (lf 3391773) (lf 3391773))) (node (node (lf 1237015) (lf 1144000075715264540) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 954875276826345530) (lf 12416639157) (lf 12416639157)) (node (lf 140202833862871) (lf 1130525562327777302) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260747) (lf 936849888703545382) (lf 3260747) (lf 3260747))) (node (node (lf 1826967) (lf 9371765739143089799212) (lf 1826967) (lf 1826967)) (node (lf 13356277955) (lf 105561170149440) (lf 13356277955) (lf 13356277955)) (node (lf 17248936113) (lf 1130500274902138922) (lf 17248936113) (lf 17248936113)) (lf 123151744958475)) (node (node (lf 12416589991) (lf 1144013269854797876) (lf 12416589991) (lf 12416589991)) (node (lf 5167996997) (lf 9371927890719907987540) (lf 5167996997) (lf 5167996997)) (node (lf 9445881521099734106302) (lf 1103503968455868496) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 864785690750451736)))) (node (node (node (node (lf 1597573) (lf 100060390408216) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 8043699249423435006004) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 117655798104150) (lf 7449747535) (lf 7449747535)) (node (lf 3350935) (lf 828752500516749320) (lf 3350935) (lf 3350935))) (node (node (lf 3288473613) (lf 6641602571436743295004) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 954863183674900534) (lf 12282405043) (lf 12282405043)) (node (lf 15034138836) (lf 1130511268005314572) (lf 15034138836) (lf 15034138836)) (node (lf 3178801) (lf 999900282278887444) (lf 3178801) (lf 3178801))) (node (node (lf 50031738707987) (lf 918820092602056732) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823350956091) (lf 123152416636986) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101206689) (lf 1130500274231050272) (lf 15101206689) (lf 15101206689)) (node (lf 3277151) (lf 1071965575314260038) (lf 3277151) (lf 3277151))) (node (node (lf 15101075617) (lf 918828889097732140) (lf 15101075617) (lf 15101075617)) (node (lf 954875284410613892) (lf 981902372551442504) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056403) (lf 1103503966308384816) (lf 2056403) (lf 2056403)) (lf 1144014369366392843))) (node (node (node (lf 9463472261) (lf 105557948629016) (lf 9463472261) (lf 9463472261)) (node (lf 3020251149) (lf 981883681927544884) (lf 3020251149) (lf 3020251149)) (node (lf 15034097868) (lf 1144037459111116896) (lf 15034097868) (lf 15034097868)) (node (lf 3326221) (lf 891813890416492552) (lf 3326221) (lf 3326221))) (node (node (lf 12013707411) (lf 8043591149838238384156) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 100062672486454) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224362949183415074970) (lf 1130500273425743892) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440955) (lf 891813891624452122) (lf 3440955) (lf 3440955))) (node (node (lf 1279039888305635340) (lf 981870488727535644) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 139650863194294) (lf 105560230395968) (lf 139650863194294) (lf 139650863194294)) (node (lf 13208400242012121219142) (lf 1130496975964553252) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391859)) (node (node (lf 8338730055520019054755) (lf 94565114347564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1753287) (lf 7114358856) (lf 1753287) (lf 1753287)) (node (lf 7986798679) (lf 1103490773108179006) (lf 7986798679) (lf 7986798679)) (lf 117653516124171))) (node (node (node (lf 40133852209157) (lf 954875276826345496) (lf 40133852209157) (lf 40133852209157)) (node (lf 846771849111306380) (lf 954863182198292534) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569875) (lf 1130493675550572552) (lf 14698569875) (lf 14698569875)) (node (lf 3326231) (lf 7305577262904345001996) (lf 3326231) (lf 3326231))) (node (node (lf 83418980840616371656237074) (lf 819740902141902876) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101717107859607) (lf 105560230330426) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701903) (lf 1130500273559961622) (lf 69825498701903) (lf 69825498701903)) (node (lf 3342661) (lf 828755800930730020) (lf 3342661) (lf 3342661))) (node (node (lf 8117414157133615939732) (lf 810742494819418156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7121298999747529801888) (lf 963875880219361344) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1957999) (lf 134702523793446) (lf 1957999) (lf 1957999)) (lf 3383707)) (node (node (lf 1368103) (lf 819754095073476660) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 981896877006602316) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2105565) (lf 1103496271203270726) (lf 2105565) (lf 2105565)) (lf 819740897712504856))) (node (node (node (lf 81000834017446539126980612) (lf 119854821228568) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369129474381430828) (lf 864791192066850870) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 52232641372183) (lf 1103496267042521096) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178785) (lf 891813890684928012) (lf 3178785) (lf 3178785))) (node (node (lf 10256777027746147745798) (lf 8043645193033766928412) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638576115755) (lf 112158239719482) (lf 34638576115755) (lf 34638576115755)) (node (lf 1144037465621479638) (lf 1130494776270176282) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211601) (lf 7674728331454972461094) (lf 3211601) (lf 3211601))) (node (node (lf 18143888220177) (lf 954857684640153644) (lf 18143888220177) (lf 18143888220177)) (node (lf 13624729795) (lf 1144019866924957760) (lf 13624729795) (lf 13624729795)) (node (lf 17248690353) (lf 1130512369530224682) (lf 17248690353) (lf 17248690353)) (lf 774704900767711239)) (node (node (lf 1515687) (lf 8043645206227906461748) (lf 1515687) (lf 1515687)) (node (lf 44535388872717) (lf 116555078467668) (lf 44535388872717) (lf 44535388872717)) (node (lf 17249067233) (lf 1130534363252768862) (lf 17249067233) (lf 17249067233)) (lf 94565113888792))))) (node (node (node (node (node (lf 286725) (lf 98960878764056) (lf 286725) (lf 286725)) (node (lf 12416491657) (lf 864790092555223092) (lf 12416491657) (lf 12416491657)) (node (lf 121510062301381) (lf 1144030862041235540) (lf 121510062301381) (lf 121510062301381)) (node (lf 3162371) (lf 828739306377019400) (lf 3162371) (lf 3162371))) (node (node (lf 94568470126724) (lf 123153356161048) (lf 94568470126724) (lf 94568470126724)) (node (lf 1450157) (lf 1008906378532159542) (lf 1450157) (lf 1450157)) (node (lf 14967038163) (lf 1130534357481406472) (lf 14967038163) (lf 14967038163)) (node (lf 3227941) (lf 828750302298767380) (lf 3227941) (lf 3227941))) (node (node (lf 117659959222418) (lf 9371810766343270563868) (lf 117659959222418) (lf 117659959222418)) (node (lf 1414162721943142426) (lf 1144030862041055290) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401457250336) (lf 1130511268944838682) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424597) (lf 7674728336952530599984) (lf 3424597) (lf 3424597))) (node (node (lf 53330676293661) (lf 8043645201829859950636) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 1008918473160097864) (lf 1613893) (lf 1613893)) (node (lf 811059) (lf 134702523875376) (lf 811059) (lf 811059)) (lf 954857684640038919))) (node (node (node (lf 1089541) (lf 1144014369366392856) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 954862083760619572) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 119853881786458) (lf 7449731143) (lf 7449731143)) (node (lf 3178761) (lf 7231871349203642138632) (lf 3178761) (lf 3178761))) (node (node (lf 3288604689) (lf 8043555121041219354652) (lf 3288604689) (lf 3288604689)) (node (lf 819754100241744018) (lf 9371909859828724056118) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232909905947) (lf 1103503963892465676) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375413) (lf 828753600967917590) (lf 3375413) (lf 3375413))) (node (node (lf 10537361555) (lf 954848889621086236) (lf 10537361555) (lf 10537361555)) (node (lf 69823216705591) (lf 8053882938) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181475939) (lf 1130511269347491872) (lf 7181475939) (lf 7181475939)) (node (lf 3440993) (lf 7674728344649111994430) (lf 3440993) (lf 3440993))) (node (node (lf 2885984291) (lf 8043744281021662281772) (lf 2885984291) (lf 2885984291)) (node (lf 47833655337027) (lf 1144031961552699464) (lf 47833655337027) (lf 47833655337027)) (node (lf 9224480056518695862450) (lf 134703329247300) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 7114014727))) (node (node (node (lf 11074117765) (lf 105560230330392) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 9371954894725486215220) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151171) (lf 8053932134) (lf 5839151171) (lf 5839151171)) (node (lf 3293455) (lf 7305766411889671651336) (lf 3293455) (lf 3293455))) (node (node (lf 29138736029715) (lf 810733702887145500) (lf 29138736029715) (lf 29138736029715)) (node (lf 1499191) (lf 100063612059702) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 1103490770289606676) (lf 15101305045) (lf 15101305045)) (node (lf 3309887) (lf 7231916398394055458848) (lf 3309887) (lf 3309887))) (node (node (lf 103914386186389) (lf 1008892086491807772) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028256) (lf 918839883811356736) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181459531) (lf 1103489671851704356) (lf 7181459531) (lf 7181459531)) (lf 3375481)) (node (node (lf 55528894341157) (lf 1144008871808679980) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 139646433312840) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577650871) (lf 1130525565012131902) (lf 16577650871) (lf 16577650871)) (lf 116554944118791))) (node (node (node (lf 9740205143286557491204) (lf 112158239719448) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449485359) (lf 100062672142390) (lf 7449485359) (lf 7449485359)) (node (lf 1531270608053633044) (lf 1103478674856214536) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162395) (lf 6051207673089068548108) (lf 3162395) (lf 3162395))) (node (node (lf 117110136348821) (lf 954848888547131420) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 117653516124218) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913153249393756520526) (lf 1130511268676403222) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3293511) (lf 7674737337554715590692) (lf 3293511) (lf 3293511))) (node (node (lf 1319063) (lf 810742498040643628) (lf 1319063) (lf 1319063)) (node (lf 9445602263833815416992) (lf 9371927879724791709760) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 69826438324271) (lf 1130512369261789222) (lf 69826438324271) (lf 69826438324271)) (lf 85763786211335)) (node (node (lf 88859811120685952352403462) (lf 954862082686664756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860459299010) (lf 112158239916108) (lf 119860459299010) (lf 119860459299010)) (node (lf 1153058959936684220) (lf 1130534361642156102) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 981870486713761816)))) (node (node (node (node (lf 286731) (lf 98962757812248) (lf 286731) (lf 286731)) (node (lf 1515697) (lf 1008905279020531764) (lf 1515697) (lf 1515697)) (node (lf 936861435992506508) (lf 9371927891819419615318) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3227907) (lf 6493974564656153624584) (lf 3227907) (lf 3227907))) (node (node (lf 385041) (lf 8053882904) (lf 385041) (lf 385041)) (node (lf 3691421747) (lf 1144014369366540342) (lf 3691421747) (lf 3691421747)) (node (lf 14967038103) (lf 1130493675819008012) (lf 14967038103) (lf 14967038103)) (node (lf 3260711) (lf 6494019607249497178132) (lf 3260711) (lf 3260711))) (node (node (lf 18143619751945) (lf 981870486714122268) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685058221) (lf 1144031961552699450) (lf 12685058221) (lf 12685058221)) (node (lf 15101321425) (lf 1130525562596212762) (lf 15101321425) (lf 15101321425)) (node (lf 3424599) (lf 936853188446388286) (lf 3424599) (lf 3424599))) (node (node (lf 53330676293649) (lf 963864884029227052) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042054213) (lf 1144026463994478664) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056437) (lf 1130511270421233712) (lf 2056437) (lf 2056437)) (lf 98962757812231))) (node (node (node (lf 4630585349) (lf 119852807700504) (lf 4630585349) (lf 4630585349)) (node (lf 1400994) (lf 9371900851529957670964) (lf 1400994) (lf 1400994)) (node (lf 53331750395977) (lf 119854821359706) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293449) (lf 828755799051681800) (lf 3293449) (lf 3293449))) (node (node (lf 1543675923) (lf 9371720694350722990108) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 981884781439172662) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224209946) (lf 1130485979774369812) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522869) (lf 999900282413105174) (lf 3522869) (lf 3522869))) (node (node (lf 1286173) (lf 9371900838335818137628) (lf 1286173) (lf 1286173)) (node (lf 11732696719620923932718) (lf 8053932090) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 15235301538) (lf 1103496268653133856) (lf 15235301538) (lf 15235301538)) (lf 3391845)) (node (node (lf 12013838499) (lf 9371909854331165917228) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 119854821228616) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523817079) (lf 134704134553680) (lf 8523817079) (lf 8523817079)) (lf 981890277923356679))) (node (node (node (lf 13221798021) (lf 116553870278680) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511141) (lf 1144013269855141940) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698586323) (lf 1130484879457419272) (lf 14698586323) (lf 14698586323)) (node (lf 3227925) (lf 5903624713299868942348) (lf 3227925) (lf 3227925))) (node (node (lf 46731190542357) (lf 819740898920677404) (lf 46731190542357) (lf 46731190542357)) (node (lf 65425170161687) (lf 918839882200645690) (lf 65425170161687) (lf 65425170161687)) (node (lf 14832803997) (lf 1130488178931875862) (lf 14832803997) (lf 14832803997)) (node (lf 3440961) (lf 891813892027105312) (lf 3440961) (lf 3440961))) (node (node (lf 121506840682645) (lf 85769960849436) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691389089) (lf 8043735284817523802176) (lf 106115691389089) (lf 106115691389089)) (node (lf 61030076604459) (lf 1130514568150859812) (lf 61030076604459) (lf 61030076604459)) (lf 3473785)) (node (node (lf 12148056227) (lf 819754093060210740) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 954875278302806092) (lf 1663051) (lf 1663051)) (node (lf 3080313) (lf 1103496271069052996) (lf 3080313) (lf 3080313)) (lf 8053882887))) (node (node (node (lf 221195) (lf 116555346771992) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 7527136373262611120182) (lf 4228243495) (lf 4228243495)) (node (lf 14832804037) (lf 1130507969201946632) (lf 14832804037) (lf 14832804037)) (node (lf 3293467) (lf 828747003226963980) (lf 3293467) (lf 3293467))) (node (node (lf 954862087519248530) (lf 85768752545820) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651826838) (lf 7114129466) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025195735) (lf 1103496267982045206) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162443) (lf 882806693175001126) (lf 3162443) (lf 3162443))) (node (node (lf 1564827) (lf 819749695013699628) (lf 1564827) (lf 1564827)) (node (lf 5033746499) (lf 9371954901322555981888) (lf 5033746499) (lf 5033746499)) (node (lf 2081007) (lf 1130525563401519142) (lf 2081007) (lf 2081007)) (lf 4832034827)) (node (node (lf 12416508069) (lf 98962892079156) (lf 12416508069) (lf 12416508069)) (node (lf 1679437) (lf 963886876543598676) (lf 1679437) (lf 1679437)) (node (lf 1720444884563640382) (lf 1130525565817438282) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 85769020735512)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144013269854748696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1144013269854912564) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 117655798054998) (lf 5436465227) (lf 5436465227)) (node (lf 3293443) (lf 7674566185375712411656) (lf 3293443) (lf 3293443))) (node (node (lf 9961593105863934033926) (lf 8053932056) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 3959873587) (lf 9371864823832450269238) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 134702523580428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244331) (lf 882806691967041556) (lf 3244331) (lf 3244331))) (node (node (lf 1261025489527668744) (lf 85769960620060) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1564735) (lf 119854821228602) (lf 1564735) (lf 1564735)) (node (lf 15101304993) (lf 1130494776672829472) (lf 15101304993) (lf 15101304993)) (node (lf 3440987) (lf 936856486981271620) (lf 3440987) (lf 3440987))) (node (node (lf 10625756967207516176400) (lf 94566053642284) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 117111747289283) (lf 116555346772040) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023651) (lf 1130514568956166192) (lf 2023651) (lf 2023651)) (lf 100062269456395))) (node (node (node (lf 2483200005) (lf 7114014744) (lf 2483200005) (lf 2483200005)) (node (lf 3288703019) (lf 8265123228703135580212) (lf 3288703019) (lf 3288703019)) (node (lf 12396644407632502292496) (lf 123153356193888) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3244301) (lf 7674638242969750470664) (lf 3244301) (lf 3244301))) (node (node (lf 3422773267) (lf 810733699665920028) (lf 3422773267) (lf 3422773267)) (node (lf 99517816152213) (lf 1008906379203444790) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675210) (lf 1130493676355878932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522871) (lf 828750302701420570) (lf 3522871) (lf 3522871))) (node (node (lf 18143888187405) (lf 981870487385358364) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117047) (lf 981890277923422272) (lf 140200686117047) (lf 140200686117047)) (node (lf 6778560549) (lf 1103512761327796256) (lf 6778560549) (lf 6778560549)) (lf 3309935)) (node (node (lf 15235080355) (lf 1008900881242652716) (lf 15235080355) (lf 15235080355)) (node (lf 14362927298) (lf 123153356161096) (lf 14362927298) (lf 14362927298)) (node (lf 8523800679) (lf 138004682702958) (lf 8523800679) (lf 8523800679)) (lf 105561169854471))) (node (node (node (lf 581639) (lf 7114129432) (lf 581639) (lf 581639)) (node (lf 846773498580123812) (lf 864791188308705334) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14430134467) (lf 1103469878763061256) (lf 14430134467) (lf 14430134467)) (node (lf 3227927) (lf 828743704692031500) (lf 3227927) (lf 3227927))) (node (node (lf 46732801122309) (lf 819740900799725596) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512780695877238806) (lf 1008911876090232890) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034767) (lf 1130494776001740822) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178821) (lf 7674728328156437577760) (lf 3178821) (lf 3178821))) (node (node (lf 121506572181645) (lf 85769960898588) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288670369) (lf 954868682172563520) (lf 106115288670369) (lf 106115288670369)) (node (lf 827469) (lf 1130496976098770982) (lf 827469) (lf 827469)) (lf 3219847)) (node (node (lf 12148056197) (lf 8043600170231632674868) (lf 12148056197) (lf 12148056197)) (node (lf 50033081278531) (lf 963882477557563468) (lf 50033081278531) (lf 50033081278531)) (node (lf 2056413) (lf 1130534361507938372) (lf 2056413) (lf 2056413)) (lf 7114375179))) (node (node (node (lf 42333143932933) (lf 1008926169741606936) (lf 42333143932933) (lf 42333143932933)) (node (lf 35737416622125) (lf 864791190724673590) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 1130512367248523272) (lf 1761367) (lf 1761367)) (node (lf 3440925) (lf 828755799320117260) (lf 3440925) (lf 3440925))) (node (node (lf 30238247673875) (lf 864776895194464284) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953526455) (lf 981896874993221690) (lf 12953526455) (lf 12953526455)) (node (lf 17114603743) (lf 1130534358420930582) (lf 17114603743) (lf 17114603743)) (node (lf 3293515) (lf 999900283486847014) (lf 3293515) (lf 3293515))) (node (node (lf 1827007) (lf 864785690750566444) (lf 1827007) (lf 1827007)) (node (lf 13624713411) (lf 1144019866924908608) (lf 13624713411) (lf 13624713411)) (node (lf 16040730801) (lf 138001058709546) (lf 16040730801) (lf 16040730801)) (lf 6711083015)) (node (node (lf 11879637129) (lf 864790089333997620) (lf 11879637129) (lf 11879637129)) (node (lf 42336231399437) (lf 1008922871475208276) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445881521099733975230) (lf 1130525566220091472) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 94562832187416)))) (node (node (node (node (lf 1335443) (lf 1008906378532012056) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 918833286741590068) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 1008926170010091610) (lf 5302214727) (lf 5302214727)) (node (lf 3449251) (lf 7231862342004387381256) (lf 3449251) (lf 3449251))) (node (node (lf 5435957261) (lf 774704901707366428) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 9371900852629469298742) (lf 12148170915) (lf 12148170915)) (node (lf 1753300) (lf 1103490769752735756) (lf 1753300) (lf 1753300)) (node (lf 3211569) (lf 5903651740395191353366) (lf 3211569) (lf 3211569))) (node (node (lf 10404224881745549475850) (lf 918820093004709916) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 35738356211759) (lf 123153356161082) (lf 35738356211759) (lf 35738356211759)) (node (lf 17248821409) (lf 134702523744288) (lf 17248821409) (lf 17248821409)) (node (lf 3318163) (lf 936859785516154954) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454621) (lf 918828890037256236) (lf 123708011454621) (lf 123708011454621)) (node (lf 112163408068740) (lf 117654455763016) (lf 112163408068740) (lf 112163408068740)) (node (lf 2056371) (lf 1130525564072607792) (lf 2056371) (lf 2056371)) (lf 105557411708939))) (node (node (node (lf 10000343173) (lf 954868679756480536) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 981883682867068980) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 8053899364) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 936849886690279432) (lf 3162383) (lf 3162383))) (node (node (lf 14161191059) (lf 8264952078723155656732) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 100063612010550) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101305051) (lf 134702523645972) (lf 15101305051) (lf 15101305051)) (node (lf 3522875) (lf 909828290133966874) (lf 3522875) (lf 3522875))) (node (node (lf 1279038238836817932) (lf 9371927859933582409756) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581121) (lf 105561169920064) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 1130500274499485732) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424627)) (node (node (lf 1351717) (lf 94566053871660) (lf 1351717) (lf 1351717)) (node (lf 14362927298) (lf 8053882952) (lf 14362927298) (lf 14362927298)) (node (lf 7986798647) (lf 1130512370872401982) (lf 7986798647) (lf 7986798647)) (lf 6711476231))) (node (node (node (lf 40133852274697) (lf 963882476215304216) (lf 40133852274697) (lf 40133852274697)) (node (lf 846773498580074636) (lf 963870381587251254) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1744981) (lf 1103473177297993736) (lf 1744981) (lf 1744981)) (node (lf 3408153) (lf 7453151215494289850380) (lf 3408153) (lf 3408153))) (node (node (lf 99516339626131) (lf 9371765730346996776988) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642841255) (lf 105561169854522) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909938767) (lf 134702523662358) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162439) (lf 891813892295540772) (lf 3162439) (lf 3162439))) (node (node (lf 8117414157133615939724) (lf 7084360466799689891884) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602264933595545776) (lf 963875880487796800) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69826438324327) (lf 138001058676774) (lf 69826438324327) (lf 69826438324327)) (lf 3408255)) (node (node (lf 56628540203047) (lf 819754095341912116) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 1008918473428697164) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105533) (lf 1130517868967493702) (lf 2105533) (lf 2105533)) (lf 85765799510040))) (node (node (node (lf 95118293049477) (lf 1144034160575987736) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369121227842879504) (lf 9371810780636921724982) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12618104422856248672326) (lf 1130517864806744072) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211553) (lf 909828289194442764) (lf 3211553) (lf 3211553))) (node (node (lf 10256777044238889312262) (lf 8265006121918684200988) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638576050203) (lf 981901273039798330) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 1130496975293464602) (lf 1843297) (lf 1843297)) (node (lf 3244369) (lf 7674737338654227218470) (lf 3244369) (lf 3244369))) (node (node (lf 35736342732825) (lf 981879282807029804) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161600707) (lf 1144019866925072448) (lf 14161600707) (lf 14161600707)) (node (lf 140753461969072) (lf 1130514568553513002) (lf 140753461969072) (lf 140753461969072)) (lf 954848888546885639)) (node (node (lf 1368201) (lf 8265006135112823734324) (lf 1368201) (lf 1368201)) (node (lf 5436448781) (lf 116555346903124) (lf 5436448781) (lf 5436448781)) (node (lf 17249067201) (lf 5460866824533992112136) (lf 17249067201) (lf 17249067201)) (lf 94566053412888))))) (node (node (node (node (node (lf 548869) (lf 954862082686615576) (lf 548869) (lf 548869)) (node (lf 1515685) (lf 9371810779537410097204) (lf 1515685) (lf 1515685)) (node (lf 114912724033677) (lf 981902373356781654) (lf 114912724033677) (lf 114912724033677)) (node (lf 3187075) (lf 828743704423596040) (lf 3187075) (lf 3187075))) (node (node (lf 112160656171140) (lf 1144037459110920216) (lf 112160656171140) (lf 112160656171140)) (node (lf 12953460909) (lf 100062269603894) (lf 12953460909) (lf 12953460909)) (node (lf 14430134423) (lf 1130485979237498892) (lf 14430134423) (lf 14430134423)) (node (lf 3162407) (lf 6272631656766815633428) (lf 3162407) (lf 3162407))) (node (node (lf 18143619768341) (lf 918820090991411228) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559221) (lf 981902372551442490) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457250336) (lf 1130512368456482842) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490133) (lf 7674737344151785357360) (lf 3490133) (lf 3490133))) (node (node (lf 35736342700049) (lf 864785693166534700) (lf 35736342700049) (lf 35736342700049)) (node (lf 46734143692867) (lf 112156897542216) (lf 46734143692867) (lf 46734143692867)) (node (lf 679987) (lf 138001058758704) (lf 679987) (lf 679987)) (lf 981879282806915079))) (node (node (node (lf 872488965) (lf 105557411708952) (lf 872488965) (lf 872488965)) (node (lf 11544125602) (lf 954862083894837300) (lf 11544125602) (lf 11544125602)) (node (lf 7449862223) (lf 119854821310554) (lf 7449862223) (lf 7449862223)) (node (lf 3211529) (lf 7305658325498614562824) (lf 3211529) (lf 3211529))) (node (node (lf 5436088337) (lf 774704904525938716) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 8265123229802647207990) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 1130525561656688652) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 6494019608349008805910) (lf 3391797) (lf 3391797))) (node (node (lf 14698127515) (lf 954848889755303964) (lf 14698127515) (lf 14698127515)) (node (lf 69823216705583) (lf 139646433263674) (lf 69823216705583) (lf 69823216705583)) (node (lf 7181492323) (lf 1103490771094913056) (lf 7181492323) (lf 7181492323)) (node (lf 3490145) (lf 7674737351848366751806) (lf 3490145) (lf 3490145))) (node (node (lf 2886000675) (lf 8265105209906579554348) (lf 2886000675) (lf 2886000675)) (node (lf 56629748359235) (lf 1008926169741606984) (lf 56629748359235) (lf 56629748359235)) (node (lf 2007253) (lf 134703463465030) (lf 2007253) (lf 2007253)) (lf 7114014731))) (node (node (node (lf 13221601413) (lf 105561169854488) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 98962892423220) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586627) (lf 139646433427562) (lf 6107586627) (lf 6107586627)) (node (lf 3326223) (lf 7674701293364533772296) (lf 3326223) (lf 3326223))) (node (node (lf 29139004465171) (lf 9371756723147742019612) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307680279) (lf 1144014369366818870) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101305037) (lf 1103496267847827476) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 7305703374689027883040) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 9371954881531346681884) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926222913568) (lf 918839883945574464) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181459499) (lf 1130511269615927332) (lf 7181459499) (lf 7181459499)) (lf 3408249)) (node (node (lf 55528894275589) (lf 1144008871808794668) (lf 55528894275589) (lf 55528894275589)) (node (lf 1477224663142154308) (lf 139646433427528) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 25233924214) (lf 1130534361105285182) (lf 25233924214) (lf 25233924214)) (lf 1008923970718318603))) (node (node (node (lf 9740205143287027277830) (lf 981901273039798296) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3154468903) (lf 100063611666486) (lf 3154468903) (lf 3154468903)) (node (lf 186922681532436) (lf 1130500272620437512) (lf 186922681532436) (lf 186922681532436)) (node (lf 3195163) (lf 6272568601973985820684) (lf 3195163) (lf 3195163))) (node (node (lf 117110136283269) (lf 981870486714007580) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 119852807815226) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913288357932669026382) (lf 1103490770423824406) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3342663) (lf 828755801064947750) (lf 3342663) (lf 3342663))) (node (node (lf 1564833) (lf 810742498980167724) (lf 1564833) (lf 1564833)) (node (lf 1597507) (lf 1008911876358930496) (lf 1597507) (lf 1597507)) (node (lf 69826438291535) (lf 1130514568285077542) (lf 69826438291535) (lf 69826438291535)) (lf 85763786211339)) (node (node (lf 12282290339) (lf 981883680853540916) (lf 12282290339) (lf 12282290339)) (node (lf 13691871426) (lf 1144026463994675276) (lf 13691871426) (lf 13691871426)) (node (lf 2089087) (lf 1103496271471706186) (lf 2089087) (lf 2089087)) (lf 1008892084880637976)))) (node (node (node (node (lf 286739) (lf 98962892029976) (lf 286739) (lf 286739)) (node (lf 1450121) (lf 98962757976116) (lf 1450121) (lf 1450121)) (node (lf 990906280989769868) (lf 1008923970986836054) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3252619) (lf 828750301493461000) (lf 3252619) (lf 3252619))) (node (node (lf 647185) (lf 139646433263640) (lf 647185) (lf 647185)) (node (lf 3959857203) (lf 918834386253217846) (lf 3959857203) (lf 3959857203)) (node (lf 16577650887) (lf 1130494775330652172) (lf 16577650887) (lf 16577650887)) (node (lf 3309863) (lf 828755799856988180) (lf 3309863) (lf 3309863))) (node (node (lf 1261025489527685140) (lf 1008892084880998428) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12685058205) (lf 1008926169741606970) (lf 12685058205) (lf 12685058205)) (node (lf 17248821471) (lf 1130534358689366042) (lf 17248821471) (lf 17248821471)) (node (lf 3490135) (lf 999903583229689918) (lf 3490135) (lf 3490135))) (node (node (lf 10625612834976674545680) (lf 981879282807144492) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 55531042086981) (lf 981901273039798344) (lf 55531042086981) (lf 55531042086981)) (node (lf 2007251) (lf 1103490772168654896) (lf 2007251) (lf 2007251)) (lf 98962757812235))) (node (node (node (lf 1409392645) (lf 123151745237016) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 8043744285419708792884) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 1144034160576118874) (lf 53331750363153) (lf 53331750363153)) (node (lf 3326217) (lf 828759097586614280) (lf 3326217) (lf 3326217))) (node (node (lf 1812111379) (lf 6715425576528734748700) (lf 1812111379) (lf 1812111379)) (node (lf 169328347742228) (lf 981884782378696758) (lf 169328347742228) (lf 169328347742228)) (node (lf 1558295504352788506) (lf 1130488178797658132) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359031) (lf 7453376400973216923670) (lf 3359031) (lf 3359031))) (node (node (lf 18143888236565) (lf 8043744272225569259548) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719620923899950) (lf 139646433312826) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 6778806341) (lf 1130517866417356832) (lf 6778806341) (lf 6778806341)) (lf 3424615)) (node (node (lf 15235063971) (lf 981879283478380588) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 1144034160575987784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121147495) (lf 134705074077790) (lf 8121147495) (lf 8121147495)) (lf 105559827677195))) (node (node (node (lf 73735) (lf 117653516124184) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 98963160875060) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 1103464381204840456) (lf 14295916739) (lf 14295916739)) (node (lf 3277077) (lf 6051198665889813790732) (lf 3277077) (lf 3277077))) (node (node (lf 46732801155093) (lf 7822239228152575868956) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633159703) (lf 954868679756480570) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832738461) (lf 1103469879702585366) (lf 14832738461) (lf 14832738461)) (node (lf 3506497) (lf 909828290536620064) (lf 3506497) (lf 3506497))) (node (node (lf 103914654638221) (lf 1144000075715608604) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691323553) (lf 8265096213702441074752) (lf 106115691323553) (lf 106115691323553)) (node (lf 876645) (lf 1103496268921569316) (lf 876645) (lf 876645)) (lf 3506553)) (node (node (lf 99517413499043) (lf 7527091336166825705524) (lf 99517413499043) (lf 99517413499043)) (node (lf 50033081294923) (lf 954875279242330188) (lf 50033081294923) (lf 50033081294923)) (node (lf 2089211) (lf 1103503967650562116) (lf 2089211) (lf 2089211)) (lf 8053882891))) (node (node (node (lf 352267) (lf 116556286296088) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 7822284278442500816950) (lf 7449468967) (lf 7449468967)) (node (lf 14832803989) (lf 1103489669972656136) (lf 14832803989) (lf 14832803989)) (node (lf 3326235) (lf 828750301761896460) (lf 3326235) (lf 3326235))) (node (node (lf 954862087049461892) (lf 85769020981276) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 8053653562) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202833862875) (lf 1130517865746268182) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195211) (lf 891813892429758502) (lf 3195211) (lf 3195211))) (node (node (lf 1826971) (lf 819749696892747820) (lf 1826971) (lf 1826971)) (node (lf 5570650179) (lf 105559962189888) (lf 5570650179) (lf 5570650179)) (node (lf 1958097) (lf 1103512761730449446) (lf 1958097) (lf 1958097)) (lf 119852807421959)) (node (node (lf 11208532105) (lf 98963160514612) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921925) (lf 981901273710936148) (lf 44535388921925) (lf 44535388921925)) (node (lf 1720444884563509310) (lf 1103512764146368586) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 85769960259608)))) (node (node (node (node (lf 1204357) (lf 100059450884120) (lf 1204357) (lf 1204357)) (node (lf 32438747504683) (lf 7822338320538517733428) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465223) (lf 1144031961552814166) (lf 5436465223) (lf 5436465223)) (node (lf 3318163) (lf 6272631650169745866760) (lf 3318163) (lf 3318163))) (node (node (lf 1140957193) (lf 139646433312792) (lf 1140957193) (lf 1140957193)) (node (lf 3959840803) (lf 8265096208204882935862) (lf 3959840803) (lf 3959840803)) (node (lf 15101255893) (lf 138001058463756) (lf 15101255893) (lf 15101255893)) (node (lf 3309867) (lf 891813891221798932) (lf 3309867) (lf 3309867))) (node (node (lf 1269787) (lf 1144000075715379228) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 1144034160575987770) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709890896033) (lf 1130496975696117792) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211615) (lf 936857586492899398) (lf 3211615) (lf 3211615))) (node (node (lf 12953329821) (lf 1144008871808401452) (lf 12953329821) (lf 12953329821)) (node (lf 117111747289221) (lf 116556286296136) (lf 117111747289221) (lf 117111747289221)) (node (lf 2023635) (lf 1103496269726875696) (lf 2023635) (lf 2023635)) (lf 100062672109575))) (node (node (node (lf 4630683653) (lf 8053538840) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 981883681524891700) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502259728) (lf 1144037459110953056) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3260685) (lf 855785093397463048) (lf 3260685) (lf 3260685))) (node (node (lf 10134659219) (lf 7527082315773431414812) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 9371954895824997842998) (lf 103916265447573) (lf 103916265447573)) (node (lf 9224371956933029675162) (lf 1130494775867523092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359035) (lf 7305631313796454940698) (lf 3359035) (lf 3359035))) (node (node (lf 10477894764999764770828) (lf 981870487519576092) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 17114341567) (lf 1008911876090298432) (lf 17114341567) (lf 17114341567)) (node (lf 1603336999258325028) (lf 1130534359092019232) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3482023)) (node (node (lf 12013887651) (lf 1008900881645305900) (lf 12013887651) (lf 12013887651)) (node (lf 1630402) (lf 1144037459110920264) (lf 1630402) (lf 1630402)) (node (lf 8523800663) (lf 1103489673596534846) (lf 8523800663) (lf 8523800663)) (lf 1144019866924613643))) (node (node (node (lf 1122313) (lf 8053653528) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 100060390441014) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 1130491476527284232) (lf 14430134419) (lf 14430134419)) (node (lf 3277079) (lf 7010429357724455305228) (lf 3277079) (lf 3277079))) (node (node (lf 83417800140907063963435012) (lf 819740900933943324) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015777091751) (lf 105559827677242) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701915) (lf 1130496975025029142) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195205) (lf 7674737335355692335136) (lf 3195205) (lf 3195205))) (node (node (lf 6936696433977169445004) (lf 1144000075715657756) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197695649) (lf 9371900858127027437632) (lf 141300197695649) (lf 141300197695649)) (node (lf 827437) (lf 1103478676869480486) (lf 827437) (lf 827437)) (lf 3416479)) (node (node (lf 99517413499013) (lf 8264961099116549947444) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979639883) (lf 981896875664425036) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056381) (lf 1103492972668338246) (lf 2056381) (lf 2056381)) (lf 8053932043))) (node (node (node (lf 80999653353768227677749252) (lf 119853479051288) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605713) (lf 864791190858891318) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641470535) (lf 1103492968507588616) (lf 52232641470535) (lf 52232641470535)) (node (lf 3490077) (lf 855785093665898508) (lf 3490077) (lf 3490077))) (node (node (lf 47832447000599) (lf 7527136358968959959068) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526453) (lf 112156897542202) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612375) (lf 1130491477735243802) (lf 140202699612375) (lf 140202699612375)) (node (lf 3342667) (lf 1071957877524906022) (lf 3342667) (lf 3342667))) (node (node (lf 999903581619568790) (lf 94562832302124) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 14161584323) (lf 105560230641728) (lf 14161584323) (lf 14161584323)) (node (lf 2105553) (lf 1130507971483648042) (lf 2105553) (lf 2105553)) (lf 8053260295)) (node (node (lf 1450151) (lf 7527136372163099492404) (lf 1450151) (lf 1450151)) (node (lf 5167996941) (lf 1008922871877861460) (lf 5167996941) (lf 5167996941)) (node (lf 9445881521099197104318) (lf 1130534362313244752) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 981879282806915096)))) (node (node (node (node (lf 1597587) (lf 100062269456408) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 918833287144243252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 1008926170144309338) (lf 6375989323) (lf 6375989323)) (node (lf 3514795) (lf 7305649318299359805448) (lf 3514795) (lf 3514795))) (node (node (lf 2214731785) (lf 7084324429206577840156) (lf 2214731785) (lf 2214731785)) (node (lf 12148170899) (lf 963870382527004726) (lf 12148170899) (lf 12148170899)) (node (lf 1835222) (lf 1130512367516958732) (lf 1835222) (lf 1835222)) (node (lf 3244337) (lf 828750302432985110) (lf 3244337) (lf 3244337))) (node (node (lf 10404368996933625331722) (lf 918820093944234012) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 69823350956087) (lf 1144037459110920250) (lf 69823350956087) (lf 69823350956087)) (node (lf 141302345375905) (lf 138001058627616) (lf 141302345375905) (lf 141302345375905)) (node (lf 3342687) (lf 999913478834339920) (lf 3342687) (lf 3342687))) (node (node (lf 123158188531868) (lf 954857685714108460) (lf 123158188531868) (lf 123158188531868)) (node (lf 116561454579844) (lf 117654589980744) (lf 116561454579844) (lf 116561454579844)) (node (lf 1859795) (lf 1103512762401538096) (lf 1859795) (lf 1859795)) (lf 112155286781959))) (node (node (node (lf 11074084997) (lf 981890277923356696) (lf 11074084997) (lf 11074084997)) (node (lf 3288703013) (lf 9371927873127721943092) (lf 3288703013) (lf 3288703013)) (node (lf 5839167571) (lf 8053932132) (lf 5839167571) (lf 5839167571)) (node (lf 3211535) (lf 999900281473581064) (lf 3211535) (lf 3211535))) (node (node (lf 14161240211) (lf 810733701544968220) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 1144014369366769718) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853205) (lf 138001058529300) (lf 14832853205) (lf 14832853205)) (node (lf 3211583) (lf 936849887898239002) (lf 3211583) (lf 3211583))) (node (node (lf 1279039888305586188) (lf 1008892085149630492) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356162593) (lf 1144019866924679232) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400238163494748198) (lf 134702523777060) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473779)) (node (node (lf 29140078338083) (lf 1144008871808630828) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120453701) (lf 139646433263688) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986667575) (lf 1130514569895690302) (lf 7986667575) (lf 7986667575)) (lf 6711476235))) (node (node (node (lf 9739988966106397196292) (lf 981896874993221656) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 981884780365168694) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 1130494775062216712) (lf 46734814781461) (lf 46734814781461)) (node (lf 3424537) (lf 7674512144379207122956) (lf 3424537) (lf 3424537))) (node (node (lf 117110136283283) (lf 864776894657544220) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642841239) (lf 1144019866924613690) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451415) (lf 138001058545686) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211591) (lf 936849888569327652) (lf 3211591) (lf 3211591))) (node (node (lf 8117414155484147122316) (lf 7527082324569524437036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595545760) (lf 981890278594658368) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61030076833871) (lf 1130507971215212582) (lf 61030076833871) (lf 61030076833871)) (lf 3441023)) (node (node (lf 10846928735012479320070) (lf 9371765743541136310324) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385855918090) (lf 1008918473831350348) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007261) (lf 1103503967784779846) (lf 2007261) (lf 2007261)) (lf 864776894657298456))) (node (node (node (lf 112710479093893) (lf 123152013983768) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681342992) (lf 918834384642572342) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248672278) (lf 1103503963624030216) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244321) (lf 936849886958714892) (lf 3244321) (lf 3244321))) (node (node (lf 10256777044238822162438) (lf 864776897073512476) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1414164371814629418) (lf 116554944118842) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332689952801) (lf 1130500273828397082) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342673) (lf 828759099868315690) (lf 3342673) (lf 3342673))) (node (node (lf 53328528777241) (lf 94564711350316) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235342531) (lf 954875276826345544) (lf 15235342531) (lf 15235342531)) (node (lf 974931) (lf 1130517867088445482) (lf 974931) (lf 974931)) (lf 981870486713761799)) (node (node (lf 12416589989) (lf 864790091213045812) (lf 12416589989) (lf 12416589989)) (node (lf 114912724082885) (lf 116556286427220) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105569) (lf 6051162634893771505672) (lf 2105569) (lf 2105569)) (lf 819754091852234776))))))
set_option maxRecDepth 524288 in
private def p32481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x59c0b881750116346c66d8d9d084e405c80f8c669fef01447fb501f83f2361a80bc0510056027c0858fe780be1bce04a86f30c49022e16c90191fce40740d2816702da05c40ba85d704aa08c404582d703d1022e80f85d10116029405490171a5e3f8c695501f84d601bc80f869b0c0e18f466f8db100a2109c04a501f84d609f280ec16702da05c40ba8d7319fa335c6c08d1704ca01b40288427014a025431e86070d3635d413285cf05ae406e19d833d050119ae399866aa02f09ac03785d1084215344d882210d26182c31f8095014a33dc2538d329fcf175c2e985cf03ce0cec0b381fb06c9351e6a38c5b0782352a7e8c26b00de36546a68d2b1bda08c405284271fb10b662eb82d91fa23f9c80b8255203306c411650179fce36d480ac5cf0696402e16b833a9fcf35c480a8da1202e0b6480582471b06099c03780530b9e05d46fd8fd5012a1904307868b1fb60b147f35017a02a36840b38d370b9e027c6428171202e3f9e7f3833aa02f16742c9820b05d540567e88d531ae2068c16c822f02da343c0369015202602940b38d36a02b3f540ba8dfaa027098402985cf012a3f64320833d0c1e0cec34582c503bd3f4680582d9045e173c124824f1b063684037825f02ea05c40b38dfb19ea34dc7ea8051014a0254320860f0d163f446b88fd920233f6c19e82c506753f4680582d90492360c037824f1b42097c0ba8dfb1faa05c467a805102ce34dc05280950c7a181c34d822f04f2173c19e8fd106753fa67f486869fbb3f647ea8fdca01f1d4c343500b99520b6480481671a6e026403585d72016360c12d817502e205b46fd8cf51a1e04c4808810b201d40460288fd50c26025413381eb1ae1403e1008c84a01b1d54333500b99520b6480481671a6e0264035822f0ba209141168d53004200c40b68d0f026201dc31886070cca05d40b883eb1bf633d46f880b3094e047a804c5d7200f0964802c25d200706ac11650018ea61b727ffc41700aa025431e86410c0e183c37c86e10862134c1d74ffd8cce3fee3aa863e85b30b646da4ff58cf60642309c0b300a23fd216cc2291b06173c0b38d370c2636841a5833b058a0b6416b8cf51ae201440d3826703fe082c0ef8d53190a1a1c015809f02163fe6303862500bd184e1148d830c2608c46a982331952011469b8205190a3fe409680849ff3013c052825f00de05d40b8816d1bf633d46878fd502163fde05980951feb18f431f86410c0e182c307867b0cce19540c8811f09a603ea7f9c1df1fe3195c7f7c7330d193fb607c805f1fd719447f4c7530c49269633e88a38eaa192a309c8a30ba21e1c1148d830b36164c0ba817102da059c6fd8cf51a1e02cc3098df11ec226924d6c28906c926966f2849508f62692451c8a30ba2173c2cd859302ea05c40b68dfb19ea343c2538df11ec226b46f24fe7869636d24d6c49508f626b27f2c03b00d13f8e20083e8934f185c34748a38bae17542e985d10b36164c0ba817102da059c6fd8d0f1a6e137c26b84a7199637c47b083e9092a228c4d3815d080214827f0cf6109293f7e34780950c2e19127eec1691bf53f6e0d381de9fb309e404a869b0de71d4c31e46139a1e34dc6658fd500da175c2ea85d1094e26c44be821d114a047c0ae815b0cce19ac02180890c16184c1f6863f0de60f6c04a836b014e37542038df6999704b40978131199632a47ebc04301093f562e88423083e3f4e6f28f611be13ce62d68f389fa30b5c6da46b58b9e15b2310c6210d693e3615581b59f1a1ada0d9c1b3036a16927e7c4631f9b1c1c2e5861f8c3e1d3a7e5c6231f391d662d68fbf0c47188c3ac4fc982fe140a7e3c3010b0e12aa7e2c5af0b8d3f0e08c81389f831c1c147861f0d560aaa7dfc5ad0bdd3e067c086b69f7b0aac7ddc7470d4f1d5c3534fb18b523ec230ec7490c3a1b341a146238c461d142e54fb98c0e1be42194fb7887e118a7dac30f0bc93ece2dd83ad08f93ec614d82bc9f5f030c1554fad8b0e0aaa7d5c5ad0b953ea60c587f89f4f06142814fa58c461b227d1c70508c53e86393861f0d9e0d127cfc44109553e762dc85ee9f37062c1a24f998c461b241a246af8eb61aba7cbc5011f2b1c0c3ab87229f2706141a24f91888612aa354c6a9068a18743664f8f8eb23e363ad86a49f170a341554f89898217927c3c0f705a51cf639e85889f0b19d4382c74b0e09198630f86609f071c04388c75b0e213e063ad87449eff187435982d29efb162438a874b0e791c2e3ad870a9ef73dd42d24f798cea3dde3a586a89eeb007400f852c9ee703dc23f4f71861617927b7c5011edb1d243a587249ed716e418f82d09ed310fc2304f67802e007c1cd4f658bb6178c263819f1ec7059c1ae4f6186f60faa7afc5a905ee0c1c15d4f5d84fa3d6e34387530d353d662e785fd1eaf0c242f24f558dc63d4e39986569ea306b40d785a49e9f0ae40744f4d882a10d27a5c4c708253d262e78b2e8a3f1d4c37c45178a3e145c2f24f4798f2129c6404f4386ea3d0a7a2c373076d3d0e1ff83e49e83133c18885e49e7f166c2c7830b1e7b133c2f2472d8eae1cb279dc4c70bc912c627084b1084217aa79cc5c90bda3cde3a28f358eb61d62799c5b10b953cc62d985ca9e5f113c22880229e5b0a5418b82fe9e5706c40f44f29888612a21e3c3ad078d) (ReplayFast.packedGroup 6 0x423e2e88d7d1ec235ea846c5d107d237741f6908b804e01e2841c7430d15420611e82331a7541fe33f90778e8618a283ac12f031d41ce2e88c791ec231d2835c05320ed30660368c18a08b174421084252057359c7b08d649fa3014404a903101fd182e0598c188127022c16c85d11fa205c430580931ace33547b08d65208a183c6aa902b02ce3452815c06f084a41d2813c0950c7a181e303869b0501024e0b8808b208a081c049501b8552404e0da830099371d6c35b460f8ba241c2049c60b02e20b647e882650ba208440498f6119d6353463c81a3014200ac64d827d00a6173c34d869f0c0e183c343862903be017c162810b06760d346954c9b845e08c4348c2291af9024e108860b05b23f4413285d3012635346a58617084a14e42be8c5b1a96014c2e88fe31e8632346a3902a81270b647e881710c16404c02982650116068c0498c791bb2028401581e10d0e181c312805f0216059c695409383460b647e881710c16404c34885d3012614e42be84291bba01ac11e906a81273f4430b81a300a60b6413281e10d0e181c312809318ea00ac02f810b02ce34a230bc0a10136409c7f18c4a81270b6421286870c0e18c47e885d10c2e024c7f18f4318960fa4638806b047a00cc80d46178d0e181c31886250056185c02f83c30782042c64d81671a5d326e2e88fe31e86326c1f4806b047a406e1f6807aa027014c13285d119d6334c6288ce903460284212853903c2185c1e183c119de3d0c6724c1982da33ea348c08b0b263f4430585cf20360cec2ce817105d630640b3869098330b64839901305b2174460c50738ba241fa80dc60b02e2174480d907320ff33ac8388cd6a0e7406c30581711fa2022c16c85d12026306660c8d5520e308b401083ea983317447b0859b0b2605d41f58495004208b46bd8d810a7211ec60c50139afa359c114822d02ce08bc0d08d2b02da0294684806d02ea404c2138deca037022c0b89045069a1a426eec5d11ec20fa464f84011bb91a46037860b02e20b647e88265011617443488d6719aa34547b09073084a3592348cfd104224044103806f0c160b6413285d10d2208c46a68f611a96109480d5011814a028462b460b9fa241fc80880a50142182c1a690828c1741c484081a705b2153402980711fa209942e7833b058a3f6c344860b0d26422611a8220a0230b648409071084201c480d8fd08d23069c02985cf04421a4434986070c161a6c344901104f1406e02982650b9e025431e86410c0e183c34d868b20363f6a843c2a9210b3eec2e45081a10241fc16c842100e23f4413290850452059c68b90870422318a843d017040e34ea842d07f20e2014c16c842100e23f4413285d7045e421412a820518c6028416b5085845e41fc83882d9084201c47e8822d02ce068480980a50142420e1088c56a10341fc83882d9084201c40b88fd12102335c114822d02ce08bc0d08cd1014a404a840c07104ca15340d38211040e314466980a10462088481bc693206e09f283fc08b02e241160b39044a0fb08c4646507b807a01a2838c08b20e2357283bc02900bd41c616c808b1fa205c48388d550a9a33542eb85cf20ee34541a6833b05e608441038c5f04aa34e411889c5138626043fd89650b5a042483cc28f1f7b3ef42e4507785b2022c7e8817119aa1084038907584ca41ce108820718be405c69c507199aa0144210807104ca08a411781671a2a41be05282d69bb3359c29c8dd8a0db1d54319506b85b214e47e8855f01263f8c64f809b202541a62e88cfb1a1214e47b08d06a0370b1480d5067808a0212832c06f00a6069c82382210d12418e3aa8692a0c306741b2505f80a6411a82ec131012a01e482dc63d0ea618c282cc09b047a09f282bc03b0109415603485d70baa00ec01e815ea057009c30b806303c2189400986070dba0ec2373c421084a376230dc6e7012a186c32346178d0e1a3c30386170c4a1b9481550538c820252815d02b00c541463a186e0a09f40b413e504d80a601546b2504b83c241260d0822ca08f069c0f04fe38ba23f8a822c5d70ba6173c2ce859305d60d9419d4fd185b20b840458d5904de05c40b6816719fe01b47e8501d86ce0eda804c53907613f466c3820704224112170c5d1084210946ca8f611b21024e2e9857c81170b6480e808b02ce175c2e985cf01260d9419d82e102ea361c135806f192e08cc04d8db119be109c02882d7812a18f4303869b04f9024e135806f201208a42e781ed05ae07e419d833d02ea05c404990451fa2322c6438c8d202e312a822cd1b1a7a319c80b8cda9fa301bc119809b0011024e2e880930842109c2128fd120873d846f0501d81164024114901d05b1410632a80f8a07f109c0b48d80a07b017c00180f8a07701dc13c90398c6640de3aa869ca06b40c404a502fa05e0252819c7430ca940c632a87430c8140be3218f5301f1022e0f8808aa05b185c351502b800e0ec2004c2650ba209e47ec869b0012014402a860719ae33a43488f6104421534675502980da01bc67e50278152028463e5023a0463502812c1491fad408e1188d74a0431d4c328408b8bae406412a82d902ea05c40b68167203a01bc135808b1a7a334c67c8d131aa20294213901f1fee042c6a081f918b5407e096812f010a010c65a408b85b2406480e826b00de)) (q (ReplayFast.packedGroup 6 0x43144c089c50636262417a835ca18b175c86250ab9a06175c85590c584aa07b468050c1a0d62b6a855c5cf2156260285ec5d10b9e05940b4819b199a34341658ac7155a135c55a50bb80a63f6c0ef904919f91ece85690bb0f66059467b50bb99f6340c2ce8593199a0bbc165906b14c91ece67d805305b233fc8568d0304c60bec2e8859d0b26173c19f80a515b61ecc5b08b7b20d63f6417784e102e63432856c2d902da425c67f4f5f8d16077a324c1ed04a90b6617d864902da0bec32485cf05b20cec1a58d0085b30bec324816719ee16742c98171199a0b64175820b18a6042c14287fa85b305d46868171199a059c67b81eb03ea1ad480c8cf918a60b6467e9029084e09ac80b4649850a3d7c68186490b9e271418d8289131142ae4e2832512e141ae2e7906b062e0c945bd506b8b9e2b1c18d8a789ebf08347af4fa59f4a1ada7afc16b0c9216742c985cf05d23d7c14189c520d625c27afc59d0b260ba432485cf1ebe29e45bd906b864a368a7afc59d0b260ba432485cf1b460c6c18b8ac68c930a144c042fba0d605b48358f5f05f634040b38cf7041605c43248834a0d73d7c17d906b2181424e18f8a64a0d73d242ce859302d641ac1748a65051242ec56d506b82d609cc7a4859d0b2607cc1778a6520d60a2456d506b845e08a40b5831f068633846bb8d5f0d96099c16486a720d53d7e17d8f490b3a164c7af909302d642f48558d89218a42b456d50c58bae174c86150ab8bae174c8558adb2187058c1b050bf9f760aa2855d0bd02d63d242ce8593215642b618f90ad14c942ae13b8275045e08a40b587a70f4a33846bb90ab046208cc6af8d431932069c10290a7044a31b46608695215204243a1862900bd42f60b58f490bae16742c985d306ba0ba456d8a6521770c7c6d150939a0233fc17d8f5f2126340a858c4390af9424e13182fb0f4e1e947a4822f045233f4118909319f2314c0f680a119f6069c11286950d261d0c3aa868b0d3a3f6c18f82809ebf08bc114816d19fa34040b38171212620d467b8649999a042c62942fb85f605b43248d008c9716dc26c85ee8c930bec11782291ebe192c35b875b0d4a17442e7816702e205b40ba8cf7199a33f48148d0d042e424c629810b112e208443c82f309c2204480b90ae85f70bec3248d89041a0bec6d146499ebe0bec681816b19c208bc1148d77042e192c35b875b0d4a08c41198c99214e33040568649215f0a3c1544f5f85f6192c35b875b0d4a08bc14a8f5f02da08a46bb821720d6357c6d190ab83da07cc6a182311b1141ae0b6822f045235dc037816b19c2368c8358231046e36241058c6d02de058c6e28d21202e107c21184191bba36fa835cda3045e350c154820503fe31b46c4906b193208cc6bb90a5835608aa835c0a1215205ac67090a7198202b4084906b214242aa7afc295058a0bec32586b70eb61a9411785cf1a0608a419d8cfd02e2059c6668cf71a020bdc1a5909319fe314c118810b0552204217dc5cf05f6429414a8325062e2dec2e78315045e16748588f5f14a608a42e790bb1a75429617d864b0d6e1d6c3a2822f215e0c6c85290b5845235d2857c2fb062a42bc0b590bca14b173c85282f516f63eac5bc50a58b9e2b1c7d58ac48c9716742c9864b062a0bec1828295051e42f40b590af063642fc85a81ed214a0bbc53c50bf8b3a164c85f90a51ebe0ba44ee50bf8bae16342ce8a0314f20bcc15d50bd845e181e1148cfc85f7085c17d90bd217e0c6c8618d01212607b40ff8c5319f633fc02780a11fb6181c34350c399f208c467f90c1841a340285fc3150b9e2b1c85f8cf9046233fc106859d0b2607dc17350bd85f6173c192831716f642f485fc2071a0142f62ce85cf19f23d7c52990bb838a310217dc3150bae173c2e982fb064a0c5c5bd816321730a241b050b18bae174c85981bd0b9e0bdc6238a5305521ab436987511e610bee0b582fb062a16742c990af063642c40de90b503da0bbc53c90a5158a0aa485bc5ad210942d60b585d70b3a164c2e990b4a16305ac2eb859d0b26174c85890b585d229e4859c28906b942c62ce90b105e63d7c53c50b182d642bc85889dd158a16b484381c5157542c62ce8593215942be2ce85930b9e2b1c17490ad83f60bba325c30106060a6414a828f042e1926325864902da314c68090938416081467f823119f119261178d0318da05ac67090931932415c853814119823484083816b19c2429c660805101f2194432b87530e66192434690ab1fb600d46af81ef1a85424e11b82331a8608046c4464ba126340c32581631a41192e0b58ce1013e042c854804f045e017c31286270ea61d54343864b1fb6357c8558c99046e08cc6a181eb1b1142ae2e890a71982035c096812b002e0212853c5d1214d42a62e880270052326466090a78172050c0955093809e01bc0b6817102ea059c6668d0d19ee027c08580f90ca2195c3a987330c4a190c04a8423083e10648498d08a14b0bd417b89dca1470a541928300a143192c3aa8626a13f33f42a68d089e8f3d1c629509d82e20baa84dc25f04c2355284cc6b5012540ae211841f205532d665a810719a5425e35a82730125406e147901aa12b014c321868d012a159c0f25081844202547fd8692a0fb420483e8c90a12717447b08ddd19d2009c848c10b00bd) (ReplayFast.packedGroup 6 0x58c027805700de09a48948095013e404489cc1f31a3544662a685751a6d06a66a386e10e8619040b1816d009e06a40f691371a86344c0378269223106a66a386e10e86190480c816302da35d40d4806f2252350a0d4c2c5035144a602782691a3e446604f80949a970cfc1404d47858a1e7488c91291a8e06a60d481e89a8f013c02b85d11a9a3d841f58d4b06ce0dd423d8d47075d44de80c8d7503da34ea894c16d058a446489a9019225207ec6ba51358ba244546df512980de1e740b18269202e07ec68f5119a0321e7408b82d902c605b403891190a9a35dc68b82711aea07b480b8d3aa2330b1488c9128a267354c0f68db4a253173c0f4856d0352354a88cc07120321e740b1816d0b9e15b46e38d371b0609a480b479d8f22045c16c816b19aa406466b879d058a4464675854d0d6a33d288cc5d1222b0fac01081e8a1c70f041d8479d82d605bc679911102da33843c88cd52032335c134816319a2027c027806f012a190c39986c30d6a33d42f4832f067e337c0f98cda886f13fc21b479182c605bc0b6816b009e1e748718cd119c233cc04f826d22221e4488a80950c821d0c34590499fb6077c8248cd68f2305ac0b690e319c209b40b18cd1013e1e742ce859303b60bbc02785d70ba60d8466d833f0f224462871c16300ae44a4871911f813e404468d50e38f3a058c0b7816b009e174488f826d207a43740858cb31a66429c05c8c8b025601ac09691310d1e1c7487151319fb6077c8248d16a07b013c81e871d0d1e077c00780051fd944a63ce816302de013c88f826d226244a4699810b207a1c743478fdb03be41246c0503d809e18b432c903ca263447c136879d02c6013c04f80971916429c87e8cb31a2e04240568fdb1fe203e2894d11f04da1e7402785cf22521ccc321868d03be003404a912f8ada44b62138fd4a253447c3ce816b02da16742c981db05de045c16c81632252448489682850b9e29a411489730436345a896c1630b9e17a4895c56d1a6d44a688f879d02d605b42ce859303b60bbc2e89125051229c288fc79d02d605b42ce859303b60bbc0b1816f009e17442e790a91a42371404f810b00be1894314862b0ea61d0c39986510cfe448407c80fd156202ac26c911ea24f15c469b51258ba2173c558831b14bd448e6958f611a5144863408657009e174408580f901fa02ac269911f825604b40c8511d812a0cbc88bc643221f1ccc361510d809e174408580f9031e02ac887479da21a058c0b6816b009e175c2e785d319a2338404f826d222e0d84885833f22321e7419287b6a23305ac0b18cd102da338419f816f19e64444813511782d605bc679911102da3384136816319a2027c08b82d9009e174488a80950c7a1d4c3189117190e009c88c90dd195a02e4095812d00f201dc1f6822f07d208a46758cd707e2153488dccef0aea33d288cc16b222e321c013816f19e644440b68ce104da058c668809f009e44547f34ff99ff218f288bc16b02de33cc888816d19c209b40b18cd1013e013c88a80950c7a1d4c31290a7195a00a4086805ea22b01bc0358cd7222743f464351118ba2107c2118ceb1ec233a2886c16302da013c2e882cb2152348404f810b00be189431387530eaa18f43288633221a024413082671b1235dc11490fd045a08bc64c801d00ee443e096812aa21b05b40b18d210216027c0b78dc5009e17448868cc1015a03ec23d8dbd1ec236fc038841f012944360b681631a42027c0b78dc5009e174485380b9193204ac035812d012a107c20c8423211a36fa885cd890596336a884d0330cd1441e8358ada9ff7005404a8ffb0c111a5e38e8696a20b34f48018d72a20705cc6c05101a202343a122c1ab0489440617e8d828db31d0c36c50ff8356096287ec2470451416e82d8094a14318fc04a4ffd85fa02547fe811c8a3f025421b851f0c79035e014804f013e04bc03090a101ad43ee04f81631a2943e605780ad19f605ac66a50f79ae60bf46c4500b8b9e402a87ad0d3068d325e096813121aa325a122c2450455437608490dca1e741fc0c750ef809e025c87750f1813e025c68d8d1321aa322a877c07700c243b683b8634a1d702cc07c50e985fa087a873c31b06854396116825aa1c7191431c80950832107c211908d1a5543862038df48d731d5c35c50df809e027c0c780f9206619fa86ec10d19a1436e37f86c70c75436634b90d78e3a18e286ac24f20cd434e3a486cca1a3433c4088a29019a230a867d0cf0196033c49450cf90da034c3f650cd8d2e0054865c71d0c29432600b803b02c204aa863c7330c85430e2208fce8c3f187c38350ad9eda140a7ccc5cf06960cea3d9c75d0e271d5c38946b79f321ada3a4c74b0e911c0e32280948c931d5c38142fb851e0aaa16cc5d105f60b6485687b302d619246c48ce100a2058c69080a502de37148618d77045a40640108d5f07d609846df8071083e0b5a861c5cf218643162b68dc6a187109c12f806f20dd42f60f68da2a12708b46bb464982d6175c2e986492126430c86050938bae16742c982ef05d240640f682f504aa42aa324c5d70b3a164c19e90ab20d60bbc17490190c9141ae19e906b21263d22855c5cf1302271418d89888f6742b468182d905f6175c2e990ab19f61ecc1ae836105ea42f2855cd030bae173c2e990192156))) (q (q (ReplayFast.packedGroup 6 0x6a4085809f009e04c40c786f30d020bf43998d550c6e08a4117802700ed32ce87e8d5505fa1bcc0978cb7050e3f5a379c0b300da3fb408e43a982f203f4085809f009e175c2ea85d30596340c6d1909100da02cc379812d02ba40d40c783610cfe1a0487e87430e6635dc30686290caa190c13380fb012a11d46598061002a0ea41b390dc996700ac0ff8d428de703f41658d0300da424404f80f3009e422c6608dc321f20094013802b005a32646a18db9010a021c86a822f0806442c6df8261082a3f620d4c10b013e03cc07e804f0b9e0cf40d482c5067632cc1658d0300da40d484590911982370c87c8025004e00ac0168c991a8636e404390d50806442c6df8261082a1bcc03350f981fa340c059806d0216027c02785d100c218943a986050ca2005407d836708ea0fac6df836d21bb0ed46de4cc1a11603f468180b300da05e407981770216027c02785d10b9e424c03086250ea61814328801501f60d9c23a83eb09f636fc27e8cc0a1270094013802d193243ec6dc4cc181fa340c036809f009e018431286290ea61d0c302867f002a06441b58cc11b7142460d081a72125422e0bc80f301fa05dc2e885cf21ba370c8458db9078236f42449090a1bb0f0c86e84891b79422e07e8d03016601b40bc80f302ee042c04f804f21f203ec32887530c6219ec660819109fa10ec1f6840721163262660c12f0262330464c804321f7101c04350f98ba2173c23a90918a1a13ea81ac0fd0b9e0b1419d82cb1a0602cc0bc80f302ee042c04f804f0ba204b484881910cfe1d0c3148655206a03ec23a84fb21ba14346e150dd87860f146de8db921530dcc1da50918bae17540bc80fd02ba173c162833b0596340c05980f302ee042c02785d109fa13ec23a80fb0ca21d4c3129035091236f41e083c31b72370c820c407087540d6085809f2057013c0334fed8ba2173c33486670e861d5432a867d01f6064423a84fd09f532ce19e85cf03520b1419d810b1abe0c5c18f88388353042c04f80fd009e06a410c8cfb00da43ac32886570ea61ccc3128643196602547f68d391ff300ac02f4fed813e013c02f8025004e323c86a80851ab2092484d47c7804e1f1a659c5cf208a15b46b842198432042c04f80fd0b9e40f413787918ada343a10cc79d0432042c04f804f21d619443a986250f22324c013805e8f3b042c04f826120791e46027810b21d619443a98625013e173c3c8903d00be09bc015856d0f391f1e09880768f3b360c1228d528f23042c04f8267207906a60d485d70baa05e407e815d0433013c085821921d619443a986250216027c02785cf207a017c130826704de00ac88290fd19650866085809f01fa40f4130826719fe43f467e41a98bae17540bc80fd02ba04b4085809f01e6013c2e88cfb00da02cc87586510cae19543a987330e8618943218669023a047c0d48d671ec20fa47f184031aca35ac6b183c3005a01820d4c06d0b3a164c2538d6d02ea0bbc6af906b06320f5c04a40fd8ba216742c9816b02da05bc0b187910f3a06a407e82ef21f6357c6b68d15205642446aa8229045a08bc00e802102560fac0968d6700e2086419f91251ab2448487e8733191e18dc03b4219821640ac87d818f21be1a0487c8733196e18dc8538077191d03f63ce816302de05ac2e79019221a086489780fc843317542e885930ba6166c037806b00e2345c6488d7d211e3d847f1847b092a14846bf84ff0f8d03f680c81a90f3a058c0b6804f01fa35dc68b809f02163fb404a864104321d0c00190409fdb40642e78271196715b46c142198f3a058c80c8d170216027c7fc40fd8f3a058c0b6816b009e174410c80fd21ba042c68f8d210c6632cc134802701720254095863d025a1d4c3188077046644e207ec21903521e740b6804f01fa000c85480f904d240d207ec21903521e7402785d101fa04ac0558fec8433058c02b809f2022025c10c8d1a81fb058c02b80fd223e05b407e90c5222b013c7f350c584d2097c6c440fd82da013c2e780fd04323fe404a826904d643127fcc04f1ff118ce64590a71965086608b82d902c6027c0518d2f19163f8c88c8d2a81fb04b408b82d9009e025c07e82191fcd03f604b910d03521e740b6804f00ee18d431987430eaa195431f80fd012a11d423d8269077636f2886d01903521e740b1816f02da013c6e28d331b02027c0378269222a025431e86410ea61d0c33d8655221a0cfc6d881f31b39445680c816f1b0201bc3ce81631a66042c2e8913f1bda3d841f58de1003e0dd420b8425025637446fa8dfb025a00b41e08fe3194e15d487782331b3906a63ce879102c605bc0b685d1058a06a46b68dc51a6640646c08db100de09a40f68d51202e44fc88a8deca27f173c21091298ada37ea0d4c79d0f22058c0b6804f0ba206a487d8d5f1a2a042c6a3902b21223554114822d045e0074010812b07d604b46b3807122521d543198077191e43f46ac833f227b098c7ec51298c7e19f404a831d031d42463c8902b1a8e1e740b18d15021605b46af90fb009e01bc1348fe6a057009c0148c8f214e32da6a3c5d1205506a62e7912f0f3a058c0b6804f1a8e1b743a98625035200ac89490911a4144a60d4802b1a8e1b743a9862520321e740b1804f2252345c848c09f212144ee1388d82a253351c37087430c82) (ReplayFast.packedGroup 6 0x834885436f84de013c0509026859f019c164879b01fa059c67b8a710b9e347c1a582cf22550d061168d16859f156c049402580ce03f430982c9004a340c0b38cf6859305a40ba8d20804b03cc03386130f360cf40d4859d0b2629c41778d21156e00941308267154a442a012d091016601b402785d10b9e0b246e180a30832025431f86410eaa1d0c30486670dde1a2c0f0856d1b8e14e46de8f611b7e129c08f812d203a013c00a83db004a009c1f6808719310b266908ab71b460b3c164909101660cf4027836f03c21a3c38e86e506e236fc20f84a706810dc62e88f6107d636f41b3847b08460eca1b7c5d50b1a173c2cd856d1b8e14e46de8f450a36067c25082f901ca11ca1a0c06d009e191430a866d012a047c050812d21260d0400a86cb06de0dc439dc7570e76162255bd091016601b402785d10b9e2adc0ef868f0e3a191432c80ff08f636f47b08dbf083e129c04a8ab1014613646e1851b154d2ade13082671b122a9632b8d7694e306a403385cf02ce0cec162805904c2099c68d8d170caf0a141144059809e02cc32b8d2b094e107c036805722621a3c38e86450c2a1964336809521d603fc08f901100b211d423d812d1a5243c40d183b506ce005232bc5d11ec20fac694802108f608b407f8d170cae099c7f78fda8f3737140b38d328c2706a403380f301fa013c2eb859d0b26173c18a826d05960bbc892906b0c26194403686a302ee1e6c6ce80a1207a042466481e314d20bf408c8d8111ba08b41148149035609720f1ca7103c61a3c38e8645012a158c35a8dfa94e3173c2ae91288f3708346d8479180da09b402782fd02323604116822921fa06841178ca703be025c013807721ae1a3a351c2cb04da05a4059806d009e17442e787911a521a8c697850d09f611d407f86570e661a3489846a382d2013c05184170d451e460b4806d009e17442e78f61091234ac27d83d70a1a34bc05186a3812a19043a1868b22611946686816919ed184e83582cb224a09b407e85cf0c2619442f487908ca303f402785cf0f361a8c23d84dd1a0e194404a86410e861a2c85d46a38b9e1e6c26880f301fa013c2e885930b362a9424a8f611a12107c32880951fa2190400787431ebd19462e88f6101fa028404b80a319fe322468590fd213e15d46874613862a03cc07e84d102ee44942e7806d0166182c18d811911ba06644128ab709a613547e8805d1519182e059806d0b9e29a427084df1fa2205c02e8a568353019c07980fd0ba216742c985cf0b3633ec68a816702d20bbc6af8d6d0352181c2538d671ec20fac6b28495004211ec1168d5505fa297418f8b0c8c0f17442e79125062e0c7c58b41a980ce34540b48d6d1a8e03cc0b38d5f0b3a164c17780fd19f601b402785d1035235541168229004208bc1f58d67094e0ae41438d59014244f215cc5d10b9e29c45b2832515a506a60338d1502d235b407981671abe03f467d85d10b26173c2cd82fd03522b7c56984a709be359c7f08ad08353019c68a81671abe09a40b48d6d1a8e065c0d48d5906aa35720d4c0fd19f601b402780a11fb208bc1198231191e419c69c406783520ae403386070c160b147cc8d5c8c17181c0d482b900ce05d46b68d470c16306407e8cfb0216027c02790eb21be194432b81310ea61ccc647867b0c8643f40ca80951aaa13fc1358d6b0aea35c2303d099057108662b6809280cf05d4085809f009e184c033867f0d021d0c39986290caa1a8402f810b009e000c07d84750432367423d83bb1b21086604f860680cf184c0ba810b013e013c0ca818f025a019c32887530c4a1a6c02f8025004e00b43038d9d09fe0862303c261050108666498d8d21f63662033c09f0216063c09681950c0e174c2e78219058a0cec2eb81790c260d940ba80fd009e32bc03680b3026232cc07d869f0d46325c3a1871d1b3a329c6a886290c8a0984022808700be019c04a802d085643846e84caf99f2343464b80fb015602b465780491e9d181e309810b013e03f402783a90c4a18a43a987430ca219fc34f8195031e32cc67f826104f208bc1188606996704b40ba80b3025e04c407d8c971b3a329c664826104f208bc7eb4c978ba2173c26984d910f9184e10c82c502ea042c04f80fd009e3e646808db100da02cc3098d410056068c1d486250ea61814328801501f60d9c23a847b076a36a2309c0fd1a0201b4085809f009e091464b8d75031e184c1338681012a1ccc20c841f084618dc8468daa8753013c7fc42b98352042c04f80fd009e0ae41d4879d1966340c6c480b321d6437c328812d02621d4c8458c990c4a018486a802b1a8532ce15c83a90216027c136903c87530ae40bc80f301fa05dc0d4810b013e013c67d8d5f016643ac66090df0caa323c096812f0e8632dc3608fd71fda355413482c785fa0caa15cc17901e603f40bb84d10352042c04f804f075233ec6af82cd058e33046478db9025a04bc65b8fd71fda355417e82b91966209a15cc0fd19f6357c6aa82fd04d208bc65b8d5d00da013c2eb85d31ab20d8412a82b913c20aac35686d30ec6173c56f8fd9208a17aa7f6c22f009e43f41248d591a72098c015827900be41dc34f4db99982323c07e8cfb0352042c04f804f031e1bcc340832305fa1ccc6aa86a1045243f411782791ab1330607e8cfb00da)) (q (ReplayFast.packedGroup 6 0x25432087430dc20cac1b78d151abe359c6ac83df8bd20f7a1b7c36f0ba6175c0b8816506c217442e781a10346424411691050bd2345c6be83df867e129c5b2436f884e013c03680950c821d0c345863d0ea61a6c2e985d702e205941b081df058a157c2f483df06de34ac25386068abf35dc6c48229045e09f21efc5e906de0cfc1ef860686df01b421385d10b9e2d941b783df894e36521b8c5d30bae00940b8816506c2109c07e85cf19f6340c67b8cff0bd20cfc3db836e83c700940b88165065e109c07e806f03c633ec6818cf719fe0cfc1b7432f884e06a407e804f0ba20cbc16c8cfb06e240a467e909f012a15347b083eb0c8241a4683836706ea1d0c68286e121c50dc607e804f045a43f401081a1191201ac0bb8539076e341a197c427035200940b28171009e01b404a86410c861d0c39986e10d161c6c0f1832b065e34546908d2b1a2e17a4253822d09d600748988475058a0412197c4270352013c03680950c821d0c37081e30656190c399871b0c7a1d4c3128631004a05c419783df0bd20dc42538d7d045243f411787c719410f7e0368d77045243f411787c719310dc60d4802502ca13ac273847506e20eec6bd437181fa175c2ea85d10b9e43f4122815d127a05fc09883a919190cbe21381a9009e01b404a86410e861b840f1832b0c7e1d54377802502e20cbc6b384a706da15041f0432f884e013c03680950c821d0c3458539209617442e78d771afa17a42538c2a8657013c2e883cd07d600841b38375045a35e46aa832f211d078e21381a9009e01b404a86410e861a2c370863f0eaa1bbc349863d0ea618c4012816502e217440f18f6107d20fac1f6836706560dd42148fe306e2157c1ef8c9f026242322afc06d1ac6323c016813100f10f7e0278539208d0dc60278d151a523494197c53921c50cae2e8802502e20594213804f00da025431f87550d261bbc0f183eb06ce3d8432087430dc20cac68a8d2f1a520f0c804432b80b200940b285d30baa14842e88171084e013c03680950c7e1d5434986ef0c861ccc36181e307d20fb47b0863d0ea61be431885cf065617a417e832d16562c7c0c284ff211a14e46b5432b9b8636f427f83c30861078e03684270656357c8488dbf094e15340f1432b8b9e17a417e8543165d019e2e880671a410b3e2a68b12835300940b2817100b203f42e8809f0142025c0518cf71a4234cc69b8d1b191634bc87e8fe31a2e019e69582fd0a9a129c589402580b2009407e804f199a3354679806d035244440338cd7045a008435a8cf504de0b3c0bb80a1012e444c66d42cf8a720edc67441779fbe0782033c0250b9e05dc0128cd504ce01646799111035203f4666806d009e17442e7806719d6129c2a68c2f0bd233840b38cd1013e025431f87550d261bbc0f1c2210ab20f7a033c1a901fa3334036804f0ba23d841f483eb19d20fb400f801b06ce0dd429c8ce5005a0f041d886dd0dbe1b843a987550e861b5430486410722005404a845d015e027c04b8cad19a2321c0a480ea80b300940b9817519c205a4668805919be0cfc1068cda80b300940b98cd5035203f4666806d02ea3384136816919a2027c2ce859305de013c2e885cf00b207840f1856d19b633d429c8ce91ec233ac21080950c7a18fc3a987550c621a4c0338cd705fa153411241e381fa33340368ce10bae174c139836121821ad467a855f06dd06a60d081a7045a335a02cc04f004a05cc0ba8ce101fa333466a816919a2027c02c826d0d0e1d4c34d81a90502442a0d4c173004a05a4668809f01fa33340368cd502ea3384136804f0d1e1c7432280950d161d0c36086950c72173c0338cd7034e0bf419682250ac605de2b68cf480cf03f40b98ccd00da05a4668809f045243f411787c7190d0166036826d0ba2412434786870d161c743a987430c8a1a6c360809506560bf466b822d0452008411783eb04f233ac66d8421082a446a012c04f0b3a164c079806703520094167831504da0b2c177860b00b2163404b817702d2184c8988c8b0d1643f43a18d170d820b1a0bbc2cb062a03cc07e817703c602cc165826d009e173c1b882fd065e077c0d081a30ada08b48828d3b1b0632442f490d5032e29f2197c5d10d1e1a2c38e87430cb21b0407f832f09b2137c15c819b154d1636165860b016601b4136831501e603f402786e502ee078c2c681a303be1a3c345871d0e86191432c86c1012a03fc271832e8dcb0b2c136860b00da013c0b4861322621a3c38e8645012a449c351c5d10842109489141e3862a03f40bb8db11b3a0d5415c879114a9016603381a9004a0b3c16580f30b3a164c18a82ef0c16013c13980a10d6a016430981e31bf5184e165860b062a175c2e9816906c20ae43518a7883c701b413685cf0c26360417e8a6903c62992309c5d1045a08a4010822f07d63f642108dec80b3013c13682cb01421ad4305806d01fa01641b886130bd2109c88e4651a22e0252309cfdd220208bc114460b84da03f432890bb0d0e1a2c3a987430d361b0419785e91a1e15c467f80a1050116362e7837105fa44142c68355057229f408c84d711960664539458d9aea09146a043718ba2182c52f42cf81fa0b3c68180671a4206a4079859d0b260bbc164879b004a2adc1b886b51b8d0dc66d180fd1a0601b4079842706de) (ReplayFast.packedGroup 6 0x125435a821f044a163417e8b13160e2c5c372854d0bd2157c02c8cf28dcb37ec23d8cf48b1b166c2c983a3092a17446e28ce11b8e370c64c847b1fc61b5460442258b36164c1d184950ba2173c6bb8cd71b02360c23d85e91819087e35a859b00ce05a42c98165074612540b380090146025c05080252032087c372858d05fa01642af84a7044a367202cc6e700b2329c7f18df480b3173c02c46e799523f8c6fb455f9be237b42f4855e844b009480c8009012e028c0338169043e059c2c682fd02ca1b9405986b5011a03f4814836d094e37ec2a6822503d635422c6cdc51b863264253858c8dcb1b946438fe319dd087e6c08c911afe129c7f18d7c80cf0024050809f004a346c03390151a3d019e004809f012e322c0518d2f1fc634ac01290191a2e087c69b854d0ba2348403382fd06d62c4c69283d1080e2be2033c009013e025c64580a31a5e3f8c69580252032345c10f8d370a9a028468d808d01fa40a4690806705fa34cc0b98cd1016608940f58d12844b013c01581a5219a089210fc009013e087a323ccf51b8e02cc17e81228593191c04a42238a9a0b2411146e599e6129c67546dd9bf6129c36e46c18e861832197c32f0d811b762e88fd28dab15346df46c19aee09ac6e346a38bd20cc231cc0950c7a1d4c31280628c53013c08580fa801300940fb80088abf166c2688593074612542e885cf162e2c34253847b19d5147e012901901fa0f8616c909f1a1d0dc62e885cf0bd2129c49e432f84d244ea196c4ff0a3d0cae83b86fc8447088c2ac83dc859309a417e80110026048c1ec82248013002401281fb1b0d016623d85e9161900262e7856d065603f401290192052013c045834100b20b24012901901160d0419580fd2052013c2eb85cf0ba6157c19680950012190467b8d1706c21d0c17e8adf15b61b842a6832e865b10841b8400982d20cac012808b20320d04164855f01fa40a402780950c7a1d4c34d80090bd236046d881ed07c23542004c0fd004a4064814808b0682013c04a86430e661b0c0b282c9065a002466b82fd1999002607e8025203240a40458341009e025432187330d860b24196863d0ea61a6c31281650656157c2eb80091aea44dc0f6802b04aa09e402f907d0212409465c400981fa009480c902905fa0b6410d80088abf03f401290192052013c69b8d8302d237ec7ea80950c7a1d4c34d913307c308c413c42c9804a40640458341065603f4814804f0ba20b241f08d0f1a6e44040b2816919ea37ec0598fd5012a18fc32087550e86199c3708123094e37c47b083eb1bca0d9c1ba847b075e0f046ea43e1809e03f4012832b011640641a082c907c2150c2af432f86e2013c2e885e90aba0cbc0b48d2b1ec20fac694836706ea0ec41e08d24865f013c2e88ded1ec20fac6f0836706ea0cba1b8c5d10d46109c1b8455fa05217442c985cf0b36345c67e903f02ca05a404a8cd71b02190405985e90e8619542a08d7d211e3d8423d849501fe0c5c58643e1a05217442e782d920d60b141f08d17207e05940b48cd71b0202cc7e885e908f630bc253908e87c3174417e8f490bd2157c1f086930eaa18fc04a86a306e310940b483708abf108404a863f0eaa1a4c1f0c23504450b2680c902900b30b246908d031b8e35dc6e2816500b2338404a80b30c7e1d5434986ef0abe153425383e1002642222afc0590ba236fc89a8f61058a36f423d8fd0865705e401290190bae174c19586b501160d841a0855f03e20952305c6e71bca10746f8455f81fa009480c9029009e182c08586290c721b54118855e8c73440c66b46299b8a05cc670460b82f203f401290192052013c2eb85d50c52182c31c817300e6009c0ae86c104661b546818ce1211604c487746d58b9e0cfc1b790ab1fb2262c2b18d0e8d83175c2ea817901fa01cc0ae8173004a406402785cf19fa35dc66b8131067e02cc37990df064a2412314c04f0056017c31487430d3e09f46a582311aed18e6012901901fa013c30581730c72334c6a18cf9191a407c69d82fd0de518e60f880248c2718f404a455f804a157c0b9860b9aa207b46d8458d9fc636fa2afc10b19a607b466f436f867e0bf44ba432b8b9e44bc07e8025203240a402786b501160d0404a832b0c7a1d4c34d8d4b21790d0686282631aed0cae04a82d70c7a1d4c34d8d4b1aee08c46a140258b9e15b4012421f8142028c68d85751a5d078e0d081a7068101662e8841f084636fc7b08dbc804b00940b88059035306a413782711abd06a66b8826d1b8d01660d4802502ca05c402c80fd009e175c2e885d303c635c46878d371b8e37ec7ea806d012a19043a1868b043e360c116802103420fac6f884a703be0b1430390b90571087e07e8d0f00da013c7ea80950c7e1d5434986670ba20bf40d3821f045e332c08e81210022000c2538df11ec20fa41f58de507da0dd482e8dd519520f047f18fff1bed078e0d4802502e2016407e85d103c635b46e28d0d0656360417e836f084210941b8d0431bd90dbe1958d81034e03f4686806d009e174404a863f0c821d543a186930dc208942a68ded1ec20fac6f0836706ea14e4197d0e31ba10cae07e8d0d00da013c2e8822d004206841f58ded084205dc29c83b71bc1078e0d4802502ca05c402785d70ba2173c2e98427065e0d840f1837100da)))) (q (q (q (ReplayFast.packedGroup 6 0x16742c981a8858f00246318f470f2232020d4c4a70572059417740fd8ba603f42eb835d00b21ad410882f502ca0b3a02cc6b501fa157c03685d70b3a164c2e785d306c201646b38d951be234ac029833f014a1a4c6f6817305de33ac86082cb14aa29f417e856306e235f202cc5d30bae03f41b086b5001201640b981a90452195c1638c570422347a163c22f0b3a164c17782b90abe01b4163833f014a43041eb85411ae2014c7ec42c78b3a164c17785cf1ab2368488584eb20d615441638a5914d2020c2ae88d6858f0ae42e7811906362c340418a94835316742c982ef0ba6175c1b0855f03520b1c68a8d171a6e33441658666858f0ae4036833f014a43041eb898b00a2025432187330d8615046b88d8305960b1a0d4ca5f21ee441a02cc5d30bae03f41b086b500b206a46ac8d1b05c236846ce80530c8d1a4e0048c791be217442e785e916ca2b7c08c905512091a2e05482d689d715048604371845208bc7ec41a98ba6175c07e83610d6a17443498371067e06a46b890451ada129c3d6864686e30dc469941a98ba6175c1b081a9014a014c21085d30bae0d84323842100a601b427541a9814a014c2af806d1bf644b4253809503521edc32082c50e861a2c10281df0346354a349c0090ba2173c6428c571e8e320419f85e916c9078602981e08caf175c80282288c8f157c03685d10b9e129c2f48b6510fa062c0c384e7012a431c38d460b801232146318c570a9a0bf4323460798f208446d543e1867e3f62033cd2b00ce00ec004806918f1019e6be8d950bae019a1b7c643012901662e985d701fa0d841b78fe500b10dc62538211035101662eb85d504b205741b882fd07c2181c2538d3300b2329a303c5d115a625f419f823319150f862e88d1b1926367409884a711cd0dc62e88d731922345c6c08131067e129c47d436f801217446318c6718ae3d1c17e86068353175c2ce85930ba60b9c1ae82b881fb03f435a865707c103f61b780fd001231e41058daa81fb15c40d485d70baa16742c980fd05de0dc40b4860b048a43f40ae820f00da00242e88c5f18a2321462b8c5b1896014c1658421006204c404c88d920ba0f4c468460b8b3a164c07e82ef0ae21a4a1b8c59d0b2603f41778571041e0b3e00485d10b9e317c6288c851e8e32041658ab681fb15c407e83a302ca05cc305905500d2006401d822d0ba20dc417e86c1059e1e444738aa71a6d1b0625386dd1a66329c2a6813111dd0dc66c18c911a2e0dc46c0460b8012175c2ea8c851e8e320462b879118c643f40ae8371189503f607e836f801229ca07ec5930d6a16742e7836f1ace37c46ec86f30d6a37c46ec85d70baa17442e7816502e637b42f480fd18560bf408c8d7d12a643f40ae436f8d6a06a42c9860b209a01b42eb85d50b3a29c4177879b02d20dbc3498215048a43f4114822d02ba08bc0d08a771586359466a8d150dce34e41b680b3026200c404c80150d8201da561c2cb19d233446438539013205da53bc00914ee083c62f4a77841e29da46bc5d114c62aac08c88d694ef002463a8c4b18ae14e409888d68d27083c349479b8d6a083c3cd4a718b261ad42eb859d0ba605940b9879b04160b9c1af8a7105711bce1778ceb0596298c56182fd063635f43798a768ccf0bf433346938012318c17e8692961b173c46e88c90636232a3cdc0090ba2173c62f8c8518ea3d1c3cd8c808d831b0431a4ad1a0b601ea349c00918be31443498c84956f17a45584aa7826232a2552c00918ae029c63e4a73841e31b2538c4a71b61193e399864e9317262c67a4a5f9b2a35cc2a68da0868343141a08d729317153466b493da00218923e3c0951f7218f2303c33f15a50ae630382b88f6f0cfc15c42e185c236823cdc5e90a7230aa3c8c5d10b9e0bf42f48b168e330254377863e859f17446f08d811bf63d8417e82cf1bd91bce143822886e304c41b846ef8eaa1bba002c04f012a18f43a9862500c600140bb46e79aaa43f464746e587da10ca370c095206203ea2cdc0950c7a19043a987430c4a1b842cd83ae8d270b2c333c54d14c9088e33386930dde088a36ac3c50861191e19f8ada8a3f01b428f459b800e018a111c2fd04d201b4111458d859640f22afc26304da356228fc0b305963f42275c27105ae08bc11581ab047e35421b7c20d1b6908960fb857c843f009c03d40fd9be2173c6ec8b2a80cf328412c805984660dba012c5d107d5002607e80090142025c051802519fe32246858fe30aea147a012c0090146025c2e8806702ce05a402c8ddd043e1ad411280251b8a37b46fd82fd059d0096112821f0012025c05180591bba019c0b385d10b9e13ac5898b17004a17a436a40258b9e087c2e884eb162e002405186b500ce37dc0128b0709b2146c587402581fa009480c9029043e019c0b28167044a002435a86470cd21d0c32a8cf50166013c2e8847501f6017457344eb80ce059c01280090142028c11282fd1b8640642bc90f6844b009402c90191af60eec01280090d6a40646c1806702ce35dc0b48d810bd2059466b80b3043e023c02785d10b9e11d42758719175e1d0c02e865501f5087e02c80090142025c0518ddd043e37a42bc8d94843f019c2538009014605a46fa80a10af2367202cc06702d2059c0b280090146025c01290190ba2164c2e7859b0746) (ReplayFast.packedGroup 6 0x1bc1348ffc85770c3c15d4a71898e102a1acc35906a61792534c4910209297e0d183a91fd2077a4c5c29b0575254e2e085fb09e617d246bc027078a0fec03088d1a1da01e22b9c5730bc921f68108ff48f6f0a0c82b457b8af617923d8c097004e017a3d6c4cb0bc91e9628d84a08f37064431f86108f2303ac07880bb05751d6e1b483ae8eaf064403c8755a0da19f23a9c379073d1d2e32686348e8741fc0c84741851e0bfa39fc3fb00f11cf62bb85e48e73094c2f2473786e60e6a39ac02107391cce3098ff48e6300740ec472f81f6442408f464f81b2193c308472988ea0ef2393d07700c51c7e30c86a48e3b184c102471b808a094c374c14f01091a0612f86e88b131a042c4470fa0ee40aa386c40701111c1e1b9839e8dff413c31646f79fd6017a379c69306890de61bc83770b491bb62fd85c109e617c2375c25f04620694374d03704411b7604d8031047a1b72373c49107750bb6085861485cb0b942cc82ec8dbb01ac81d46db80d62b420bbc05302ed1b5e13790948dab01bc87446d381461b5221bc419086d1b461318d4a8a3f09b428f40d7815e035a363c4cf1ec9087e035821e8d8b099c832400980123d1a031c04f00c5017e027805e80cb013c0324061809e01820efc05303bd01ee035807a844301bc110411f80da047a091c06d02450ec602a83b080ef01ac03b43dd80e20f721d7c055075d0ece02a83b2824301b409041e580a6079207fc05101fd03ee02880fa87b701c41ed407980d601e2361c74b0e791b063a5872e8d7b1d2c38646b38e961aca32fc74b0cbd19ce3ab86728c1b1d0c30646858e861a12326c7430c99184e3a986128c0b1d4c30246ad8ea61bb2349c6d30da11a4636986bc8d1f1b4c35646798da619e2331c6d30cc51a1e39487268d031ca438746778e521c1a333c7290dd5199639486768caf1cdc39846558e6e1ba230cc75b0c311946363871e8c8f1b1c37f46458d8e1b6a321c71d0e691906399871a8c7f1ccc34046098eaa182231ec7550dad16263a085888c671cfc2c446198e72162200ac6190029184630880148c1b183400a46098c120052302c6050029056604f804f02b1185605980f980a203e2305d06b21810afe2d482be858316a416045f78b9e17da2f9c5cf0be517c62e785f08beb173c2fa44b78ba212da25cc5d1097112ee2e884ba896b174425a44738b4e11ca15ec5a905790b0e2d482c2857716a415d4607801241ca2b8c37b0769157e0048c8089d7002463e44dd801231e21ecc00918e90d8e0048c7086b7002463343418012318a197c00918bd0b860048c5a859f002462b42c78012314213fc00918a509e60048c6c82b343cc02f411d80da02bc097811c82af05642f18156848b098c052833f04fd081637c843483f307cc7e880ff09c219640f1833083e7137c26e8651066107be28d819e83c71c74362418f86c617741ad40958d8e1bda02cc7530cc900f60c78dab007a058c02c403d831e368c02c803d031e019c03881170b3a164c0b582e905b2174c2eb835d05720f5c04a901903de0d040f183411b0e347c02880a5067e408c7ec41e380e205ac6688cdb065e0cfc167409580b2063c01e8067041202520c7c05902c6016401e818f001231e40fc8d67040a35340d18dbf0abe05ac67580510596077c34387530d3616742c982ef1b2a045c16c85d70ba60d8469580a5067e295413c821b045e1a420c7c211058d02562e985d706c205ac111859d0b260bbc1638071022e0b642af82b907ae0f641e9832f031e346c68a8d130596078c898868f0e3a191430a8095013618cc0568244831f157c0b5822305c2429c0f980a5067e02547ec863d045e1d4c11490570cf604b40c742e185c2195c275833f20fa3f62275cc931a7a35cc11b803115a10dc600a90cb0d1d063e0c78107196a08c465c41f38446356465d8d3d2216068c7f981f2865f05ac6688cdb19a6029419f8fd9045e08c41148cd6858f01c408b82d902d600242eb859d0b26174c6368c6718a2058c131805106c2404462b82c7067e08a480c822f05de3f641eb87b6859f40643d886b513150b1e038816b0012319c8088c5118ae014419f82c7189a02b4083816f1902107c04a863d0c821d4c3a1867b0caa065407c80fb058a134c15c42c78012318c63385d7214e312c12c82330a9242aa0f9c0ad020e03e201ec009007a07cc0fa8c6a848b00d400a403d80b2058c01e4067801231aa01ec00914e601640b5859d0b260bbc0338069007a175c2ea85d12191088e028805319a9019e08b82d902d600242e885cf18be31e462b8c5100a609b403882cb0ae23214210854d18c608a412290fd045e316c625809900622b441e9816f156217a46404059801201640338c5303f23402033c0590012088c02c81fd00ce016480c86b5001232140b482c680cf019c02c8009044731b40fc8da280cf174c2eb822306c2016480c8009059e019c63c42e1814a026464942cf80b2088c2e985d706c207f480c800918ce1ad4305422380b20024170805900120b3c35a8059203240a40fa9019065e00246428c630842153417e87a504461d5431f80950af22a92170c1f518d90b3e0fa8c7880b3016468080090422314a0d4c04100d1016602c80fd9b4600241088c6c80b301640b480090c0e03f402c8009035232041088db08353)) (q (ReplayFast.packedGroup 6 0x4116520854f1485410e7d684628d17098c345503f9496153c528503d8a9e27fa37ac4210de932ee2dc8cba8eab02643aa475781321d5a003c0a3000d2c3e1348b0e9ecb02bc7b24f3d80623cf26aac5a71aa91cfe04e873e91af027446b46d584d21b5281dc0a7086d1b4605286d081af043406b4ff1882a3fc27bfc02f1efd371e2678dc6a06f180465b4d09863e3e7210fc097043d33f603680711a1201bc3078cfca06b1744095801f07d605b401e503187d20f9c226837508e540a63d1902780da01bc62850239ef20aaa30fc61f1e65407e085858ca03b3fac030501589ee03c2804c5fb0be940162e283b89fff283c5c980d31221334e0138cd29ffb068c13681de9ff312f47fac44d096d188e2d686229fe718042be4ff186d60fbc1ed41b18362089a669c09719a6017a7f7c4c9062232227f6c5231be13fa626781608d0b18d434281c89fc7169c2504fe19e8e12827efc4cb08e53f762c7858b092905060a080869fb7110423046238c4617aa3abc02f0ead3f5634481de9fa702943704e7380d601c47394fcb8b2e168c1774fb988f603ea709c49f099a384a7d1c5a70f493e66204873c8a33144c28c4f7f826a026403c4f65805e04cc06c4f5f8c9a19a23abc1350ead1d2e01780990e953d5e23a849e9e9f12847a4c49f1e8f132c709c44b08e538467088e15077e384a28cc5190bc91e76165879c9e7b08f403d4f198bfe148232dc4e50ca2196a788c1a303bd3b5610d8f2c9d2f381c74b83c31d313b4e05082610c261b84312800300bd3ab6133905e9d3f00c436d4e758b6642147c54e099da20f0c7664dfb9da60f0c76a4df78e860ea26fac471073d37c62e386190e8935f62d48d7c8ccf199c3a7458d84da16326f6c6a7055d37a60138fe69bcb3dbc2e64de187823c523a5c1350e95377630f8f689bb317e42f24dd58b0e160423e4dd18b5a17aa6e3c083082505de0d181769b8b0c6c7df4dc386da0f6a6dfc31905fd36f6106857c9b731a9c1544d339a6617323a5c0790e9603626dacda11c7536c635482fa9b5713046474da187860f147884d9d87863c626ccc0cf08cd2ade1b48ab69b2b041c7044d919b22042c0868e809b233a140848e9e9b1b07947f880fe9b1338fc75681091d35361e18f8f9d0686360e349876299730c4465c4d818d4e0aaa6bfcf770e4935f61878f3c9af7130c2f245898b7616247d946e3819e3eda003c62b0dc60f0c1d7800700c105de13081768e4f1c9c37e4d7986ea0f926bbc0af0266047a6bac5c30be51a56306869504411bd61ee856b0c861bd2351c2710d4535ce05980fe88ab11546b8c3830b4935b605d8019053a03a2397c0b3025e041c3974d6b8316359e62f85cc9acb0e0c1f34d63833235426afc117060135666ac8d5f0fd2033c4924d5f8196034c4344d59901a22fc0668a249aab112c6a9c5c50b4934563018f568aff15fc2c08d149aa313242904d0f8b860cd46874d4d88a612d465784949a97135c2544d478622020c12c4d43863e0d126a0ce231dda0f04777454d9dce3bc42a68ef69a7b1c2c23f4d3b847a39d269cc4cf081d34de7428e8302623952699c7470d4e0bea697c0cf1f7934ae14680cb055534a61928f389a4b1d1c35390ae9a4311042314d1b8b7e3e1a68bc441019e34562318d1385561a3c3844d0f8bfa17d2683c5b31a0d34367bf875e9a1716cc14a8d068c4318841694d0785a6172c310c6210ea1323e2d48c8e9a0b114c25d4cb7861232da30dc61b075d340e2e085f499ff011c04442438d4e090c15741b9836e06e42d24cfb8e261c8c2814cf981120c440434cf781661b8267ac3e707d633ce26080f099df01c420f861299d7010c123808899d316d42f64ce5807e01a2670cc5f1e61337e291852715752ac655883ae8f671ecc2554cdb804e0fc403c4cd7894e0f6a66ac32b0865334e876807699a302b40598e4a8dc301443704ccd809a008a665c48907750af614d830f057933267bb86cc99830d7c0a685e499770c947e54cb9899e020c0b0476189b2192c28186870ec132de1418364996b13142f24cb38b5a430a078c453096d03b6078801701d932be1bd83b68743020c12e43998732006c1d04cad88060dd41cd4ca989ae140a653c58308c132862268472993f0c6c1814c998b8a125264bc289031d324e26c850299230a3418f82d2991f0c1c2f242bf85360afa646c6bb1eee0bea645c4d1096d32262ff85e4990f1c1435d4c8589ae12b2640cfa30e2926b630089ac98fb18042f24c7998e20aaa63ac0e308e531c62c085ca98db10a42804c6b88c61184061838502c2104c0bc84290a11319e22684b498c7172c62fd0d30689316e07282c098af034c09e4c5382f204ea3eacc9b0ce11f263e4854f0fa93146147830486bb0a0c1ae4c4d80da01ac625c1850275306635d8c0d8e92172a604c441095d2cae2f1840a963f130425d46338a7a195c3194b17808e021a587c2fd06612c361f483eb06ea3d2a568c93d00c52b0e8108630956f00b41e083b1156324f40304aa78076021a3aac0770eaa06420acc33f02b12a9616580f88a2f114c25e84ed09690d4e8278658849f0d4c812814900860944127819f0f22169c28b4a95829e17921aac52d0b490d4e1a98355204a0524021824f010e1e4426585a706b129f626685e494ef0dfc1be85a494e7) (ReplayFast.packedGroup 6 0x34ee77f8d3b1db547d62e891f492d70c7c18d896aa3ef0c6c18051f5a3b6354a06ec30f01ba04a40af51f3862e277a8e0c1292381354e2298d528e7f00cc39f51f186ea008a8f7c0ad01f547b614391eb845a09528f4c02102da0096012803ca3cf0bac0b882e68d531aa415451df8d721cec2528300824b04940ad81650181271e8ef89c6992316e46484f0796620c5c5644f0586360d1271ace351e0a0f0478351d79c12383a605c3e709752fb65f68c0b17e1049e09384b68c4316b43108faaa39b47348eb51e58636295a8f1c02900c147864f8821b14a1477e623821b16611216242848b1ea10a7e14e829f0045476e15091da8e1b011c38651dd8926121c2d251a3a3463eca8edc2a300453b4e0298ed2a3b3062c8ea51d795ba0c9453d51d5885a1422161c0e50585115e2e2845705461692644c4c9191134e60418d38a3a7168c17351d186360bfa8e7c3171071473618f831b14cd472e0818c98817702ec05e85a4a39305a40ad51c7899e10428e2d0af063606d28e1cd251f55470622d84b6a37f11641f346bd8b7e110c1e984df1ee61af425451bd966629ac07b883aa37729e442280f716b9456e15582af051a456a7b9c4df1ee546e63018c8ea36f14946f851b5863e0d0a7b9c4431ee546ce1c791b2933713444cd51b3871a2e2a5f6c44108862fb28d8c179215946be2aa8a1aa1eb0e5423950b3814e1f1a69ec60121651d7e32590f50ebd075669e8744839b07340ea8022a35b154c5b851ab937a154c61f51a98d5a18c28d3c5570a9e270a6f8c5b31be146962ab854f1361468e3858744a32b46543524fe986de190427247b38b6e110c26f87b30bdd01fe03f8fe8a3430a3406782aaa297452c62046c3851a16fc361519f822e056a8cec01d232d3e3e6848f8f1ae1466e1c68fdaa3333e6c664ccc905551976353865c802b194400a4d13819e344a8cbc15b02ba010c0774f979f2e2fa28cac71109553e5e1c4842d1f2e3f6a8c9c04702bd2e7e2da8b9ea0d71c042d7906a8c9f13442fa4449888e1124327519183160d1a7b7cf6f0b95463e14685b305a107fe1af81ff06c146362259100a3170c542fa518987d610424d2c0d9134a06428c3c37507cd44962d68fbc97c72f8c8924faf887a161c7d7518589be37428c1c4d90c453ebe7d78472a303045c257517f8d960d1a8bec5af0b662b028bdc0cb055d1af635e8714a2f316b42d98ac6a2ef3eec15751758aaa2a428b9c9711a561fea8b8c17f027145be2ab8988a133032c0be9098a2db132c03f8397082545ae2168500a0470a340659023027945a62939144a2cf15445475165897e11340269163809211ca30ec61d0b9145862ad82730af9457e7b78faaa25f09cc897515d8aaa285a8adc1c512e1302e21f8c0aa2b3033c2315157819e30228aac55517b1454e026839ea2a315742da85ea9be30a346f84bd78aa22f5a8a7c0cf20854536620855517d5452e2a989bea293033440a514789b217aa8a2c3ad0b961d3432b853aa27b153c89e45bd851a16f430c513f8aae25924cfc99f227e155c5fe513f8aa6267e4cf854f1341229e453854f227d229e453894aa287155c4e15141838a440e8818f30a27f155c454513d8aa6261a89dc54f114f154c453513980e604fa89bc4390a4144d6896913392ca44c62ab8a48a25f05e41a3512d8a9e154c4b1512b885244a62ad857ca24f07146b8c28d05510e061c08d7097c715442a9899c933705e478c499993322f8c2ab855513352f8e4dd855917c544964e1855917d126662a8854f0aa62662022c045010d2f2e2a88bcaa247109c16b4bcb8a9e2f2a890c27304a9447e06990438afe410a84cc31f2131444e8898c3ea23b15442a78be4a237153c4ec4383870614b288cc0d30afe30227d6ca1d0aa22922232cfad08c9445e2aa8b48a22715545f451118aa22d12883d107221b29242aa8a1ea2170dec1f351098a9e154448d51078aa2153c50e51058a9e30d2881c28d217d44062e785c10b4943f60c2817d10fd41961849064a1f704644884c099812172a7ddcfbb0b99415682a88fea1f306143f64f6d8a063db42e34cfb830a33ea87bc17d21d531d6265839718e943d62d68c0ca1e702e407450f1862e3382877c18521d70c7c67050e98492091c10942d982320b62871c11718a1438600f801b01dd437e041831118d731ac2e650dd8a9e292a864d0c91805435e2d690caa19b43d42e550cb819e430a864c54f17fd431e2a78c26a18b0a1412e50c18b720c7c2f650bd8186045c0af4c6b899e1d1c3a786490d0e31aa7c1c4390bfe3e0a85dc5270b5e37c20dac1b50e8142e618d8fab1f021d0285bd0b705f542ae2fa85c313b91c7e146871f1f15410e2e587470d4e1924821509fa17e173284cc6a91f1542560c2813ea127034c06787f09f070a142be4c099bda1d1a230c44108c230226a5c4411a9611867c18460a12330e426b8c2ca11f153c53a508d8a9e2d42845c54f16cd1c863888720a113033486150858b1617927e7c43f1f9d41fe284907d9eda1732839c55d1e7141ae2938618a0d30c6c5925067871a3da2832c28304b91bce37987089f9f16c47e7505f981a1b327f9c2871fe530662d68c18a0bb1ae4796505b8636406a82ac17f1081413e0c28138a097153c5a9504983161f62823c41905ad2fde5fa854f17ed))) (q (q (ReplayFast.packedGroup 6 0x21c2093c4c3024d4b1e2fc92808e4f028c39390daa58b0294375524b884e184a656c0470b4e32b286dc3ef249510ce86d8432a52b011c94a52c386ea0e7a960c011075d47fe3f58927019e230240cd1ff103145268499149118d32062208c810951479618f91e4953b2a74582831716ad283650682fb15d12e7e2db8b9ea57f323c18580eca57b155c4b652bb830a3f0a93cc441019a118a7c0cf311f023cb275ec4c924293a263008c8e9cdf39bc6844e19846e08cc7444e0382323af249ec027127a49e2700c1091d2533261478cc89bff380470c8dff0462380a70cc233046e386295cc21b1a754ade09881909c570c241ae4e1799364702700ce011c2e08f471552b58042007c1524b1f88b22c7a959c5d116254ac6043825aa55f0c340e88254a55b0a4c06382aaa5570c6c9098f04a1db43b410f52a987863522953c5a7093936e63968db90b0a14da952c0a30142365a951c55510c92dfe2aa8b7ea54309bc1308d9ea53f09840f040138026078294ec20718d14a6e2038b16a53341b403c43c781460f1a94bc54f12254a562d38706a52715545c552919256033c4624b818aaa2e02947c3b709294a36147928b84360c1282ed05d0d95448618b8f2d068608548904a7d8b4e0c4453e5289891215c2943c5fd06120cd41ae4b1f963e4a160b784b48e6b006439a528381420ea2940c5c109f217d270ac0a1014a02a470a46dd867e098c36e4f3d8b4e174479e527f89ae37424d2c0ad134949ee01d8088804b00941ba803c9cdb0c9414a82fe8d4349ec3508e6c9ebb08f404d8f5c817b02e405e84b6a4fb1334239498b85e6262a538c43914e149ee09a8e6ca3a7165c8e95279812e018a93bc0a7059149d62fe9273866e17d2938c587090139be6c18d429cdb39bc0978e6c8d4304cc75a4685806208f43428c0c8327064c31f86a0a4df0074074526d816603ea935c0bb01d149a6059811ea4cf0c2c0ae526587fe461a931d03504fd49860138060921f005c487525f852a0c02735c06f00da39aa487c01f07391916322863a921b245c48784d712194976082801700d1448e12f912296db49745b6884902fe241292ed25d128e05f4443525d831606143f8441b884e106c280525b80a2014c16a525986120a0c12a52579fca084a92ac4bd09de12da929c0b7020949460678d809ef33de47e1524f897e405237fc0a10dfe018a926d0af12f1492e20a8432a49301340ec42bd81ca0af28bfc29522fe3cc2923c5af0aba17aa38bc4e5023e403438b524589c60dba921c55b1fe549062a789428387070c857523f815210647ec511d86120a1c30083609b5717446d54ddd9bba3eaa686c5b91a1a3e72889d11d22252a560a88a948c73013c31c523d805202bc097809f023e4804030523b883a0db41d75239815e047a1a8c3510692179291bc50d087548d6200808700360f92909d2130d953fd625f8ff4a467193c28152318bfa48be18585a714f948b618a864ea45713442815229a15a3cca913c5f90be948962db8d0d0c95488e18b91c09abf0a546af45078ea21a4c3a78687031a141c910c0a9068d485e0ee853ca4271ae48e0520981a63e2a8e3c28d241947061478300a2ff3e04180517d822e428a817d0ad1f893fde14786189e7b12fc2f24df7852a0c5c1684d95810e09726a8c1b904590dc60d183711ff9001e20b800699ef041c8f740dd89860372660c083238d303604d8f3c956312f46ca4aa3898647020fcc05103f11c56028902e8ddb0c2c660461f80da3fda1e7c09f1bed0f1e1e2802d00c1000e085800707863d4c314801100062ac2121c06d19ed01d6120824322fd00568be83c70dc62ab456285fb14ca005454d84c5092e148455184d100ea1c5422184ab023223641e7831108c325c41e8c55715750f3e2d3921280eb16c4606401594ca45f41e386e3155a20842fd85e709fa1e643cb84410c3e2a8c4a984f3062a14846a884c711b22a4406681191512118c1c487010e1211843888c9b0cf20f3c1e884ab060204f42748299052e01d400a46e38bf612f4904461f958a16c453288210bf6173c30f8a790dda422468988d913ba16a47da461f887e20842fd85cf0c3e118c37180cd13ba23642d483070992179230fc61f1589344e371828f1a25456e0258f6701d51bb626284c9153623642f8c17d1f090f1e2b788210dda2a8c54484290bf62b142d8850d0a2612742fb85f10b4e0c5419b8597158229e41d68f33242e1d1c3a687510d4e19543498345078e0f2c0be8385021a23648ad847301ca277290fc443023212aa90ec0d305f5486e18685e48737012c1cd52199f8648467bc82faa2fb1444908817920120c5419b8a79158a45f463152118b5617045608ac524222a8c2fd85110bee2a242ad8cdf2289456e8ad8abaa42f17ec2e78a650bca0c3418889dd11b20a3c7de80cb10414846562921114f216ac0bc831518c548562fd92138b9e1792908cac5033a23642d585150bf6173c4108c8f14ca2774907c28f241b032c7de520b8bf6173c65a4f85888203342318f851f854826277852099933324782520789ae3e72902c669206635ca901c30b033a26b2900d00d0c4d47fe18d8816a3fb012c0774f079e0e2df2669ccd31c6d365627680f09b2336447078d951c0d47ee84b835aa3f30fa401e4eff84620d0a76dc2310e81) (ReplayFast.packedGroup 6 0x2d5c0698904a103170c19c82e69cc311c47304e6780de4202732c51b087537d60258df49cbf397c7328e66a3ff4ad453b4d7b8ba235ea32ec0f70cb93d9e02584711ece03ba156c28f055943167608ea50216388a843c1e904251f5608c817d062e3f0c3ea925e9327153c4c9507186be17d260fc315183d40ee14a873a8c8b00cc1c8864500f1407e028804f02253436686875d0ec61a9c35c869305f63c1439791f6a03b0c6c325419383261b42643cc8723813fe6086923c9fd742bc15780cb019e23927f3c7290a5a3dd400c80e89f8f10ac26d915e9e770cdc9634ea78b5e421a1afc5fd02d20d7a750cfbf0eba1ae43898fc69cc74a140954e61809643841cf4e5f80e63994750823d1d4d289e00c801d01d521ae8ff886b019a034c407486b90d6032c5134753808e1d4a72ecae903162b2a72dc317064a2cfa66bc41f19ad396602782611fcd395e2aa8551188139561848f3c9ca705fc8ea4d05a50a3412728c043010d1976065810f0cba3e2a727d1cd15911c862818721095113c627881269c9b162c2c98d149c9700841154e498bfe3cea6fec5ff19692f662aa854f17b136360e990c499a30c5c62dc17d19c130ae1cb8fde81c303841604c1f842a0bfa603c17d1acd2aae188815a954b173408786610e9d1e762d785ad0f3a30aa52fc30d03a2262a4d3c25704ba178c838840e904b104c207881986ea0faa3cec5af183e16bc2d98aab0b62301c19c89528e53007c00d80e88e4f190449180cb1445190606680cf11750ba62cb85a305d118e60698fc108cd18862e884c10c2b16a490d458d861e316a28fc54f1635139e192829501ee1882176d0a3064a045c645875884170a3492887471e6507960118f2f072a49f2006c0a5001905de40c8825063e0c94413409186160d82032c487092606ca029c02d078a4b3a009c02d078a1c9a006c26520a5002e7a9862b00c9001616581de80070fac1f384c1096d000630a80010026397c0018e5b078a3d1472c40018026397c00084151cba106473080032512396a000c0011bfa004c72f81e500a600149578e5119ca393c0bb820a800b004c72f81e50006396c9578e5100e201b40488e5d1c960dec0b5816d1c92395c394800c80030bb472680131cbe07949578e51000a01b4000800b1c9605ac0b68e491cae042c80e8aa4800b0bb472680131cbe079402992af1ca219040028e6104da395c6c6902b0c5e191c81d432d8c8e10c2176c0131cbe079402992af1ca24a3c0b181671bfa392c72b806d04da00120f2c0a30c29014e029861483bb0edc00d806880a7000c72d81dd076e32bc1b98e5d1cb201c402941dda55e394413681dd1cae36347f582ec80a700b431c40038026397c0018e4902ca3934053816b1c9601b49578e5100a605c472b826d02e639840f28dfd07860cb20f2d2af1ca2014c0098e5f000639240b28e4d014e105c0b58e4b00da05c472b826d20a6420c82881e500d20b14020925d1cb211d41d4c3bf0eb5000e0098e5f082e4abc728805307523934053800308f639840ba816f1cae392c668826d059601b482987152106042c6fe81e5a55e394467281e48007004c72f83a91c9a105c05380030c290ea60098e5f082e4abc728928f02c605a40b38dfd1c96398472b80a308f6147a0f2cffd1c9d004e30a92af1ca2014c0098e5702ce05c40b681751b1a39347248e4b19a2398404f806d03ca396c2c683a91ea618a472a8475041a42a47298e5904c200b47f343a98026395c0ba8e611b1a05b40b38e4d013e079472d858d1c9601b49578e5100a618ac1d48e4f09ce0dba2c6c41f195e3972273d2af1ca209847fc41e58026395c0b68e4b00da059c726809f02ea39840b88e4919a236349578e51084611ec7dc8ed31ea6394c31583a9134d004e0f280131c920594726809f02d6392c03681731cc24abc728826d00a615bc3688e6324961a6a009c4e7002615bc73144e7a55e3944165826d0b1a139c726809f0f3a297c80f49a78406393a2c6c659134e4abc72882cb0b1a3ff4050901f9c9e3fe61018e529fd73fac8154d8d82ce05c4726810b1c9119069578e5102e605d40b48e491cae407c7264615a51e37f2273c16502c6392430a8e4a85db059c0b8816d1c9a0bb47244013a5ae004c726816502c605a40b38e491c96398472b92af1caa39441068d8d25b1004e72a801303f63942009d2d70216392496f8e5b013e013c0b88e5704e205ac725806d06de1904829908320a205cc73085e925b6004c23a84e68027004c1d944e79cc2392c24f849d09fa3fe427384a71cba0fac1f48375089e3f7a96fc49121520ef424f849d06fa4b762628472a5b714e43738e5aa5b3147c23a847b0776396a96bc425084e108472d8e61251239726c6c0a11ca50bb61768e4a83cb394c1068e54801b0144165800d20a63f44841800f03c90036005800d1b194b5612f92cc865b106419652d384c6184a968c06f04d2414a666c37919994b3e05180628417394c1058e54a59b08c413e52af83f63952947c2111ca9323664691c083270cfc0c951cf88964a3a69bc285255d1a863508d369e0f41a45b9497396a20c6c57f496b92d625cc18b8982904b20648e78848903320644124ea3a39a3c1a734cf31157d39967328237046239a2732ce6504663a8a965cb551206034c50252c9a292)) (q (ReplayFast.packedGroup 6 0xa3c2f180f1022e3e3492f48cb95be232c88f8a6e95bf16cc2e590790e8e1d1448286b91e6a0c948518c8b1f390b362f191b1059a2b7c52a85b913c2237c1468827241a2b7252dc18b02fa23a2166c33b05f20b344e48a5b14ce243e22b9042859b0b344f988b113e243dc40042cd81da0a3422b8e811d260b3418f90f51661115e22b88e5019e1f7222bc0d3019620aa152c317052a3434684401d8bc6177480a85e30622243c15283e308a617842eb8d0521a6007429684569a0b34144878453050a3f7c2ee83ff21f315b42be4d05921e0c442f183e31bea46c424b82a5061a0c242eb8d050a9e43e48d18fbb23e9468e8d189eaa3eb030c155828b1fce355287cd0f91885341648783110bc6030c15285c507c60c342f084f91a9a3f9c2688a4f23ea0a2c04082ab08261aac34784290d0e1d4428085cd18710a96186830905f217746b684530bc60a946824d6d89ee486c92742a58612243c1888497033e178c8d8845d1afe114c1528fdf1856100c6b680691b213b267498ec9020e3aaa6b6c33b02ee3a4c7648eab1cee02b43a542a5921e0c442f1830d054a0a1405e80e9003202048b2822d04ad0a962298311061a17842eb848b1fce02ec2d28d6d0549461e615802292873dd422b490f8bc60c341888453121e11cc68283e78e520f9a487c5e30622114c8c3890f21a509a613682691dcd220e5088b69128605f4441505b837a416a6b2cd650969492e0978f04a4730c6c3ac501589ee405490dc5c102da17d2898d1b11a9935fe6bf8311061a15442aa9130a36312340b580f0a27f44fc60051a3949a468c520513fa23e253a898c94b09f230fc88f8bfc9aff0c4418683090bc635fa645c117191535fe2aa855107da125c89884f9227e253c5df8b6d111e032c59382fb186e35fc8ea513f88a613dc92785c118ce05ac8858494a263125c2aa90f90b5a44cc89884d101e2045c89f89eb234727fc83e880ca27f15547d587470e9e1ae4343913f228e2bac4758e531061451e18d91c0a27f155459c88ff1ca62102899cb19127e2904907887ea1f3253444690f90196292a898c5550eb23eac3a78687226245ac18d8b38a2631554575916b163143e65928b73186a22347838a4b051e46622c8c5990b2216742d18d50a1eb3ef44f950d39cc612ea23ec44309be11f2863c3250c9542b61928f9ca157153c54f4c2da18e30b2610c54f1765307660e854f184116d62da921aa0fb062c461400584da001258fc5b7228d0f8e1f18b1e9b8710746e14e558c023952726c4c71c990ea620b83a8a0e3132c87a4fed85ea4a1a7b9c1af24913c5e04b92609cd704bc91c4c67897e319a6fec1491ca136d60358e6a9aa716c48a24a538b5e3fb2528c5b71ee5293e2e88d5294930dcc1be84728cb7196c8f74a4381324ada51dc0510e0528ce023837508060e72514cdb51e2d287e1b9839c942328440bf818b1201284687c88449407222c2ab87fa93df41f47e448c39e0a434c7d544f99422290c4618a3309f2294c26c8a3a89f329444618a330b6228445218a2909f2280c7b684d113de359c2fc84f914060c5418b90aa918729444618315145213e450f48c39492294c2e085f9145229445088a43118617d2524c4f91406492c27c8a0314a228a46b34a3b94a228a45088a43215a3eaa514c4f9140628446fe8a4293bb0c5c8d1476186361d82408c2f5102125963a386b924bd20462fe907089f329245088a4314a213e4519881114a613648d8913e902329444088a4f1f8a1d1c2918d0f13ba13e451985b1227e28a481d89ee9023155c4b2881102f24aba408c4d11422290c52884f9245228ca27cc81109f220442e09274918713442818a4f0e4a1d247e2481194a2294c5088a432262230c300881102fe293c2ab902f12ca135c1848a3b1e7a1282514c601087e28a2898d28f0c022844521913314a6135c51d913112ca39542505133a56a44ca947d133256a29448d8ca531422290c2d6928f062a44748d885c6a56b065c957c33722394a3e3ac8a52a44b03dc9124a299452110c72a8a3a9bb3173c6ec52858616180479e5225864a0a54912525d830a39ba925c31b13dd468e14a8d1a9b0716dc18d90e71b0617ba0eac1d50b8d44362639214a0bf030c8cf4fcd8ae2102a6b1c17d1e09287e6b38a02942344345288a1f234644dc408819914a2284446185ff2346293c5018fc50ea21a4c89b8179068a0c542fa85c313ba33444f74a1f94a6468c89b81791422280c82f8faa9423358c92e91a32496287c5088a4f0b5e131425e8a2914760e247e68fdaa4bb066c8d185ff1e320cdc2b785f6a497066c89b5089819a3f3a6fec18b102137762d38dfc9ac7294c8d185ff1bba28a48868439226e358c24b819b1186204451989ef140605f479990d31e09417e3a886931e0a27ba6eeca530b5a468c6ee9089143e44dc0bc819b140627bc82f8f04a1130e245084ddd94a616b46ee8a33249606640b188c3156220448448a3aa497468c89b910c9bbb377452951378bfe131c89b51a38a1a17fc8d1857d050a44ca8d1ca5109a2156c8d1862314a5468e27784f3147628cc527844314a2134492591a314214946291853a832702940c9524b9f56294c2798f3314650d76184860106b948f606981389bd301ac02780971bd145be2a7916ea437149c2ae853c920b) (q (ReplayFast.packedGroup 6 0x4e2064c4fd003a0c44186822f092e0ab406485e703020c9c23185ad0b96115c3a387510fca1f8c3ee87670eca1f843f886b90c921a4c3da8fdb01aa0a3c18d91c31186439c08d8387014a1e6a231c93b152e24ac3da88f088af16b42e587470d4e3fac22b890f11c9115e2d685cb0ea21a4c3a386b90d4e0a3c18d82fb118648e487382ff1e72033c393818709c209940d2877d23be151c73343279176231445c88b1116a16b446192390b9605e426887470c923f6c1c49137116d060606482ad061a125c00e8475062208bc22b832710122004409831b02323a8427085ad06361da446185cb1e7206043a386b923ee0c0c14b826b0a86399a193c17d08c615fc4f8832713cd15fe0be8f85118628f2231ca2b1186279222bc45702fa032c664846321320c842bf8b030f422bf42d685cb224a43343a387450e9e161c14986730e263cd4330813f021e026c0fc8fd11ba21084254457f86424264065817d1992410c2bf87ab15de2c5469087010e123cd4331868f022a043c956805d03f23f442f584211901118e065817d100e1ffc1a28b150d961924690445788c62a5c0698457059a0464433446388c621bc85b882a88c7410c43d88371a420a3c08c8701193647da064c2ad092e0074188830d0bba0324320846301a6410c2f885c109e617d418a86f310f620dc6908119190d1bce0699043003a1bcc5d68b150c720e3461346f382fa034c3798d208be3226459885f11861118e231831512a629bc4388b0517e60bec0be8f7888c7201c433886f105604648e086bb1eee1d2423182fa900f05f406587ff160648645f847ff868a1b2c36686a70e9231e2320c641145a28ac40385c109e617d40be87d9862a359a320c641152e452406685c109e617d44048801062a046419c917f0ffd190632089f31002279c2e084f30bea05f493c83150de5190627e87d90b8213cc2fa83150c8228f42f888128fb328fc2f888148c8319043ce88090b9605f462f46419a420464380867719361d3c638830081930ab424b801d06220c342ee80c91176231c46288b91162170427985f50c82430c2d788c08c831f6423183150ea21a4c1a281070672342c45740c9861a0c441568497003a1774064892d11ca24ac3f185c109e617d414783150c8220f42e587510d260d140838d070672233a41ec5af10d5190683c85af124d032627e80c912761f94473879d0c8241e2064c0c9121e23c2064c7b501922a5a3dacfc11a41032614784fd2086424c06a80cf0192170427985f50ece1d943f0831508c61d1c3a886a70c921a4c1548fdb068a0d0c1c380a50d721e6e17f81a50f35118e7e2886a855b125c00e8311061a0c24156846311f2240c459914f0fbd118e24b85dd0f6a118c88f8b4d107a2d5c56780cb0b8213cc2fa828f02320bec18a90128f6b125c4fd8a0713f2278440184410b8213cc2fa811924f20c543808711193612bc181876b8a9213e2258c4d11a05118e24b85dd16c62d5454b8b7d15ba34842e084f30bea046438083151c2d0ab6184830d06222a7411782ad13f627e45028803064f033465942ad953a118c5b18b55152e2b743da88470232110493c8f850e021c240bd8711193619e434784af0956470462b82ad083e0c9c1fb8e9e88c72a742d68ac3107e1dac41e88270232110406984630e021c2479a8711193619e434784af096247047e18c57055a0c9c1fb803101321b6a561c0cb20f2410c5674a9d91f623e448188b321ae1f7a3f8c7f10fb20b343ee4a97952e4a4406680cb14552a5e43787ef01a6204a549d1f313e529be06592c893a32b0c03d4947862e497a46ec1851e09234e429854f10a9232e2a78b9490db153c43647db871a18e200ecadf0039145e2a78bea89db153c57c42cd9832451a047ca41117e06144ff401d803a114c2f180f102d6326465784b4803b178c2ee9015003a0c441868309059a232c4e8808f062e0c6c46e8a9d01a6410c727408f845e0c2418683111afe007416689d1051e232c19d85e32362128c23a85dd128e05e43ed84fd1562145c2768521022e0be407691c11d923aac7878e930d764b2432d87570e92023c73b8fab14de100454947db928e0c241888b6d128e27444658309061a0c4400e82cd08a6128c23a85e311a606140c5818d152e470408b84b709a20a943ed4a97845e0c241868311003a0b344e8828f119611d43ed8a6f8d721b2c34887630d761acc7bb8c911ed64304155834323de09bc1a948d3851e128c23a88d3054a1344078811724461aec3488f770d661d8c1558c912182041c213865a91a7234c0be881c928f0c241868311003a0b344e8828f1196114c25184750bc60d1436586cf0d4e1ae434382ab2382045c55884b709a2140c53780d3128e0a944694a6f97f20a9454b49d191960c241868311003a0b3419d8d0513be0c6c45789d101da0be453787fe9a0b232c184830d0622007416683171a0a338468488c702fa2052682c8cb06120c34188801d059a0c5c19d80ed102623146828a2a91970c2418688cb140a0c3418488cb1396281c188801d059a34262dc83250bc61d642e584d10e8e03c435c917c9a0b0be4537c0cd1d25232e184830d0622007416684530bc6232c184830d062200741668adf16fa47345374adf803a13b42504a7ba1162da2537c309003a0c4418692cb14f6) (ReplayFast.packedGroup 6 0x3e54654472b862e1adc4a34727862e3e6a34ac94d0a9e2552224c54f21a105de06787b4802f05dc00b8d33089119c68258b50889305dc18480c908922b5418888e9002e2c642aa85cd22ee20bc3a38a5b180e19cc3388681827e098c32ccc0d20724162224c177002e0c2422486591cea295232cc311002e05dc184844911be11d411782c515b216bc60485cb0e8e1d3c33986610d0e209c2c0c17f022a043c09c813f0a12028c0158d7307fa2742224c01d062203240bb80170bba1964473844914b61f72224c7ff062a16047de82ab0b5616b4355844911e516062c0828d0b9623243a785c50d0e140c65484d10bea23ca32cc01d02ee005c0c286590ce30d1c86686cb0b02360232cc1850ffe098c139822f0b9a45dc3a3874f037a19cc343813f1f4e14240398031013610a420c83fd0db6269c3cf4549a3ca2bc21a9c5f50d0e12b20bbc353019200741868309002e17740bb88011012202c4018119030a413c33c86650e561b3c46e8345102a0c542e085478bea12b62688fa682ef0d4c18683090192007418885dd095a27a44f089e714b605dc3668725068a3f24654831509a2340c4f94177861a12b418489e10e923cc40bb44ad86a6032400e830d0612005c2ee854713fa28d40be87d502323f0c4eb86710cca17143888c9b0d9e0d147828315148a17d426884ab095a161c3b583048a8f0d4c00e830d0612005c0bf84a913f641f42a48a3e8a8b0dd467a44a982fe3f0c33a87490b990d4e188830d019222f44588309116611d411784a9115e0c5c14a8f3119c2341c3a387510316063435c86931e5a497c1a1825f06a512a600e8311061a22ec06488bd061222cc2e285470a8a1d3c3438ca90952231a2a3c30d0622032445e8309209222ca2a2c30d06223f14460437199f63e7a06dc167250102fe09580bf003e151a00bc0c9003a0c34188837101b6005c184854513ae275445789cb030a12bc4ef85498b8212a22a2c309061a0c4406483710a89151e0b783b7239515162e284f90a9e27fc04791a309522902282c555141112c62a88a1c86e30dc418883090962210406588fe89630c2418883710a9e21140658900894b1c8c365818b094a3e6a257c4d7247112a62e6874f0d0e17746b384a5a45a140a224c68724650f5e14786750ce23ddc3888c9b215e12ac2568305088e15240d28694855b061436586cf0ce61c4c3438c4b095a141404e82ac870f484c1a2437181b608bc1b883870316359c2e6831903161d1c3a787510d7219843438693204e407c2848503068e02a4823438786220e1c06d828f003a1f943f483110eca1d9c2e6909f0e8e00d429a81c10c923f6c3f5844914a50e1e1b880db002e00742ee822f019606144618387103e223c2e28889205e48b46b3438791a6061414785cd213e359c3a3874f0ea207042a783190ce61ae43438693189a14241a3842b085e1a0416b8c5102321dba1b8c0db051e005c064801d062217741c3881d0ee21dcc43a87e70b8a046406880c7059a221c44085af1f8a427c3a3874d0d721c4c32b91c1062a17d46ba84d10ab612ac2c1844706e214f21c3c30d0622032406589410b5e490489940db802e0324188830d0612036c0bb838711d2032c417438786220074184830d01b6005c0bb85dd07ae205c3ee882d0b8a061425284d109ae0e1c41c44a5a05e20ca1ebc18b0196239c46485c507ae40bc47643d789a2135c47983878fb217d20bbc30d003a03244f489c913ce20042e2830d13da0c3418888b1030a17748178d6b09a2135c18a85f513e5005e184830d0622005c06d80c90bba05dc47487dd031633848758315250223ca0bbc309061a0c4400b80db058a03242ee817713d2061467090eb062a4a04549417786120c34188801701b60b1406485dd019620bc0c28ce1062a4a040bb40db91be27840658826802f0074184831101b60c3400b838711f622cc22091031be214c447f438781a627ec08c8441052a16cc2e587470d7240ec182854709f1005e064801d06120c4406d85b3061a178c2ee85cb0e8e1c4c00b903b070e2d3447c8119095e15145a943878bc60c2418685b30622032406d85dd003a0a542258387108a13e49068900802f030c21e8387002e28445b440178b66172c3a786870e8e1ae414a82c5033e0be41eb925f21463ad418a812b02d6005c94080691b2221221ebc3d711fa23ec252850287af04644fd920d107d0e1e06185b30b961d3c34387470d72153c47f83d7070e04645af4387858a0a5492f830521460c542a484a9169e0e1c2588502895311cc0cf82f910323b3a1ebc3d7062a0c949408b6c87af0a542d983d70b9604bc4b243d79a0e041c3ef40db852a16cc23a822f062e1c9c7988ce11a0e1d1c3a28751020e02b467b86b90e261abc34986530cb23cb492f82d10686418c451902d00de04bc3978267034e02947e9822107ae12a422092cd2206036a393c4750e030c5c14a8f3119c2341c3a38751020e02b467b86b90d2640cc796925f068619fc037825f025e1cbc0528fd309aa06421a9c35324d91bce08c92aa8cc705f41a24641a2924b2449680cb145917c6592854f165917ae2a78b3a8aff153c27c44e18232465417d446381a61ed222bc04d0e0d0e1e5b28a0716ae24143da43278e4e219c0698808855b0ff420a86da8303046406580d5a422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c28483fd02751c8606a83710b4e173c2628497242a3a2418588b081ab234c06a8451900e2ef206ac85701aa0dc422887210ee62b2c4fa8779819634ca3b9c5f90b9e207424f801707563cf42aa8a09170a2b843b98b828e43035442b812d0bf22ce45d88aeb141e22d406585c10efa0bea228c451103a0dc42fc85cf0c2a132c404845181aa22f454386db093d0356460885706e21c8459e8a1315de05f4065845101a91c86460872110ae0dc424b854f15da13e43bc8ba091830dc426285f90b9e185440e872186e2125c42b812d0e4222d64588aea8e430dc426285f90b9e1854390485790ae22d245ecb39177a2ec457588b9831643c2433c5f910cd22d694b89108cbb05fc32e42f1860e0bc45434451822e04642288bac9167125c5ce48b1977a24445ce8853141e1de62d8920e88a3113492a40c18182461a0e7c30d08e61de4228844f03ae073c01148af85ba084a450c4cd0b4e3d62449c89311420fc41f78e7891433c4c1fd8e7c912739fc78e83f51e29221e2e79230910305b4048487588e6112c24f4871818621be65c912f0741202e188880a90cf13342d385cf1f69212e51382c0907b06f4412c28507412066101857c8fc70e3c42544b989de49548df84b886e320641b888030982209427b87e2904b0dc44018857107a20742fc8621104920f61b8880310ae17e441e86210e41215e4018833104d20262aa8808907b2ef45ce8fff1f9d14be0be80cb1b6110fe2d8843f0b8e1d1c324903b0a5e3da241cc343042a09cc6a348118b862042415c55515c11dae2ab88a086e30dc441344638aae26521b8c81910060dc4419881708c61d9c5d44463905624543b5846314251dae18485cf0b52392442b876b176920ae4158839252e153c469876b176520e622083090bf2173c2638e4d191e204441c84630afd20e648988b5236e2332415c91110562ec43b5885290572ef422085f90b9e131c6478bbb141e3ffc5dc828f20d634821b8c3711033232c5c94371904e206440b880310560dc44128833850a0e848018d46905f0c440418cc102be0f348c0437190560dc43b3c54f17550dc62e785f91afa153c5d9891317862cec0c2811906e213442698ba1178217047e287670be920ae5d48bbd16722ec44158a0f223e410c488882d81861f7e18887de9057173c2fc8d7d122204640c2837109a2134c5ce85c10bea0c546708a5f150d206640c88278e4220762ab89929033200c26385f90b9e185440c881d104b153c27c8913223e2f0a40ec43901062c3469c48198bf2200c26385cf0c2a2ef4507914f10a5205e575854f15d9204e2e78d7c90230cd440846e9808e1ba2405c08304b5200e4018b871013153c5c448078a9e2f0a401c5550aa22eea3f8c11b1ff51fae5cb91b317791f9e24e87e38b8244c203bcfa10a1100c60188237034a01dc86c86d48fbf020c2678cb90fbb058c0af47d987823bea3eac36907211ece301830b20c11eb606790788ef31de416047ab8b4e482a3d4c3c11dad1e862688fc88f3f12fc650479b882e0eba2acc345083202a413182d70ab21f1a3bcc5a308e51dde18b8eff1e59055e0ad8cf902ad1dc6188825487430c441d04767862a317a3a4c04b23251c865dd855313211c162aa855712f11b6e19c92c68d7f17642f083648d2b23d408c8b348cf304643d9465f9e5e11ca2c0c5811d5e107c758458188461074759445b961e0bf435f900d0241116622d84590045088600b8258834f069c13382208a8b39ac900805e87af380471b43d59a4a171a1d5c5a70f590e1e7988f3721810d7e70c800080bf00a404f810d00bd01be037825f20a50bc6687833505e20d7a0fcc2f7240503462d1844f08a207342c640c9a34e46aa063c3110d2902fe08b8386803b110c2698588802f0c4400b86950192005c00e87710ece02fc58e80c701962212063cc2305f61aac3328fc302fa221205fc0bf002e007461640bf818e045c3b380bf01a61dc40c280170bc6046406887090c9219e4391813f00e62bbc28191d50a12134457d8429081e151420940d1817e1d9c0698d20818f1d9c05f80d30ee2061400b801d247a19d47bb87051a42487458a40bf8ee2005c00e8767017e2fc45818773002e21ba05fc771002e00743b381f9017e034406342ad8aaa2f6a068c28f01961dcc8cc8317155d031e063811910f5031e0c2872b104502fe0fc844b0ee206140648017062200743b384750612178c2ee822f0b8a067c05f83d510f61ddc449877910ae04643a480c301a2031c239838725560c5418c88990bea3d14268848d1d6e0f5c1568e9d075604ec1a3809b0dc10f560c285dd01961dcc17d8cc90d4e129461841f9803a005c58a87710ece11d42ee822f106e1b6c2c3828d05220a4c53385c5019606143cd82af03f2160436741f9819606143cd82af0f521eac7cd8347062a098c3cf87230e4a19cc32f8139027e043c04d80311ae63f440fc86530e420f54304479f830a3e9c65484d10bea2cc22c0c6610cca1a1c2c0479b8d561a9c34384a519522cc236dc0cb0f52061415591990d561a9c33086650d0e1b2c09f83470136098c5778e531f4e045426a805b0db51df635384a48ee7032c3a44771802e0c243b7cb730a9e2de23b5c17f1f091da610a83028ecf0c3400b903e8ecb178c4124749a4224aea397cd2102fe) (ReplayFast.packedGroup 6 0x11412c481b9eea02ea40bc5c3067213d42fa48079f561d4434987470d720c6c8e18edb21cd20162a989b88feb154443047e18aae153c4e047bf9f4e48b47c945598b961d44349874f0d0e062c7e485090ab24332375c7f90aa6222a2a1cfab0ea21a4c3a386b90636470c46190e70e823ce40c685430dd51ef625e85e48f5b112c24a476b982626a4584928d14611d9e72583e48ea7395c5f3471780860972380c01704b5141607385048d8b102c3a9840e8d7b16b426b8f6e8d33153c518469596b2153c5ae468b8a9e21ca30fc28f037a42fa273d16f09cd17ae20c868a8a0b037c01144e7a35a261a272d0c122c246d2231c439074234e46e3804d258510fe05c80ea871f01f41ce42d1870a030c93e420b820e26920fcc451034f07e410588070a0a0b440d3437186120eaa168c0d51f561d1c3a2874f0d721a1c1688817064a32ec79c925f09a21df42ad811908c621442738b9b092e1c040bf861e85db0c540bc911c85a33eac3a288e119760b443be890c85a31f8427384971215069e2828807041607e4176837109423eac3a386b91cda428c08c8117052a1d1435785b3064a0b4465d8f39084e134427e838f034e12f425b843d2076148c2928bc0834f2e3c2ab843f0a9e069c27286510d310e3e3538b9308c648242e884bd2372283a1b8c1f90416201c28282ed1f561d1c32486a715d62b8c90489e30aae25dc3008829019a49e42338ae7071e188457042ed8c02035448888e1064a32ec79c855b0ed60bb44868555120e36ac26086c485db3fcc21c8716841707e406a83710d7a082c17685eb0d291c0608b81191fea2e9a34acfab0eb21c043a387450ea21ae43be869324be243408c8b3511ba2e9a2f5c20b01aa0dc47d587470e8a1ae42f5877d24be118c34a8fab0e8e1ae492f87450efa43ac459817d02322142176c0d505d91c5e2aa89068e032b2c47090ef15d11af60fc84a1041603542d9837105da3eac3ac8f390e8e1d143a884270d72192435786930bd60a548518e6d05a60b4403680b304ce1c0487590e70d7a1f844268fd3025e3eda380c11711ea46f408c8ab116691af6875817d0f7a24222f5cacb11c243dc414447992222ce487b885285db245c59f8c5b10b1082e06a8371151a2a1c52b88cd14d61d6446184d102f206142aa8701150907e62f581f90416141423c881705da30841928fab0e8a3cd4903877d0ecd11e654384791caa4af223cca851f561d1479a85ad1506135c93f85571ede156c23c896c85db0c947d587451e6a1d1c35c8bb1218e481c5ce8ba90986114c176461f8aae14244c7847988523fca105c4a103f317ac10588070a0a206c7d587450d5e1d1c2d984c9033a13f409687591e7213442139137092e187c14a82d30d7a07e438b8855109e201429284791be11c5e14a86b90b66139c07a8ba1141614948e091df0e2d1af642984e71739187e4148aed15c22b9468d86bd051a2b9c4f18c6701ca40c2282c0d5105e2efa105c5eb0c3e082c3df882b033a32ec268913703f22dfc7d587470d720c942d985050f5a470c8a08741037a1fd410a925890572e4c2d988530f5a07e450747bf95d6206c0ce875909a21efa105c0d515e22e6442c881b052a07e450a820b02ee033c5d28baf05562ac435281171c2d187e2f580d50c3e295a40dc31505121c8230fc61f15191c0689b8a7e8c3f16b440d81f9139917ae06a8371100e17ac380882b1076187c59b8fab19761d1426b877d1669187e14a84cd025a3cc4461861f1a0e1d1c0bc810720fa1a9c35c8a0d23ee0c3c072919e9077201c41580d506e217ac38088b11076139c24b8b32916304b445888b39976230c30f84d102f2139c89b8497170122c642984e7116520ae06a8371100e17ac3808aeb159620ac4148e5d19c120ae565875909a243ac0bc87bfa26e20aa380c0d515e22cfc3808bb721e2062c42c470195e2216414a8d0701ee125c5d245eb900e16cc06a83711162205c2f58701166e32ec2e5875f09a2135c3a38b33166a1ae42618d5f01e11c0609687bf0e022e4245ac4c301e11efe09687bd852a16cc7988cbb070e230c683861f0e8e109c083907d09ce03d435c90c30e2e47da380d07d0c3d17ae40b80d506e2201c45885eb0e01187e14a8f3119760e1c4618d070e8e1d4421386b90d2639b48fb90e704be187a2f5c5eb1976230c2688179226e2022380cb9316721efc3de84fd1776214c2d984e719760e1c4618701084e15940c390c31fd122c606a8af1177e2cfc79890f10e8e05e435c85570aaa497c4cb8b8d022e219e18888578106133c0ae482f8a9e2f12403c807150d206e54087ad1035201e2a78a888efb0c9479a8c9b1f3a134492f81171fe9187e052861e8ee70a0c92b90648e43180c0ce80908d8b0c942d68fab0eb21d1c3a284d10d721abc8518e6d022e12dc21e903b0a46149427c91410d8a463a2a4c4c70c2912a6267882e88c743ec5d4437186e229ac1b88e5b15950dc62a4831723ca2a32178ca77076d03561788bbd08c60bc45de80d50bf20dc42e7830907564a4a178c2f1103a035417885cf06e217e418483ab10110bc62e783710bf20354917891115d60bc450787211762214c06588b5095235b45d442f18e422ec406a85f906e2173c18382f11e7a0eac429886717522e1c798891102321d1c3a7817f0ce6)) (q (ReplayFast.packedGroup 6 0x3142d985c70e8e1a9c17c81df04ae153c15c82d1917e203466889ea8573005c6b881bd03b5095e0ef80c504ae153c00b82f90b66171c3a386b9050a076c6a381bd042a440c79689ea84af153c3fa80c503be153c17c80170b66171c3a7868703b606f48818a0f143a476424b8a4083bf031400b85b30b8e1d1c35382f903b606f42a788f913fd076e142880083972c8c2aa8af8818b031424e41a793b2453c40f418787422f2a089c54f106103de2d4883a81a3149c2b09216818b069c08980c501ee03440e583d105f223942e385a72236076c0c38a750aaa20cc53641dba152153c54f83ad1b523fbc24f4187845e149c26687450e161d3432b87470d4e3ebc39d8ff705260a4485583ad1aa63ecc29f84810ac2077c34690831ea6443c34f80f90d4618746b3818704f9072e06880c501ee044c27c88e50b8e1d1c353872d08c2337c55d8555152223cc14283a1037a072c15785371e5e0b42068c0c501a103de4e583d081a32ae42a78ac0818b069c47280c50b06171c3a2870b0d5e127c2a7884116de2d6407b8527075a451424185ff05aa156c2ae84d1062a17dc5ba40c581a20be412b82b90a4e031408984cd025a23942e387510d261d14357874d0cae19543a386a70b7a0eb429f81db0a9e1a646b88f8b0a7a06f41c283c9093e015c27e821304e60d1c08683ce8d3320344ee89ea8b7b153c2de40d184ae0ae4062811301a20394187927d2152127c2a781a90b7a0eb41ec8ddc8b7b154c4d442b984ae03142a7880484af031447285c7128e1d14357888b1826277459140c5834e044c18888e50b8e1d142d380c50b06272c12b85270b7a0eb48a282b90aba224442445bd8a9e2d6212bc8e50b8e1d143e48a011086095c5ad458391ca171c3a2870b0d5e21148dd8b5d16ee0eb416a848109060c542c184d1228a156c2f48b7b111217da062c113062223942e387450b4e203c4e582f9050a031429385bd0d320eb46a9855d05722054448c5cf0bf229f215cc70b0d5e03dc24082d508860ae4644849e8b7b1d1c3538d71037a24c424f40c58b7a23943e485c70e8a1abc44889dd018a27b2448c54f182122262fd849e818b1d1c35387451ae203147c5480f82260c4447285c70e8e1a9c14289cb05f213e46b881bd1003095412e8f2b24ad16f62a788888a7b1d1c35387451f5e16f212bd103018a39d2089c11307a2044c12b913d11ca171c3a3913b0d72153c29e87ed8ff23b54418453d99a214962a9897e84af044c27388e50b8e095c5018cd11302155c59142578e8a1abc48087ed122e24ca089c49f13960a1447281f90226095c29e85250aa220042a7881e900317fc472920f241a298c52c8a5d0b0a10e48948d528a4b17fc4ec89db13a614942aa8d53139a273a29ec54f11a9095e27c88d91042483c532411383f2272c17c828511ca171c3a286af1122249c08981bd0a9e24144f58a3113fe277440641138b8e1d1c35c81131cea25bc2a78831119e2102089c5c70aa20a143a786610e9a195c40785270a7a076c10980571fca095c10a903d1f0220040be8c070596044a29ec5ff0a7e14f41d6855b21622862498c25d1bba3f94033480f9402203c66889ec924f153c3f4893111fe277447548918bfe171c3a286af0e9a195c3a386a709f2272473a89c11122249c1d6855510c649444e6c4392251272e24f860f861a169c2ff84c5242a0cec30749c99296222c69584f8912325440658890938324cc439c0cb10e513ce2fd84f2935717447c4447d8b6e11f24b2c5d712c918662cc8618934f10e47a543e389820f8a4d2c0d5177d205e2fd8816932f113c8384995829a11bc076459b80aa166a4c7c2611eb925e60508e5892ef0c248f64159805605624b7c5b3238d25b605292d292cb177495f49478b9a1d143578557128e2622062c0350d5e0a3492d80c4928f1fec4b889ab13ba2602224c4491ab12506441854f125b24b487e905514f524b647f87e9031624fa495d1731151249e06589331202245e4ee88ee90b7207c06588d48b47006c040804b23110ac644b8957158e2dec6688b2e853b168c158829c8c33168c46692548a0b0e341c5885a89530e341c58af285870c3c161429f911e2dd4603894e853b41c414e850518560a7a16ac0f724e2346a0f0c3850951031606286af01ee346c16a81a304da078434486090a56111430c490f852a4a2a486c5dd04a90e1e2ae83869217172c866874704e619cc89c825c921305fc28446ff84c21bfa483c6932241241647c868f0ea2172c47ec5b30b5e2ae247cd0af1ae2298247ad073148d23262a788c88a8b129c2a248f3862201f46c648ed845a00640e58d9491d30c24414925891cf2ff488f894a91cb16bc472451f8a3e2c621e8c3d112de153c4b843d18aa60f42425c29d109523962d885b31541167e25e859e91c320a412a48df818604fa23cc0d508f22efa467d0f1025e488a466c4ef02da4022465c509085e10ac16b460f8c2a34dc307803c919329d45598abf103e41f453048c78aa613e22b2c31f070e15943ac48c184363e022b2c5651e621d443498387084e43ac83791b4917b16cc1468d2e91670e84888459f8b3e13bc6b240bb817603aa458c17305dd13ce279852090ab13243018f7090a3116425a47b385ea0a0c3d9484f8b2a0bba41dc30f191120ae1898ddc9053) (ReplayFast.packedGroup 6 0x391a2cdc59b1c4516f625881f88b6b132c208459b9dde0f0c779458d80960e7a2b0cedd07863b7a240c4811da1099e133826f04da3c022acc5590ac1160e00f801b01d5159670f8e21077e38722b0ce291c4a0efc71345598ab20f141e18ef88ab31f6477e45438052009c000453d9c620efc7194195813e065227ac4eb06c60efc1ec44f3982a309c26f8c42896328a42588de11c7913960d1898f253d12ee2a78abc897312f425c44b19b420efc71c44838a9e26d2240c3c51d9511e66ce8f1e88d7012c6fa801f01d5119e23585a488c30fac53843cf887213d478c4187889a061c1ba84ba870f354440542d58b6245a210ec21d1b7d0b462e192268597451c92582fa848309041a341e19a423f6c06181e085630c542e0922683bf3e9c645904e803b149c00e41cb9796447c88441a78c3216920c3c44d181505ee2a791668277153c40641118676368a07ec597201103466e391f11a71031606880fd15760f4406880fd14f220842e687510d261d3c34387970f3203141178017022223640be8c07068e182c09d85a9158216bc0bd8ab51c9245d20bdc26302fa232c2ac413b81fa034441080c5002e13e4065813b22ed044614280d101fa04440e883a122e90446062801701a203f453c882109f2044455a801503be125c8bc81bd22ae2a6a088d14f15362244563854314c903f606883d1022203140bd80fd0c1e0b2a0bdc1870b9a034407e908f045e1d3c3a886870d26153c4a087930f2a207c55988d50a06301c28485eb068d0446062801701a203f42e687470d4e077c0de854f11aa27648bd881e81fb0344062811101fa0f4424b85a903a23fbc142817b0ba20e8419d91f881fb03441e880fd01a20444062817b119103f606880fd07a10446088818781a20f42088c0d1018a061c24b8110830f03f4088c54f034e2a6207ec8911191036e131923e81a303440628111039603f40c385b30b8e1d4434987451e6a26642ff84c70872139415880db09e5061e06280d101fa072c2d985c70ea21a4c3a78687110643c48758345062a23bc58d82b11f4e17042fc864e81fb0344088818703960b4418785a91332044c724833b0c1603f2168c2d11332044c2ab89b70ff625ac6b542d1911630cc45c8b22839704442734187822216cc06885c70ea21a4c3a386b90d4e031427c828d0552061c0e582d10eee20d48d08b0085a31fec8d089a08397125c0e591270eee2c8a0e5c9b70ff61c9c4c0418789f226248938b70822303140e5818702220b2e0e88017109608b469b429d903603aa088c18703a2072c08880c5002e16cc068860f11060b2c16881db053a0b0406190eb1216255a168c0c50b66034408881cb030e183c44182cb0b8e1d443498d4322990b2e2258d370b520ae62e785c11aa1072e08880c5002e0a142d980d10b8e1d4434987470d72061c0e883a12242072a0c3c0c5002e16cc06885c70e8e1a9c27c8d71027706f40ef41118b6603442e387470c922114088890116e204ec5a980cd08ce0e3459d413b818a005c14280d1108a16cc2e387470d4e04444808d2b09f2074412e80730ce6183c5b4888313de134409d81171fea2d8408c8ada822303440628b71050a005c5bb811103a20e8488b411189f2077c14681bd1d4d034606881110a9e0ae4273411181a204440c3854f09ce154c4dc8387137d061e4cc81138bf2204a088c5b30b8e1d1c35380d1030e153c2a9912d23421fe2068c11103a2153c0688f310ea21a4c3a386b9018a005c0c3828522420b2c16882d5079e05f408943cf9e621d4434985b31216350c066888e85ab25241c3894e85a30e842a88be7070e2f82165c0c5002e04440e88d37030e11740bd8257909608b20bdc5cf002e16a464484a08223153c0688f310e8e1a9c0c3845d022235647c582d08223153c0628017030e0a1422e81df037a440c2588463094103460c385b3018a11d42a788410f5e171c3a3874d0e8a1d3c32486571e6a198412b8b6f0a4e034416a88ff019a119c1e78b7522a215742da8ce90a760b2c211810f022205ec1e0859a879f061c2d9854f0b8e1d1c324825705aa23fc42080cd08ce49e45af8b3907122d142fc862085ab074414288b284af16cc2e387470d4e21048d089fe83bf0be40ed418784ae267c12b818703be153c16a43c98b9e17e430a42d590d224946688afe83bf095c846418783be074418682570b52423479887510d26153c4348bfb030e2fd475e83871801061e0c5834704e6061a15cc553114e1fe4668897e84af077c15c8f310e8e1ae412b80c5092e153c3f6852511820c5c6b589b48573139c12bc0c504ae153c15c85b30b8e1d44349874f0d0e1d1c35c81d1061a08bc2d4828503b6183c12e91210422067c49682cf08f243ac1a38d6704c60c541618f99258e38543e987d1186e0b5c21585088587154457b42b98a9e095c2d985c70ea21a4c3a286af0e8e1ae40e8830d0b1a1674145925b045e29f489085f90f46159459342578a9e183c2d985c704ae23fc3a786870e8e19cc0e8830d16ce24b459c91d5168a0a140ed825d053a01cc46f82c084af0744161858d053a44420efc1df133e077c06284e70b66171c3a886930e8e1ae42a784970fda149446083171f3626d20efc5b30b8e1d4434987470d4e077c846854f144a35c47c581bd018635644378bca83bf))) (q (q (ReplayFast.packedGroup 6 0x483444b42d98b9a1d1c14a84f908aa1dbc3ca86a70a6a0b648678f8a8a6b192435388ef125242bc29a8f691e7624ca3cacc05223e255a14ac4f90aae22a44c08971052a16cc90687fa802b0054563476f8a9e037c3cb84f90f2a11543b78fab0e8a3cd43a386b90d4e180414382d92412440c0de9259042a39b45808e551636186458942d98c020c2488f8a9b1caa0eac53282d915591e5e3b784550bce10e42b68ff28f2b23643b784f91f561d1c35c9103037a496410a8e6d11dd1dbe06f876e8f27153c4c0476f9f561d1c353854f09f2155c495473180921cc407446c98e6a49222c1c4d1062a0b420c0c0df0302069c50e81a70302246c57b877910c1069e06f81810aa22c8c0d38fad1826252c14785b11f7a032c44541cb8e8e1d4435386b90d260b2a0d3c0df034e1b2406281cb030215444a584971866160c36d87528b0706144618b22839706040e58fac834f037c364818113fe23fc42080cb1a662b5a0c0c0df030215543b786c90a9e1e545f585f90b86069c36d8bd4834f160c79941818f2a1e4c2aa876f0d92153c27c8b49123a2fac57c85cf0b86069c4318bd902fa06023cac5550d923eac3a387510d4e1ae4349854f09f22d2448e82cb15f11e4e06f85550f2615fc2a7911f17991e4e2a7891c8b3f034c157853508c9069e2d3844d0b3e069a3b7c6c901891c9e3938a4088ab037c2e687470d4e155422a472b929e2afc2d9828d241a223a393c87f127e34ac559471789ae457c3118429248511562a784548a0b14143d146cd8aae15544af46c993324964184828911d91b165128f8b153111662618458879f131c1e74187897e061a35bc5a7231907d62f189648117173c2b6808b03ea402c03346b380da1fc2060c99701811a6614388e8864f04b419341cb8396239a30cd27f22561af2305c55b1a510d961b286188b730c2c6bd45b5a3e221422c1c7510d261d3c3438bdf16921efc48e453d88863fda256c03d14f9120e21d90f888d70a0c04944619f76482222ac4f9123a2a44695886287c743b43d843c99e163c341e18e36870317fc39343558c061c9a186c37905750bce24189b683ab16c40ea42bd90f60f4c43242bb9ea20d5214ec5cf1aa1095e0c2872a83b730d44a6818516e507462568ff48227011c87240f59c6a182c29e40df81be044c07a8a5f0191044e0e8811303b507460e880f514be0af20e8c5cf03b60af40e8830d0bf234dc1d58256810b006404241db853a076c52f82ba85d71e643f542c19e0e310a15bcc151f6e2ffa10dc21b187d0a7617980f505820af414e8207041a0adc1e4815504b90a7615e82c1056e083410382f301ea173c2d483810b820bac38b829c8703127415e82c105d70bcc07a846f07910b0610382bd061a34dc2c882c0857f1cd41bc852c857b037c06440f781ee211a15dc0df17c507360b6816f0be903de41b83171045037e06f8a5f0f29039e1af8e8681bf1e542dc89990d3203dc15e84cb0b8a0a6c2d482bb01ce037c15f907b010a07340108395070210444c584550af207c48fd82e6839b008c0e681e70b690afe15d80df01ce132c15e82bf072a021420942bf8b8a0a6c01181e702060baa15dc997057d03de3ca8699133216e4250829b0bfe10e41f182bb01ee1ad440c43e3898e10e414d85a90d6611ac2c18a2707c61182359c5c5053616a47d882bf0bae115436242bf8b523ec415f85d71286073234cc9990f2a16e424e82bd093e1a64073846b010a269a34cc7950b7210e434c85ff057e15b440c469989960af414d85a90b86485484081e7070207c415f43818b52039c06f83808b6b15e410942258bba08921f1c3e30a5a293a1c0c5d700460e541c080850b6918862d885af182117c602c81228b730bdc17980c4897710e46de42d382fa04e207ac2f70fa203d417b833b0b521e5416981d1061a0a1412e8fe504f2392488940f585ee0314751876f01ea30ec35b82151a6e271a07ac2f7018a18843b782f7018a3a8c2f882d303a20c341428d3704ba08542dc80830d3203d425d45b9818a1e4c0c583450d961ae473684ba85a70bdc3cb40f583160d143648f350c961b3435986cb0d7204b42dc82950e5639bc7368df7240e4304169811709a203d408f866921063ab42ae9091116a306a2f8c2f7018a17c23b7c2f70edd1ade59888991592062c35b8f2c8f271fbc411905d11b91d5e3c987e3031625121f9c3f30ead1f8e423879312051ea67088dfb078a1ea203bc18b00ed1f665e18b8b07a62eb23b7c0c50edd1f4e72f81091bfd12ee25d8ac48eef1ddc3f747d1818a3a8a3d1c84d0fc6214a235c47108d5076e17b81db018a0c343d1421b964a086c4de445988b212da3dece0d1d8e0f0476246a39c1e1a8c76541db85ee076c3cb47af8a9e31123d1d1a70f5d1e663cc87a317fd1ebe06291aa8f470e241c68be48f330e2c1c68bce8f2f0314064479585ee03123c9c17f02fa2daa3bbc885030a211a393c5d10f791a8e1e08ecc83b707440ed44818902383a34cd2a311191a3661c84d9183512560b88175092919564d98557184d193e2a7888c8c43441461c43d787ae3aaa30ccbf507122f721b2c38b071a2f22183c3c11dc90bde14483070c020bdc7b183648c1f11c48ad45eb8c1e17ac1e083c51e4d183e7928e4307863c8a305c3c507863c0a2f5ce45077e) (ReplayFast.packedGroup 6 0x3354029403f9ce201a400d803f02423b62093c1651d4904861fd8033013a083c7748c0d0c6a18ec82886d90c8e0edc77784170faa0ea4218845d08ea13f424d4105883202d60b48ef4801f003c71180b51d4a041c83d8e8a816b003c711820920f63f941078ed91d1639c47748135016902ee1238226816f3a2c75c812f19ca3f9476c8e71041e3ba405ac6dd02e23baa018d07b1c45003e0bc8057218a1b9c018805702f220e477a810d1d16431405b809f1dde02ec75c800f00c611742388ff51dda3504016836901be03a439480431ce204c443d86451de20fb41f2406381be03b2007c0df02e204b405b809f00ae21947768d41001e041484082c523a60b9c09385ab093a3bbc1b4802d025a05c47758eb9101e3bd404f804f02f2117423780631ce205740aa887b0c8a0c440908ef107da1d9a031c45d025a05c47758eef013e013c02b81b708ee04844608369005a05c4775806d013e013c0f983b1016a189c03140b583563b640d0802106d23bac03681790c7a18243ea8393016a0fb429983e519d618cc7788ee9031e0f7a0f9c6df20a218f482987d504c60fb46758ee8836f3bbc016809f036d003e02b8d411dda3bac75c880f1dde013c6ad8d5d08ea121c24981551ce2354400741b795a21d6a05dc05702f205ac862403180ae05e441c8ef5021a3a2c86280b7013e02ec7388027036e0b1416f82a10536219477681f3056a3bbc407803105fb05ac75c4031813e04c408b8eeb1dea013c018822d02433b9c1348120856b12440b58eb9026221ec2b88ef083e702dc4328eed004e015c6a084910ae20ed40b58ef10e523ae4096887a836f02ec738805702f220e40868e8b218a02dc04f817102d6494c5348eb908ea3bbc407813110ae00c675c8eeb02aa3bb4025847101de0ad476c80310b223b9a0aac369127a0eba05dc5a10b32015c0bc8839021a3a2c86280b7013e013c6ad8d5d008605c40b58eb903e6494c5348155017611c46a081f882ab203c777847500da3bac0218d5b1aba04b40aa8153001e06dc011836705fa0ebc828905304c609c477485731ded0bf66ad8d5d0b363504386840710dd003e777806d1dce09a453992d10e06004400790510d2e1b541d7822f0b361c346a041f382d63ae403681711dd6010c77a80b7058a0a8414d91db020603a40778367025a116423888c11dce09a417e8121160e129c778837b1dde203c6a0861a82430bf403681f305fa01b4090845b0cd64912460d0e9044d0bc624782f0917308cc45aced9214a3b9a43ec13510fa33da459c56f1ded215e6a0847101be47f241cc17321891da60af821521c511ae1888fab11860c6c3a3875102f21ae43498857068609cc08b87691a8d0f8e14785cd1a66427c41c8750812704241f1408b8b3a164c2e7846b01260cec045820d213921c60628b79158a0c5c59648518882034c38f46758cea19947bb86cf10a20aba0e7c4cd01ca073a41cc1bd0d2621c205fc0bf01860bec35286a719361b2c41c8740817f133c04183111972057c0bc80be91530c6c04188a90d961a9c35c82fb217a4702454cf0521ce05e413988570742045c82d489985ea32da3d7c7af1879222604f8732910f35642088a96910b037c27c488389660f9243dc36b07ea335c8d4807890df3fbc21d486588e247f23e9c469073d039e3e980018002039a431c01924dd21867908e4107863c6a0fbc20f1c8214e40fb8e2290a308fc1a347bb9db618720dac1b505f50c7e146831f2331161e35386490b0d1a4632486a70b3d1a3e348868e8f73032c0bf92188d231a445ce45878556161c8ac46918f761ee406a8ba5173e2b943488ba3109b0c6c46190b90aae3ce43ac861d014a448a348cae5051e03545d28b9f16662e8c0fc85c92386155c3a381bd131a0bd435c83091a7a307c92c468f81be282a165c6930d1e1a44165484b918a256447891c51205150e2a1806090930154038841d20a5044e0268112908f17f42dc484382f23c1241dc41507de1b4a41bd021200211ec21192c11f711f763ee81609047382c75f83c31d75208673d8e05078639fa40dc04f00aa38ea23cc4791c7d20561518f7a9027261c7d489b4901b0ccc17a880d192d203e77784231de920360cd849e83d707ac12c434f86120d3c4704773a0321dca402c1d92492458a1afcdc71a720e141e68d4a800300041af823d1d191ff645580cb0ff9200608c8a3c8feb040c0b482e919311fc639489968e931334071874924f914ee2ad853a8fdf0e3450b47ed9dc23b8c1e185648fd706e4958468d8d1a311a3f1c04903b11efe26f921e8f470a840f391e68edf095480c8212882300940624219865640aa03fc6a70d7214d2012c0df0ede0a5410c84cf061601fc0ce860107564a143ca8f3f18ea10440348067069a0092208c4cf1fbe05240b28411093e05a47b087ac80ff0a543b78219061601fc30083ab00d20a248fd836080ff038c03f4797840e0d723cac59321091dbe25082950432067489b828902ea1c8229ac2fb20be470210cc219052a221c29a40158a9e005210cc535052a180414489991caa29f41f48219007914d62508999052a480c10382870e420674264830b12ee05b48ce44558aae25ea14ac29501890b662918d52852b037c2a7876f08aa0a5416c85a709963d6427c89570b4e3d64563828d22f2)) (q (ReplayFast.packedGroup 6 0x3a92044c0271d16003c8f7865302c641b47bf8ec080d74a241ba8cf50ae1017e0138e8b19ee194c83683f71efd015e0138e8b080203ec73886350c6e1934819863f00be3ae402b816b0ae23a9423a8cf680bf02640138e8b026a03ac0078f6508ba128202bc16f1dde009c745800f017a3bd201dceef1ab6357403580571c4648dc21d8ef501b639c401d80891fde2a9a02bc06b1dde009c745800f00ae027c02f86250c5618fc098812d026a39c491a929b0966350477a8837009503ae00784fd0321017e013805f1d1501ae7778179004e3a2c0078eb9015e04bc0358e230052027c0ab867f0cfa41dc8068061023e03ac6a0415782f23bbc0358e23013e009c7458eb9025e04c6007819109fa10ea035ceb9004e48dc21d8ef50a2601ac738803b02ae021a07dc0271d160fb42008f7f1ce103ae2518f4281b713f406d851b1d81036e0138e8b001e026409a81910cfe40cc05ec16b1d4a11ec8f7406b804e3a2c017806b0846015427e800f015e04cc28d8ec10132290c3aa87330cfa08bc806811f023a128c10b83e51c963b9a031c47b009705ac7524033878e0cac41d403181be03a2013c04b004e06dc7764027806241ec71180bd1ce2009c04b800f01b63bcc28d850d1d823bd40318ef1083e0dac1fa80eb1d7200cc07d86f0806702e4778803307b6128c09540fba0ee1ec2075c13110f5018e018804b006615c424b806281b7012c83d8e2301b6106420a8ef525123bc205ec031006641ec711800f1ab635747eb8e51017a3b6401580eb1de6146c28684010a323b0477a8ef104a2092c04f841f00e23ba4773825f222903ae01880331ca2131c025842901d6125c2388fcc81d700c40198e51098e3f5c83d8e231aba03ac77680db08323bd4287861501d903ae0218707009502f601880331fae012c83d8e231ab6357412980eb0a323bd4779841901b63bb42388456809700c483d8e2309fa3bbc0258ef30b36105c05180db1dda11c405e83ed086203ec37e40eb8a16143c39c40bd81b63bb40518033006213f40078b17073639c41ba8f171de218bc1f8832c809706547768033253639c4238804b0062143477a851b1d82144c007860f087e03ac1ff8eb9017a3bc409884a70fc90656018851b1d82143477a907b1c46027c4078eef00aa13f400783c1005a0184312862b20ee400441b863f0eb63a940ca847524a605c43b688171dd6414c190885881b700cc01884fd001e036c1e3832b0da500ce6ae8d5b006200cc7388043033200cc738803102a6356c6ae8e4883333fbc0444033806204b427e80331dda086471181991d8208cc12181b70b35090e04b800f0e863c5a119c2331d7205140188d5b1aba1462119c1991d8208647118027012e00cc77680730062132409684fd001e045c521815d0cfa0c3c836807907da3d9a0ccc19900610866019815482973bdc1328ee8806700c483d8033025a13f40078e2311ae3bcc28d8ec10eaa15e41198ee882433c5c04b88d0820b029c007821881f7388c007870e81b70fb41fd8e511ce100c601884a0807f0fb421d4031807e3bcc06d803f1de611c4776803108ba003c83d8e23005a0f1c3128627204218f43ea83911dde00441b58ef10ae211d424880fb1d4900c61e2803081b711c41fc8eec807f10ec01f84cb07da11746ae847101b611c426583ab0296067c0b4816302ce0bdc1ae8ff50fe240948c440db9dda41ec711800f1ab63574760809f01b6350439e856f0af23bdc7748265093e11d424482f1002e3bd4213810509223ae41218ea4820b0acc0a2816d031e0c4a06dc09f005a003c03086250c4e408431e87d507223bbc1b38011077a11d424886291d4900fe26585dd0209003e15a8e23001e3b0401f8ef30a3604840b28ea502123a2c0b3819f01b639c46ad8d5d08760bdc1f6835d132a0d6477482df043e303445c42df801e3b0401f8ef30a3604840b38eeb1ab6067c6ae82b51c46059475281091d160bdc4ca83591dd2098c0b48ef501b639c404b804f00d618c43098427116508ce1178233047a22d2090c00f1d8200fc7798d5b1aba04840a5814d0e7904860078ec1056a048471142b5807e3bcc00781519d8206a483d8150849f384c25041518a363d3c21d40db801e3b0406d814f02a200fc77981059ab6357439e40db9fca388c027803f1de64a6c776800f1d8235740b1816902ce059475c8ef51dd63a9403681091d16093c6fe8ee907da100405082631de20dac20f871919ad00fe06d803f1fca0ad4777800f1d82059475281691dea11ec082803f08523574711859b021214747458dfd204a152407684970d1d036e08282b51dde015401f800f1d82067c0b1816902ce0cf475c8ef51dd601b416f90570f6e08bc06d8ee885bf003c760810502ca3a940b3819f007e388c0848e8b06ba4092082c03f001e3b040a48e8b05be041471142df9fca00fa15ac03f1fca00fc214800f1d82388c15a82df1d1605a4173837b0ae2058c67a42e7808605246fe8b2b081611bc36390d50f210b7e711800f020a3b0215ac1b71d1604240f9c0531d4906de1b98df482ab06a4776403f807e3bb40d4815483570274219807882ab00fc7768e2301be003c7608e6102433a2c082c109024d014e1b98491077100fe01f83bf078a3bbc0ee8e22807f39c401f8e2307f602740078ec1020a) (q (ReplayFast.packedGroup 6 0x2bc09784a7011a036202bc05f1dda001c77880271d16003c6ad8d5d00ae13f41f98e71016e027c0528e231dd2027428c40b78096015c28984fd00da009c745805f1dda00dc0038ef10076107c038800f015a082c370812d08ea11ec77783b5003e0df473140999fca388a02bc05f1dda001c77880271d16003c6ad8d5d02d610ec75280ad00ae39c42048099013e02947118ee90af60276142814720ad02660138e8b015a01b40038ef10076107c038800f0dc211d423d83bb1ddd02367af8e6a80c700ec013806308f602da03cc1a104023b640d280bb1dcd01b62bc856f0295017e04e8ea5004e3a2c01d80bd19ee40cc33f806d001e01e4046819109fa001c778805f208239c203cc03b013a3a9405e80271d1602b40038ef1083e01c400786e11fa6026403c40bd88ea11ec042409d83520bf471180271d16001c7788545007502168548eee80f339c477482850e1901b60138e8b025a04d494d8e7080af0fd43a5403b9dea332c01d8057005e01e42cd40598da225b434d40579dea001c7788ccb1dde0db420e805500e2009c7458d5b1aba143421d83ed0af215bc7748ef7014a099485086ef20da0f747bf854d1ce23e6412582288077003c0138e8b1dea00ec7118029013e018431280592042001c7788ccb1dde107402a807100ae3a9405680f90c2605bc0ba8eb91dd60c8c08e405782e63bd2017c0271d1604d4017403b8352001c7788ccb1dde0db420e8eed00da0ec404e803b013e0294774857503ed00ee0038ef119963bbc20e836d00763bb404280570cfa194c0138e8b00aa01c400790a102e63a9405680f902ea05bc7758eb9063a41d204ec0071de2332c777841d06da00ec776808500ae1bec77980a721b5021677680071de2332c777841d004e3a2c00784fd0a1a3bcc05383ef006610c471186fb20da3dfc03c406d8076001c7788ccb1dde0db420e86df20a21bf402b84fd0a1a3bcc05383ef0861015e37780071de201b4779843b07da015c1ed406d8dde3fc402bc4a301aa13ea01dcccb1dde001c77880271d1611d4246923b02623a92003c06d000e39c405e8ec1004e3a2c09a802f00ae00ea036c0bd1d82001c73880271d1604d40178099001e15c423a849101b63a94329887d20da13f407d843a800f035c2008ef3017a3b040368ef509fe106405383ed000e05541024007800e0272036c00725123bba003c0bd1d82035c2008ef307da001c77681271d7201b40ab8195020a05d4775826904c63ba41238085044d065605e8ec1024e3ae4036810501ae100477983ed000e3bb46e3815702ea3bac114826882af0efc20b80552165049e0b7810581ae100477980071dda0efc20b80bd1d82029c1f680271d16003c77a815709fe0644218812f0dfa3ae482880630751035e0938ef3017a3b040038eed004e3a2c08280d708ea12242468eef1d4a105c1df875b02633d5467b40d7813a035c711927b154e041405e802702de2aac26183e881af049c7798417000e3bb41b480550262041426880bd1d82029c0138e8b006e0f3400783c7156e18948008059075216ec0b78eb900da02bc09780d7023e04743028f2908860a3c2948f7c820b02f476081271de6029c0038eed001e3bd427f8157032204b45538e23078a041421b41578cf6055404e867b02aa04c400780071dda19fc83b83c71c46414477a80bd1d82009c1d48063106e02de05b8ea48263001c77683bf0139049e05e8ec1195e00ea05ec0bd1ce2049c2008e64824f3bcc0ab809d024e065400780071dda04c471183c70c4a40840d5cfb9016906560138e8b015a049a0abc0071dda003c0aa8625078e04c4711415588ea001c776900120420ea406d8eee826301e405ec007004e3a2c05e81310243048401741318a363f8473241218266058c75c40bd804e3a2c0b18eb9026600bc28d849e813b15c47774007804e3a2c0078a331ce2001c2b88eef017a3bcc017809d026a3b040d48e230b36150c31281651d4a20dc05a40bd946639c40038571017903ae04f80991c4601e67f28e7080d7388c0358ed9001e15e421c856f1dd23bdc0508265250618b4816905904fa39c41178cfe80d7013c27e80271d16003c6ad8d5d009a15e421c85ff0ade3ba4035839d143e3bdc2f2826506ea3bbc67c84251ce239cc7328ec1026a2222035c405087613141cc402f9de6009c745802f00d603ac03c8eef02aa105c0904079813a009c745802f001e124475280db015a194c83688a30e7e01e406c8eed07da1174020873681d701ac779809d004e3a2c017807301d63bbc2b88ef107e2105403c86310c761ab43238435035215c47788ef3001e3bb42068ff119963bd4269885c81d73bcc0138e8b005e105c0758eed02430fec1df81aa81d706a4035cef3004e3a2c017800f1c4601ac1fe812080d73bcc0078e2311ae3bb404e859b00d63bc466d8635206642a406dc0271d16003c23a849123de3a92003c06b000e3bcc05ec3ff007600467328ec0800f001c0d48e22800f027405e8eef004e3a2c0178475001e001c030866b0c4e41b40088eb9026635dc03c84a307da35e2008c47506ea3bbc05e809d001e009c745802f00c218bc32384170c4a40041d780110096003c0038f53082e49b47dc8eb91dea1b9444140bd885206a42cd406b80d6442c2b8847507da100c73880890922) (ReplayFast.packedGroup 6 0x32fc2f240c18712366204ec39f008e0972042cc1716120c6c5ac40798bba175c53e8309033e178c30a80170182146c2888ce502ce01e405d809d02ca42a410381f105ca07e43e883c880f317742eb8a7d018201e4184819f0a361c6c3b28b0d040e005c1de8ce50a361c6c0de85dd0bc6175c30a801703a60e742588893010a1a3a03cc3090bba175c53e819f0a22059c060871b0a36339458685e30c2a1ca4524801f0256113c96e807901ee093487c40f78b86402203cc309018a04ec03c40c18bba175c53e8309033e058c06085111fe903062ee85d714fa030407b8765028b060488940f78bba175c53e830903dd01e63b280c701ee11c403c80c681ef1f645778e03175903062ee85d714fa0c240cf801702ca059c0a280c11ca22c5c0438aa725ba006c28d82e9077a16f2060c5dd0bae29f4184814502ce067c2f18615002e1fc41de8fe507d6051c94d80c108e203140fc80c71d2e0f2407b8871019643720a3c3090bba175c53e8a71033d05162ee85d714fa0c240b38165033e04ec0a28e51162e4b740fd8fca828b0c242ee85d714fa067c060c5dd0bae29f40b184c50c2a1fc428d85111fea1d941f580810496102c0b291db02ce11c423480c103ce213c0dd414181be411209dc0df05f104ce2ad8f82826320b423240ad815a20c2097c5b10b8e1d3c3438c93230613642b4856721661402066c0cd0e5d049e1bb87d28243059c3fa402b80564452082c5ff097503f60698441023213849168c8c81f7032c8b840eb81d62baa07cc86f008903ae07589a5177a42dc07c89110196214a07cc9a5177a16b40fc85c90e8e1ae48e181bd01f22ce4413860124b208543a0831501c103e64d28bbd0b5a17243a886930e8e1ae48e181bd063642e487387bb042a09cc3b8899081d7037c50740e185ea38aa01fc6490e2600fa06dc8c30a3d035e2b08e1a817b093c0cf40bb81761b8c05e84ef097a1f9c63392650f3d02f605d84ef226e02f406b88cd0971035e27784bd0b2e12d406f83e6817b13c42fd858f017a05146bd40bd817613bc89b84b8817713bc0b1816701fa495205cc80d16e502de1f681a6816b32ec41840ad8a9e20d2053c5570a9e1fea051c55510bd027622684b70f3e459487940998b7e214204bcbc3075a306a046c95512760f4c48f4089857a2252042cb8b14122b842d883d480f3208441181331d2d01c649088b711c642e447b406d831a4884284406b822e327a031c1851ace173418a83530e9d018602180b9028603a202fc5a71c9210e424b8a71134e15c47f284f480af17e419c8d7480a704ec27c404b89be2d7a01fc44103c100ee8a78c008067133c18880830ed2202a017c02100360762014c1192145009e18d8f388023131c2648180801f0c3c070400b912a300c0668954800f00bc7118011000e3bc403880271d16003c0198eed007611d401f8ef5083e002c1e28ef309223a94056806d0af21b840508ee8801700ec0138e8b005e388c0148011001e002c06d403b87760042019c011006611d48544033804e3a2c0178e230052004400780331de6028c01d86f701b500ee8548010806700bc019806b087500ce00883ed03e635746ad80331ce200bc7118097004e3a2c014800f011247bc75c865302664a62019c407008e02ea017c033005e3b040138e8b1fca04847384033805e0542008c02f1d820594777802f1d823a940198011000e3bc4777803b0ca61bbc6e1803f1dea129c75c802f02c63b0201fc02f02d23b0201dcea5004e3a2c00791ee806711ec05a40119d4a00cc77983ed005e0042019c3ed000e3bc40178ec107e20fbc7388eed008e2c5c0a0812d1d72009c74580ad005e3b040038ef10066194c806811f094e02d2019c0271d1602b4777802f1d82003c0d5402f801e00ec01f8ef3005e029c27f8e7100663bb402583ed162e04b40c8867f00be00fc0178e7100663bb402583ed008e287a025c0331dda012c752805700a6017e01f802f1ce23bbc02f8fe50b35017e0038ef106da41dc828803f1de6029c0138e8b001e1e6c03191e31c45015e01f803b1de613fc05380071de21bf47a6404b804e3a2c05680331dda00fc01d8ef309fe029c0038ef1083e003c21a86fd206633dc7dc8475010900ce01f802f1ce200ec77984ff000e3bc40078033013100fe02f8eed0076001c77880271d16003c046803f00ae39c41fa8f7f07e618d4269903319ee012a02bc05f00ae3bbc0308fe51a81015e046805708ba01b40038ef100be3bb41b580271d1600dc01d841f00e2003c6ad8d5d016e11d424880db1d4a3d4c02880ad06de18447e9809f1dd201e4711406180da009c745805f1dda00dc0038ef1001e03ac424905120ee018201fc08d00ae117403680071de2017c776836b004e3a2c01b803b083e003c05e8e71007e3bbc0758849013a414483b86ef07b60e24030c0612476018c711403f800e3bc420f80271d16003c6ad8d5d016e11d424880db1d4a194c32d86ef09fa00fc1ed40bd86d60fd47bf91a907b502de1da837d0036007c05d8409016e051c73140bb8876066404340b78a32126204ec06d000e3bc401d841f00e2015407590a0811b015c0038ef100be3bb41b5803b004e3a2c75c84a71cd619bc04a8cd707ea0e247388ff90131015e0138e8b00be3bb401b803b000e3bc400780571d72))))) (q (q (q (ReplayFast.packedGroup 6 0x18403883490102480c0a68fe3009201c2040c2890c02218c0769087045a0eac04087e280e30a2469e835d0616218c3f1908680c3019c300806102ce1bb4394880d076e0482030c5a701da480c250404980ce0d42020c00100ce0a2430086bf135a32dc0c7830b0082218c0fa8fe70fc6084c0f482e305ba119a020c1711b21006605d849e80033f9483d81a90002269c7a7400184123f948328069003208ac0d4907b008207e41448049030201840008967133a26f43fe838b1d29000669d800101964782030c95511564ae44784049a0f6480c1274041851207f4199818f02ca0b9200bc05305f602b2004c041099a005c004815f0106112c93e815b030e35e4024806102ce0d5c25640618896010400b80490e9201a403380428093002402084cd002e057c041803d806201c2004c045006200f4004833a807b00f4004c009008500f62388497002e0104225874900d2002407280c3008a00c42d3813b018a3a8c7848e37007a0f141e08f0d1e1610ec247848923fe000c660403d91a62cf45e38bb515160c7c509400980820114018844b092e11c4004813b018a3a8c08840098ba2164c83d8009092a00f41f4819710cd00261b1827f0ba204b41d1849109123d8430382c700123304934843b0cde13ac04a8ff080830a140208143002e401a020c0410c020a1c0444041806205ac0248031018a133402280171d46010404187dc808300c4022833b0276112c93e812d045e0e7403080411cee0f5c6694049818a265c88940458062012406285cf002e17f41d580870302169c22582830572011411040878062012445080c4809322442e78017009217f41d585c10896169c14e8081850e2382024c5c1009217e40e64049892e04ac0cf80310276037c225924f1d6a01240b78e8518560fa40408ecf011a032c07040498b82037c2e785a70092168493580df092e00c409d80490256067c04380e281c320044f84087802e169c070808681c70a2c35088c511b6240c47883170d5206f42c887008093169c2259101249e125c01885c101be173c00b804901c3132c6ec40498256067c09d801707d23b3c3ec808d057e3f9c02486a114ee0542045d0ff04b902260b18880810304ec0cf80c5011204ac7674071818a444a021c60114f900c601882070b4e112c2e280430062022c18680371aaa3d441c18cc1099a0aec1bf801704121cf404040378062010c2e2844b0b4e01c405e8d5505760c341bf849701c2037c7f38209033e08bc0f88203000e25043518ecb1c1e3a1476180370dfd03861038030817b081c045cce500cd01c617b80710ba622640b380e080e300c402185c50896169c6aa830d1fce00c400b8f47050601148034061871e49f2018c017008600c4225828504aa097403085d508e628cc01e86b5011501862e2844b0b4e35540dc852d00360de44cb927d010d00e62e285a7057e3552018c16f0086171422585a7007235540308031036614b2018c03100c20eda018c0310b8a010c17781750f59018602180391aaa00c42e2837f0f5a01840ba82ee80c3169c01c846f002e179480c8285121900e6018801700d211c4162847505c20d8c163803900a20184010836721ca429c67e827f1ae602cc3298609034606941979019068101862e8806107d605d401e40618b8a473a018c471006201846e385790741018601880e300d201c4106803101c61244246801700d201c40b882db039e08bc12e816500c202f467e83d90abe0cbc826803d04f20d6c167842304da185c1f040bd858a08bc53e8577100603d43f68565078a0c1a038c017050a1dba018c0710062051426585a2806304040184071897e46c2024c52d057600643f5404380e2125c02182a305420a6c00b844b017a040c02480e924fa1e7c23985db113203e40e9818121ca052c0958fe50876120207cc2a1002e03e41018591105103e604390e481d3030c14d82a1054601c405e8049051603e2024c0491e8e008c074837b1981040e10682070542005c8f540f9a22617343a386a70556441a05ec0f9017a0834103810281eb1ea42f580f50ab23ff47ad824482071714225859d002e169c6a8825481f301c402182a305420a6c22580491e8e03a40aa8866817b01c42ce85c5002e112c2d38285017a3f943b78fe501f2020205ec2851aa20962040c4b1100501c614d8e6101020a84151802306e6010c00b844b02aa01c4266815a80e3020415082a300e2008c1ca808680e302042388071132e476a038c5a70b3a005c2368081008611c40b082a1054647c414d844b1cc643942f281bd051617e4300828504b2085403882070d41020615080170225010e15081030092125c00b81131b1a010c03e80bd0b221a62024c01708960204615804921c9040e2ce80170b4e040c65a81490b3a040c53e819e8293167400b810307560bd453e8591069e38aa081c49723b618040c88017033e055c0ca81490206059c2c881eb05c906562ed8191149204820abc5db0542067c2ce85c5002e112c2d381568323176c15182a10b3a171400b844b0b4e0d5c0118207033e055e87283871bfa058c524815682df010c00b8d8c82af47248e5415582de472a0a8cfe50d4501c642585cd00e21d1c2aa86a7055222fa0a5cbad11a6284c5778bb50f7224520a3ca971d0904ae3ab87768123065c04840f7997a) (ReplayFast.packedGroup 6 0x31940098d928037169c2ef80f31fba32bc7a2840b03c20bac0b483b706ce006c00f8475000a01440778c7b18fe31dc0ec83ef02a2055613081cf18b9054620c8113028a054404a83db0aae135c5f340ef8b4e16a41e28df31bce107c0eb8d6902aa04240778cc683c3052c0798fdd076e006c00f8f4508ea37346378d8b1b9e10640f081551ac207ec6d241e18b4e16a408480ef198507660a592a5015231920ebc1fb1b59074e9548d4e839f07ec63441cd8b4e128424e850d1fb907160a58d8f1b76349c36e8c9c836f169c248849c835b447c434418399ba31a40858d1c8297083c10685df0b4e31a42bc8dad000a0f141e18da51b4e0e646579295081d04c62108de881eb317463985391905003e0eb800e81d716dc1928f86807f135c01f40d58a9e2212002c451000a03ac07a8410800b03ac228841101aa037c2e687470e8a1d3c79a868710120fb440e854f0f822ecc5e284f9000a244c3488b9500621a3c3af84d9163e324c280841b04e2060c0a5400581be13e41f685cd0e8e19243538083062200145ca9043026231aa002c0d5178a1f0420880310d1e00145e041a7918605e40d341878b5a061a0d5d04321be04c622f8130834f0c6c29a40f581ea234a0cdc19b01aa0e3406f84f902d2255431c8b2c833306640cdc1691805066606f84f902d2005461c8b7912aa061434885f90d961c8c1a283150a8d05a60d380df013244d4053c99f229e029c375409981da205c0d340158b86069c3d7819b033202ec2e08bed035616ac2c585e7035a05a40db910d018e034c04c871f0029026655e8c150132309a0dbc5c3034e03220b4c1a702d106b62e181a7222506ae86485c3034f0244062419b8a46149c61f41998b8212620b4c0df207d02462fe8169066e02420c7ca6113d62c4457f88310b66432a0b5c16d24cd02768a9809c82d305ac06f816905ea081c012818111fa171c3a386b90c92063c4ec8a37117e014c93c8a250b4e132c7ac89eb12c6046448784f8831f009447e85c70e8e1a9c0c0818f032f20c45308d2b11d5063e35c86a7004a037c0b582fb110e169c2658f59031e032c453418f903e1fa443b87f90232243c445416981be0a240008197066a343c0b4818e832f037c02980ad051e05ac01288fd0fd221dc08c85c707aa41e43a381bd1ab219cc35c81810b4e0c1418084cb1eb20c543fc818f046e314a0b5c16b09ee00620b5c19702d60664687802524ea162c423817b830206f4881817b157506662fe8198832f05ac2fe8197033313047ac858b24e5065e687802501be3eb20b5c16b09860c2c2fe879524e905ae4cc85fd032e05ac2ad83370bed065e06f8d0f1fea44d41e888a708c2267a0b5c4c11a1e009406f811702d6065c2e08d4c832f23f42e387470d7244d41e89103051a03ac0cb855304720c145914197937626a416a89b8832b170c19c88b10be905262e18062825f05247ea4005800a04ba02cc00500b106460028888830f0014426402b800a00aa0b7c0050e65059e0028a3a82c700144bc415f800a25b2006c00500190576002911482af001493b4155800a3b4a0a8c0050e3905360028714829700143e34149800a18220a3c0050c09051600282c8828700141b7412b800a1832090c0050dad044e00282d68207001480b4101800a3f6207ac0df0afe200c07a81c501be04044c9810302230bd400041039f06153c2ad8aed004e2cea080c0d5105d03d606f80f501f31d1c2e640f58d4e15fc2a790af15d903b624f8031094103a60ba91368097012c5ba40e79fca40dc0338fe3152903961c587ee81c7153c49c40e181aa01ba048c2890121026e06f91ae811b15fc51b4089935e021e2a98c2481032c4c2a88af480df01bc6144071819e161a037c54f185d019662180bb1869018632788948093030c019404181da067c0958146807f00fc1af872318d9001600280411f8a1f22020c7470d72037c02486b90a9e0102024d0290f1d010627c90270f4d00e611f9190805f3e948734021898605740b48ff4800b1f3c2a787d680070e9437a4001800201040248003000a480c250830b1a7a480c03382890c021334021849f075621d436488af00710016001800100820014010849f089601241448601005e3d1c23985e31022120a017cf45024100860028003092e2032002c00100820124001800505121124748802f1c0e028402784a1058a019c28a851b0a22127468a8e991d3611d40b18e8300423a042488e9708a100be70380a1009e1284162817900ce145428d8511093a345474c8e9b08ea058c7418aa5004310646b9903300de08a474740058b4e178465e8fe31a7a480c18a8335152e21ac86890730c81000e00080410092018400185a7110e32f2001c04103360104000804900ce0a2419e84a1093e112c03885e306120d2423982290dd23d1440d8005042607a401081a100ca1cd40d9816307ae039c1f6848b00063624040826304f61a7434d906320da00bc71686d51c1500be050821f19de39f2002c44b08e63d14114806703e200bc4028f73000e06840d6848502c61adc8ee80031b6a15b41eb8267000a02067488ea9021238ba002c81b000a026c0508e04800b0a0434f869b2106184c002858080e3059c69e406180020104024806705121804901830b0942093c1d580430e6a1b24843404980ce)) (q (ReplayFast.packedGroup 6 0x1d4400f84c5008e20fc3f287f7015a0b2c037807b1bb101763a886930e8e1ae478290e7258a474202dc0df008e014a028c877008f001402d8c27055a0174023802d00b62d8c0be80930196007c0288b15199201bc04dc7ab00f701e41e7405d8caa016e02380930196007c27e879d00f6026c0be8c090ffe43342e5896f241e48340de82630e8e1d143a78291052602dc339870b0cc2407c08a810f0d0a016c02e8137024619a4336866b206604ac0f1814301fe0e9419884e31ba9026e0168b5e80f7007c27e879d008e024c065802d0b9a41e43a3874f0ce61a9c2ab8ded0cc24ab40de81c7016e01ec0be8ad280f7045402e813f027201ec2f886308127014402380df003e13f401689fb147a05f43ce90cd04e6125c5178a370136007c2ff80df003e42c42ad82d91471014602380df003e13f4016832700a227ec51e8a2302fa1e740b490890b9601bc3a3874f118643ac339866105a6043c0599205024501460288c27008e01445f887db16290146023801f09fa1e740b4806f1f56483c3a38051011b1a4457e4051a29e2fba023c047125e24ec49b801f126a155c2aa82d9114a04cc48c4047808e125c00f40479276037c45d80512086248a00fc01f005a2d842a78b5e803f307400f8b130a9e2c4200fc0df003e22ec51e8185005a0314461806f0bf2052200fcc2d003e011c3bf8935011a05a40c3806e811b007c2e687451e6a24d42ab88a5006224bc80e806f01c2015c49b80598ab60b62023c5cd0ea21a4c3a7868703963e9c7c9858300dd007e016801f052a2aa2016c08d00b200b4048806f162224d402390b6811b0164016809100de16b42a789391626483c43c405981be0232028c0cb019e248a016c02d01be0444030404fa23e2fba016c02d185a024414a806f155224d42d6828d241a21da023c0cb10ed00b606f8a3d052a28da015ce570a2e2f9a00fc2c50189006e06f8a4c802702a40c48508801b004c006801f0412084495381fd1b66001c248801b0a72369a00fc01f0026052c2ec81cd0af9007e00f85a70912127200fc00d254e07747ee401b801a052c7f28d3f1b0a001c2728c948027004c108800c802715bc006801303ba369a009c00d000a36b41df81a91b490036009800d0b4e006c6398005003e31bc1df802b18f5007e009800d003e05cc627401f8b4e0e64009801b18e601540a58c65003e101c0238cad18f60e7c0ec929d02aa316463b8415029631940168e4b18c24b548168166805b08bc089401f8026169c1cc83ed02963194624801f1906099432c929d18b1007e62485a707320fb40a58c650bbe17842b7840f06ea454c04e8c590cb2098412f8c5d03623182009c0130037332c0064013800a003426885a70026006c1e283c10f32376c2868de506c9006e00285a70732006a009c005001a052c2d383ed0026007c1e283c11bb6363c286856f0932378c246826519ce00b46a48659193a10046eb84211f46040c693402d8782081c6d3401f800a169c00dc00d0056006a009c00d0b4e004c00f802b8a1a128200fc5a70942169c002800d0a22349c00f8dd706ea32b42c69153193a33140e98175026a071200fc00d0a22349c27e8ddb0296363c05083ed009e10547a686f902be05d46dd4013800a00341e18fe3087214440098de7083a34b40a58d97009e003402c81751b81004e696814b1b2e00342d38375195a16348a98ca3198e353c0ba810d026a05646e0400d8b4e003400980ef0731003600980511f46007c002800d0296169c2d4809307823f8c0168d271a3206dc050856f199e34d41328427040e34440158109076e4384658402d805a00141e085a708721e6407a84fd0b5215bc079809f021a081c0c0812d032603dc0db83b721c232aa07bcce702e236ea04fc0050b4e1e6427e83c1009e16a404f8de304ca109c0c880530a0a06b2079c56f005a00141e080f501e6042c0e6809f805a027c213841f195e37ba04fc163013e09940fd8d6e813f027c0ae40f5813e052c6c7856f036e367c66c8427021605740a592a103f6355a049c5a7012603be21c84a08127169c25084fd012603bc20f910b1b9503be7d18d2309fa024c077856f1ba503be0db8ce30216052c6c580a104ca00ac1038d448127052c6c580a1009e37242b784231ba609940a28651039a169c24e847509d217a40b88db6803f001400680130b4e024c67881b70942007c6ef40939f4634c4085814b1b3615bc6fc8265014200140498dcf005a0f040ae8ddf084232bc6f540938296366c13285a707320ffc2038deb02623292028c051001a004c2d380051fc610e41cc8da507821b9c6d3405180260034028802d1b5e052c2d38d850ade36cc132842701261e940c1409382963614050815c80a34a9c7ee800d0296177c2f085d90b4e33746c28da5252a0dcc1cc9153192a16341f68d3f01ee08f4049401f878210e41cc8dce801b169c24e800d002610a42d38fdd074600147f18439073231bc17585cd0cce0f2a006cc7f0026169c634849d08ea12442508c73084601540a58c650b4e10e428d839918aa31bc1b4856f1906003482883b303f603d2009c01f00260144627401fa54e004c00f80518bbe17642d384a102ca148200fcced1fba00147a283c519c5004e00992a6803737246e683c318dd004e0798fdd195e078400d814b1b2e) (ReplayFast.packedGroup 6 0x32c15586ab0d0e19dc3328c350f7205fc07d801f022e00fc9158cf2807f30d415b87a11fe900ce5b987b316e600cc10d82f5216900be2e780a12355003e8898009164a00bc2e29069186a020c05f8a4b0536003c446803f00ee007c21485d108a6025406e80d1035e02a2017cabd164a037c8348c35025a292c01784d7240e361c7c7875d0ec606f411f86b9137a031c483402f949611d4834833d003e0a94261845309a212dc0179112819b41a461a8c150c961d8c3498f9b111900be5258117164a2dcc01780bf203608fc4de403f97fe033401f894c81e7002406440d381a63232017c02f228d03be2618161062246aa071cb250d4e0bec26180c3022e2aac06440e181be292a062c33f0d01030655185b4809342bc17d81bd009100360068814816f00341c040b5801a0a72059c00d1af502a600683868147003488640a1801a3fba04fc00d199902760068f40812b00345274093801a3452046c00d0365022600681b8810f003439e4081801a3d6203dc00d1ea101c600685e480df00342d2405186220322023c00d1bb100b65258abd186a305432e894c8053031400282f7008e00a401680250122014455f888f117a3002028c0250dd616b4012809100de1d1c35380710e9e1a1c3a28f350e26014400f90cb15321f1473a80c300f602045fb407b804a2a64185809100de1d1c35c84c9033a056c08b90a3031d01c66ac90430d8901460068091004a01bc3a380711532180473a85b9110d00b60128091005200b44df802501220222016c07b00a2007c0128029008e3eac3a387450d4e1ae438583d11ae2125c0168a5109be02d2016c9a9005a2c2203dc02907a2001401280470052014400f807b012201bc3a786870e8a1abc79a87470e2616cc146925b010e02048a540898aa63102040c4d719760202043c6a71ae21ae461b89b5005a147a040c4d7240e49fc35e8ca922d60ca420d842f02ae050c04a866b023a32142558541088e0f7203dc091004a01bc3a386a705f639d40128a6080a30094023809100de1d1c353805105f639d453040518122009403780510e8d01be7d58e6880a3011c01280910d4e4a1439580510e8a3eaa028c19710b61df43954033801a2152014c047000a00a40198051030206f4048802500de06040de80251f561d1c353807b223235c45598a8f153210b472a86bd003d01ee0c081bd22062352028c03301220094014804705ee1cac7d580510e8e1a9c39340518e2e007c1848e55012200946ac913f1f561d1c35386490d8a348400f800d0ba2130463e4033808e00a41418051074206f403d91c30a3e3eac3a28f35006501ee048802500df440c55f4051808e00a4048802500de2afc2d985cb0e8e19245f38005111e03040288c0080df00340238029004a16b430085b9003e172c3a28f350e1600cc559887f219629445fb8009181d0146004849e805300a40288fab0e8e13240ce8309008e00941418721062a3ce403f8b230aba2c8202ac00d033a180c1848f410106219c8f4816d03fe4392028c029004a02440068c41033a0c241c08fef206e447400f80e907d22f9c1e9821109b900a6023802501221cac0068309008e01441aa801f00aa3eac73a874701961ae401480ac80ab00340238051061201541aa801f098e345481a802514c2046493182111a010156012817a80a3009446a894b051a3eac3a387451e6a003435c85ad06120d54475801f1a5242b41928e6d0a96477a023c2f7004a011c4638962808f0bdc0488025149a13e47d587451e6a011c822800d05120c243008091149a18642a8801f13562872023c2f70c0202440128a4d13b20a1c7d690b10c1627aa019c00d0616180414386191af6007e616801f006601bc0b4804711220222023c033185a007c037816911224692019c047185a0314028855300f62c4403d8055006601ec06f8a3680f7153c028405592fa011c4c28c2d118617343a8869321ce02943c3802704ca01442b1811280a3014461685cd0ea21a4c3a28f350e9a195c3a386b90d4e0b142d68047003e04b45b08b131362439c0138dc504ea09dc21380df00aa13e411890ae80b742bc147805c80a3309400f8051099a011c8aa80df16c2007c1888b13115213e2028c00d003e01449598fef00b6037c61685cd0e8e1924353801f13ce147c0d58afc80b70204028cc2d0b9a1d4434987451e6a1d3432b87470d721a9c16285ad003e04b402d88c321ce009c6e280a504e609942138055042a1dc40de90af00a1016e0238b6080a3037c028405586364744181858505320a5c08f866d0cd6190c09081430ad6015429f4051985a011c00f8a3713f611ac8d7404f9f561d4434987451e6a42e44618dc521ce009c13580a5084e399a023cc2d012201bc06f8047146e2c440278033985a007c6128fab216e470c3a380c3037a1ae40198bd6809f011c4d78087008f30b42ab8047004a0bd406f80010fed011e06a8c2d012201bc02381bd2386153c58940478506007c1d08bd8805b08e4736401f803e011c030401f80a205a400f802d0b9a01bc02d81cb009e1734046874680b7038c49a402d803e014401688fb223e19c200fc0df146e037c028802d13f605a4037801f0b9a1d143a885551e6a1a4c50d8439098e279c782899b1b89014602d8051008e028a02dc00d00a200b42e6805b0aae))) (q (q (ReplayFast.packedGroup 6 0x37b417d8e5515b6014400b402d96020b2c0168670807f03542a780130b9a1d1c35383ed001a1e7c1c28db9007e0bec0568e5500a22b6a01fc0d500321734009854f0ea2003406580ad0596395442240198026104400c854f007e2cbc56d85c3017617e4031851e8033153c23a8013003203543bc8896807f13042e8802d0019004e06a85cd0e8e1a9c3a2801f007e42bc02385310025011e06a84110b9a1d1c353803f0d7200340248649000a007c8cd8065008e035420885cd0e8e1a9c17d80cb001a00c43454065882217343a386a701aa00fc35c800d00921924002801f233601942e6874701aa00fc00f86a705f6032c3248005233621b2032c00d008f153c4948031126500fe00684110b9a1d3401f8031003e001432b83ed0a9e2c2c2d88003165e2ca402b8523075a14ea01fc5cd0e8e1924002801f2336153c58040258b9a1d4434990e722c2009a006c00d004a153c2ab80df05ea00043fd40138b6214f2006c0df001a17343a8869300ca155c189803f0026155403984cb008e01dc4ae807512d101de006803f0026155403983130996011c2ab8077113e1dec0c388ac80ef00342e687470d4e004c17d8065007e155403980050626132c023855701961fcc2e687510d261d3c3438557059606147c98fa70f160d1c83f8319083201762178112802700fc00683130026173c2fc83ab0e09004e00685cd0ea21a4c032855712ea22747c98185068e098c3c1874f0d0e260c0028fc7015a004c089403f801a17343a386490d4e155c01f805d113a167c4ad405d801a155c2e6874702d200fc353805d115a48744b4405d801a01942ab85cd0a9e00fc3a8869300ba257403ac8dd1135017600685cd0e8e1a9c2ab828f215e1a4402e889e801b03e435385cd001a155c06f916f0a9e44d44e2805b130100362ab8793082226640b485c30bf2037c2e785cd0e8a03e435387e1226a16bc29182fb1fee030c21e899718ea00348ed8023011a0652032c5cd0ea2019406f831300ea028c89a854f0aae139c45389c50596260203ac0df0aaa01ce0c081bd0b9a1d1c3538557249a1b32032c55705e50156132811280a317343a886930e8e19cc02840038e8a1c2c79a87470e26461426f800304e23efa028cc0702fa03141a34003888611f47d980031e5101062099057096100fe338816912c21e144d1818708a900ce5b380db186d00be017830b0506097403e8069005e0c2c14183a10ba60d6c0338033212e0d82019c5d1069a47e2017c20900ce1e5c2ea85d1045e0cf41a6816b069607b40b8808304920d6c111909b202205d42af83e90202107c26e401d833a180c44c80550052444a007cb25003a310c017800f007e00cc55e832516e60674264830b01c20a3c03f86b100822ffc03080eb092e3052020c00f007e2dcc049801f01c22c940bb8060807f00bc03280e0805f2c94070828f001e2dcc61a8061019200bc4a6817f01961ee4155801f007e1aac72a8be50cca19dc3438bff027e36641fd8908805f003c5b980c901c2018461a8b25051e00746218093003e345c5ff8009182a48944068abc805b0c2403b400f81c2007404a833d18862c94160828f001e305427985b71b0617bc139875d0ec61a9c35c82cb215e47444a681bd042a08c43b889bc801f2c9400e8095003e0cf4621802d001e25340ed86f2801f00740168c43001e46aa016cb25003a025400f8061092e05dc5ff401d805a170c03080df149600bc4a680cb003a2dcc0208c35164a0bec35385f90949010606f8a4b005e0192016c06101be292c017804100ca00b2020c01d0276018406f8a4b005e25340658b7302fa014418a8953186a010403a80451379014606f8a4b005e25340308abd1a561a9c365801d0cc62dca017cb25005e037c525828f00a2007c0308d1717fe03cc24f4015802a03f200ec0c9187e3fb455e808101be292c592828f1e7630542fc8005003a01cc92c8215016a10f43d785270d86162435d84d123160bfa00ec015097e13143d7801f003a30d2039c0730176395424c4073a0064ad44a68287061209640398fed157a2c9406f8a4b003e0464811888c812b0cf41608b2500a22534070852f11190146064805101262dcc2e88311016617e462180a1001d014604a8c430bf201440594095982a025459285b701262dcc06f8a4b06360a3c05785ef0eba1d8c35c869306020d140bc80e2815f037c525828f01262dcc18d85b7098604b425187cd09a202e435386b905560aa48e88301015e00d40d28117023e12dc334843d02561cec2958c3e8173138c268809316e60c6c27e85b701be292c09687cd0d961d741a283430bda05e4052826502de050c33580b9191a030c0678bff0f3e319c51980ee817305e42688aa301be292c0498b730636130c25181171cd63fd40da91970622086a04ac093019a2dca049c5d109860c2c03bc60100e101d603a867521290196446894d00ee0194592801f098a032c17d811924321a94355817d0e22326c3328b7318a204f424b823b182a26f47c8808109e5019603b84fd111a25340658065164a0bec35286a70efa1b2c55e8d63092e02e203bc4fd111a25340658bff00ee174403284bd164a0bec68986a50d561a9c60a8c9b0cca1b2c5588d63022e2dcc6288c57012608ec4de4077911a007c5928bff129a032c3da403f851e) (ReplayFast.packedGroup 6 0x25fc00180830622005c0048029007a0e5c1ca91db0046001c448828509f60e8404585d1004204a404f40278002003400180df16e213e401389bb07c62c8a013c00d01be13e40008b7100462c8c4038c41004e007c27b849e804f00340008b7101be13e40028c331646201c62080290b9a1d1c35390af037e070c01184d10a0e1f2c3a886930e9e1a1c35c82c50a0208fc11c842b0686314436d831902361acc6098445004d008e000800d002e17343a88693093e0024016802316e230cc4dd80391115008e2a9800d002e127c0048023003e00042e687510d261d3c34387470d72001406f89630f12261c4da89b912fe204c2d7828f1eda14241a3821d09aa0172011cf57000e005c001803d072e17343a386b9099a037c00685d1089a3fd4060811700f602a43b58007002e000c22685d1099a00f41cb80c100f602a400680130006005c2268007007a0e5c2e884cd018201ec0548ff5022e000400685cd0e8e1ae406f8023226a154c27391c1059a0ac44df4023800200342e687510d261d1c35c86a701be2dc427c8c331376222c8578c5104624642003c03f0006005c01485c5007a0e5480285c30b5616542cc8593072e0b14002812d0002117400680a11bba17fc21c806900860414112857d1032218440d800704e608a406b847104de06ec0d18f111d2e008c34480350156228c09780d9008e44dc23c8aa302f243340258694808f00142e687450e16000400684d10a2205d48eb83c9020e0214222847e808700a42e1856c807f00a42e2849e807b005c001803d1e8e030c004800d008634cc009403d893e005c0018029000a133421c89a700be45b40a9814f0cbe49f4074913703ce0a842cb88b0805b00342e687470d4e037c01640038006005c2e8899900770024050849e8007007c00b85cd0002037c00689991f5a00244488753000615445b8804f1645000e2e68005001a000c5e9401b817a01ba000c0290036037c17a8001001a1baa016c013215e44d2012c497002d006e00d80288033037c0c081bd0031006e00b80311019005e01e800d003621043ba8169111e20c418d8016803700ec00d914f005a00f4023801b001a19c4012831109922bfc4b985cd0e8e1d4403f86931085009601e80df02d200942e6402d805a00ee00d8169001a00ea016c03d0036453c0168bf6807b1284023801d01be003401e803f10d1005e2d68047045e3ce43ac8c630c3a109c00b404f8e8e1a9c02d4047814e006a01ec00d01be3564821801b81be44d4117803d01be003400d804f13fe011c7d6404f8036037c00684f911ea0c240278315040e34f2027c01b007a013c92c802905ea1dca027c181045e037c00689ff008f00140238439002227aa023c00d01be27fc7d587510d261d3c343878d0b5a4114047806d1f8e359c86683210225006e0b4800d003500f606f800d007a010c14284631f59010e06f9134807b037c01e8053007f000417a8028807b037c00689eb02d2003400d80df001a27fc2d680df208a003418d875f0b9648e425788c31e721d1c3a884d109b6007c0c686b90d26130c87382650f1a28c408980f1046a01aa016c00d15fe19c483e8868804f48a40ea850703160532012c00d180219c451280251249000e3a28f350e8e1c4c0138002805701e489b402789be3ca42a09184804b072c57f4019801a3eb401591c305862c8a009c525164500462ff8024801b155401680190022004c00680270622002401e8b4b16822d1c7d587451e6a00fc6ee8b4309b2491c5a4403f8ba22d2400f84df248d00f60178042804f004c2a78011001a00b400c8b491caa037c57c801f052a17343a38713002200340188013004e288450c87bf116d00b600c80110026003406f809113ee22440138acc8033006400984ec804f004c0c0861f0b99006606a828f00260044006909f037a060444880130a2e0cf47d587510d261d1479a80130022003401e822f0a9e1f0c5ea8af91b8a3c14873802709c6005e05280548023104406f8011002e17343a381bd0a9e1a9c27c914f0031005e00881bd002615542e687470d4e285c8578af28023005c2e687470c9205a40098005005a007c8cd867100222fdc2aa8bd1095e2bca008c0170b9a1d1c3248005005a007c8cd867102d2037c006801303020c4435c86a70022155450b8bd1034e2bca016c00d0026060418880b701d9006685780ac802f001400685cd0e8e1924353872d0026037c00b81bd005a14dc6538018805b039485784a8803336e48ae40178c020a1c184818104ba0bd400e80e68027001406a85cd0e8e1ae4353800d002e153c00980491616002441e8b01071a36e2009c0130a9e005c06a82a7082217343a386a7001a23bc49982fb00624342009c54f002613042e880d5082217343a38751001a006401881690d2200b4602401981aa153c00b85cd0e8e1a9c585887305f5005e2a7801701aa17343a386a7001a00fc6f682fb003100fe061803f002e104400687df000a255c02b805912a100fe00b85cd0e8e192400290670026035435c86a7001a08bc01f80c30a9e011c02490af12521e040e0804f1caa2402023cb0100321e7c1c28db8807f005c2e6874701aa1a9c0068ded05f6153c00cc83d11dd005e2e687470c92001483380130982174406a82a70d4e1d441f6800d0032153c016803f0186)) (q (ReplayFast.packedGroup 5 0x3c0048b790bfa001c2e7819b000203241b8911280130004007914300022cb40048c39001a000405d801f0bf6037c27c800712aa0054601400d8002026c8894009801200040038955001e0cf427e8199030a2cb4562887104ae0d1408b81190d9e007c34381d0801300040038955001e0cf427e8199008a061419c80010b8617e416885f30f5e13442ad8001183616ec00785030e4a1b0404b9250800f00040078557138620cc88940038192000600b8003002206040028001001a0064496819f0012004c1cb80691c1e001c7a28e08800f00340018001003224b40cf8009002e00440c08d1f0996001c06f8313010d004e00b800300220604000819f01be1fc40028f4f076e41ec35140098006005c008818101be1fc41db80030022060400480010032067c006892d0b9a1d44349874f0d0e1d1c0028007042208343de87a908523d3c0618509002608fc4da40098006006400b80110302037c3f88029072e476c0fd849f0db600340018001003224b42e6874f0d0e001c019801b002e000c00881810052006424f85c50b9a1d1479a84cb2362353417784d1062a3efc004401b803e32a48a54019800600440c08017000e000406f8019020a1ad44154019802e000c0088181004a10e400284cb000e006453885710081006600c8017000600440c0839700d1006600b800301be001c00080188023001c0018001002e037c008820704120066033882a8023004401440138d4e19cc000800d000e000c06f82af117e27fc4b1808f0282090484a4011800e000c06f87310022037c003924905423dcc0268127093e171400d4011802e3d244cc8007805202640018019002e00a40768f830ab6000c01b800d0c42001c35a83ab102e004431184d100550046006800301be253c5938a4d241e223a004c0030002003414f4007800e005c0148003006e127a003c0170bba174c6ee4003800600241888083000e351c101825a800f000c0048007017a2092003c007002e00f411684690111002600b8029000600f41cb839523b6004c00480070b9a1d1c353881700220bec061802103ca3cbc013802300dd009e00b84cd0bae0492011c017000600f41ca852c80431e8c2b681048023000c21c800101be00344ff80111499004e00680128013009c2a980030b9a1d1c35c86a70002037c0068009004227fc02489868043002400280270046134400680070006005c01e8395072e00a42e687451e6a1d3432b87470d721a9c16280df1b8a00844b18789137e476c857828f1a66173c10e8035137216bc29390bb087a02c4037852d03420724341900f028e3c441d3853e804320cc0014009801a) (q (ReplayFast.packedGroup 4 0x5c00e8003000e001400c8009001a0c6c005800f0035002e00a801f000e00240028019001a0c6c001800b0cf2004424b8031002500560038009000a0064006831b0042006c06f84f90a5e009a009c0130029008600585d10076000a00bc5550001004e00980050032001c004925d004200ac012400b8006001400c8017002600b400d81850052007c00380090046130400688dd0ec21b2c36780110ce61a1c229800b03bd00b6014801f000a0064003800909860c44011800d1152221200bc029003e1744050800d110a001c004800500320c6c00d8029003e005c86782cb01a61c2408b8ab11f6e0042015c0070012001400c925d09a233cc006811704ad00a64428017001a0a3c68b8026801f02fc44240018002003a013c00100c1002e000800a804b000434640238002444a010c001212100760008be8803700044aa401980022de200bc001180500560008ac48027000461c40118002306a006c001165900260008c46800b0004002800912a900160008007188e0034008909118721804002801f000600bc53e809d1f2e300a004c001001a007c0088c3905ee13e40048b2c8023000400182f709f22cb4006801f003a255400880cb00c1004608c921905da3232006c0010ba2000c184860100e21304889400980021ee403040078002) (ReplayFast.packedGroup 0 0xc2a780008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32481 : (runProg 6 (evenMask 217) (s32481,get4 s32481 0) p32481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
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
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h79 h84 h93 h108 h116 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s32481 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4785 u76 76) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1008 84),(R Z5347 u115 115),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1954,(R Z5778 u114 114),Z1954,Z1954⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6719,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z292,(R (R Z4884 u76 76) u115 115),Z292,Z292⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5444 u100 100),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2213 u44 44),Z6020,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3472,(R Z7043 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z535,(R Z4987 u117 117),Z535,Z535⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5547 u93 93) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6256 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3707,Z7659,Z3707,Z3707⟩⟩,⟨⟨Z772,(R (R Z5231 u93 93) u117 117),Z772,Z772⟩,⟨(R u65 Z1703 65),(R Z5654 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2941 57),Z6484,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4105 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4809 u76 76) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,Z5372,Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z5819 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3339,Z6801,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z340 7),(R Z4925 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5476 u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z6080,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨Z3548,Z7203,Z3548,Z3548⟩⟩,⟨⟨(R Z623 u15 15),Z5011,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1562,(R (R (R Z5572 u93 93) u114 114) u115 115),Z1562,Z1562⟩,⟨Z2504,Z6316,Z2504,Z2504⟩,⟨Z3758,(R Z7762 u28 28),Z3758,Z3758⟩⟩,⟨⟨Z811,(R Z5273 u117 117),Z811,Z811⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5676 u100 100) u117 117),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2962 121),Z6532,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4832 u76 76) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u54 Z1092 54),(R Z5397 u114 114),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u57 Z2089 57),(R (R Z5859 u114 114) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3385,(R Z6847 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z436,(R Z4947 u115 115),Z436,Z436⟩,⟨Z1339,(R (R Z5499 u115 115) u117 117),Z1339,Z1339⟩,⟨(R u126 Z2382 126),Z6136,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3609,(R Z7413 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z680,(R Z5037 u115 115),Z680,Z680⟩,⟨(R (R Z1627 u28 28) u30 30),Z5599,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u54 Z2722 54),(R Z6364 u28 28),(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3840⟩,⟨⟨Z873,(R (R Z5303 u115 115) u117 117),Z873,Z873⟩,⟨Z1822,(R (R (R Z5698 u100 100) u115 115) u117 117),Z1822,Z1822⟩,⟨(R u121 Z3056 121),Z6582,(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R (R Z4497 u100 100) u117 117)⟩⟩,⟨⟨⟨Z163,(R (R Z4853 u76 76) u114 114),Z163,Z163⟩,⟨(R u7 Z1135 7),(R (R Z5425 u93 93) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5982,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3437,Z6898,Z3437,Z3437⟩⟩,⟨⟨Z483,(R (R Z4967 u93 93) u100 100),Z483,Z483⟩,⟨Z1384,(R (R Z5521 u93 93) u100 100),Z1384,Z1384⟩,⟨Z2415,Z6200,Z2415,Z2415⟩,⟨Z3645,Z7539,Z3645,Z3645⟩⟩,⟨⟨Z704,Z5198,Z704,Z704⟩,⟨Z1656,(R Z5628 u117 117),Z1656,Z1656⟩,⟨Z2838,Z6418,Z2838,Z2838⟩,Z3885⟩,⟨⟨(R Z940 u20 20),(R Z5327 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,(R (R Z5738 u114 114) u115 115),Z1897,Z1897⟩,⟨(R u126 Z3206 126),Z6644,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4739 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4791 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5352 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1965,(R Z5792 u117 117),Z1965,Z1965⟩,⟨Z3319,(R Z6754 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z4889 u76 76) u114 114) u115 115),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z5450 u100 100) u117 117),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u108 Z2220 108),Z6040,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3500,Z7084,Z3500,Z3500⟩⟩,⟨⟨Z548,(R Z4992 u100 100),Z548,Z548⟩,⟨(R u126 Z1541 126),(R (R Z5553 u93 93) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6272,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3715,(R Z7733 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z776,(R Z5243 u117 117),Z776,Z776⟩,⟨Z1723,(R (R Z5659 u100 100) u117 117),Z1723,Z1723⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6500,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4229 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4814 u76 76) u93 93) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5378 u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2030,(R Z5827 u114 114),Z2030,Z2030⟩,⟨Z3353,Z6813,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z344 7),(R Z4933 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5482 u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6100,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3566,(R Z7238 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z632,(R Z5017 u117 117),Z632,Z632⟩,⟨Z1571,(R (R (R Z5577 u93 93) u115 115) u117 117),Z1571,Z1571⟩,⟨(R u57 Z2522 57),Z6324,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3763⟩,⟨⟨(R u65 Z840 65),(R Z5279 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,(R (R Z5681 u100 100) u114 114),Z1770,Z1770⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6544 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4413 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4837 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R (R Z5404 u114 114) u117 117),Z1108,Z1108⟩,⟨(R u57 Z2102 57),Z5954,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3412,Z6884,Z3412,Z3412⟩⟩,⟨⟨Z450,(R Z4952 u93 93),Z450,Z450⟩,⟨Z1355,(R Z5508 u124 124),Z1355,Z1355⟩,⟨(R u126 Z2390 126),Z6160,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3614,(R Z7444 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z689,(R (R Z5042 u114 114) u115 115),Z689,Z689⟩,⟨Z1635,(R Z5604 u117 117),Z1635,Z1635⟩,⟨(R u54 Z2729 54),Z6374,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3860⟩,⟨⟨(R Z887 u20 20),(R Z5313 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5710,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6602,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4675 u114 114) u115 115)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R Z4862 u76 76) u114 114),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u7 Z1143 7),(R Z5430 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2164 108),(R Z5990 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3445,Z6906,Z3445,Z3445⟩⟩,⟨⟨(R Z487 u76 76),(R Z4972 u93 93),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1390,(R (R Z5525 u93 93) u100 100),Z1390,Z1390⟩,⟨(R Z2426 u15 15),Z6208,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3656,(R Z7578 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5207,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u1 Z1663 1),(R Z5634 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2843,Z6430,Z2843,Z2843⟩,(R Z3985 u76 76)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u115 115),(R Z5333 u93 93),(R (R (R Z969 u67 67) u87 87) u115 115),(R (R (R Z969 u67 67) u87 87) u115 115)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R Z5748 u117 117) u124 124),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨Z3231,Z6656,Z3231,Z3231⟩,(R (R Z4745 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4795 u76 76) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5359 u100 100) u117 117),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1975 u118 118),(R (R Z5802 u114 114) u115 115),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3323,Z6785,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4894 u76 76) u115 115) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1244 57),(R Z5460 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2224 108),Z6056,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3517,(R Z7118 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4996 u100 100) u114 114),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u126 Z1546 126),(R (R Z5560 u93 93) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 Z2487 108),Z6294,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3733,(R Z7741 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z5252 u100 100) u114 114),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1734,(R Z5665 u100 100),Z1734,Z1734⟩,⟨(R u121 Z2953 121),Z6508,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4319⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4820 u76 76) u93 93) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z5384 u114 114),Z1077,Z1077⟩,⟨Z2052,(R Z5837 u124 124),Z2052,Z2052⟩,⟨Z3372,Z6831,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z396 1),(R Z4938 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1317,Z5487,Z1317,Z1317⟩,⟨(R Z2321 u61 61),Z6110,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3574,Z7275,Z3574,Z3574⟩⟩,⟨⟨Z654,(R Z5023 u114 114),Z654,Z654⟩,⟨(R Z1579 u15 15),(R (R Z5586 u93 93) u124 124),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u54 Z2567 54),Z6338,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3789⟩,⟨⟨(R u65 Z849 65),(R Z5288 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R (R Z5687 u100 100) u114 114),Z1788,Z1788⟩,⟨(R u57 Z3021 57),(R Z6560 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4841 u76 76) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1116,(R (R Z5413 u117 117) u124 124),Z1116,Z1116⟩,⟨(R u121 Z2119 121),Z5964,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3422,Z6888,Z3422,Z3422⟩⟩,⟨⟨Z457,Z4958,Z457,Z457⟩,⟨(R Z1363 u28 28),(R Z5512 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,Z6176,Z2401,Z2401⟩,⟨Z3619,(R Z7448 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z693,(R (R Z5047 u115 115) u117 117),Z693,Z693⟩,⟨Z1642,(R Z5611 u114 114),Z1642,Z1642⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6392,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z3864⟩,⟨⟨(R u84 Z901 84),Z5317,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1876,Z5716,Z1876,Z1876⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6620,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4689 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4867 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),Z5435,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2177 108),Z6000,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3451,(R Z6961 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4977 u93 93) u124 124),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1421,(R (R Z5531 u93 93) u100 100),Z1421,Z1421⟩,⟨(R u79 Z2431 79),Z6222,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3665,(R Z7591 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5218 u117 117),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u1 Z1678 1),(R (R Z5639 u114 114) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6448,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4021 u76 76)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5338 u93 93) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1928,(R Z5766 u124 124),Z1928,Z1928⟩,⟨Z3258,Z6672,Z3258,Z3258⟩,(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4800 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,Z5364,Z1027,Z1027⟩,⟨(R u7 Z1986 7),(R (R Z5807 u115 115) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3327,Z6795,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4903 u76 76) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1254 57),(R Z5467 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z6068,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨Z3525,(R Z7132 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z609,Z5004,Z609,Z609⟩,⟨Z1555,(R (R Z5566 u93 93) u114 114),Z1555,Z1555⟩,⟨(R u108 Z2497 108),Z6306,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3753,(R Z7751 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R u79 Z788 79),(R Z5262 u114 114),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5671 u100 100),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2957 121),Z6516,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4825 u76 76) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u54 Z1083 54),(R Z5392 u115 115),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u120 Z2070 120),(R (R Z5848 u117 117) u124 124),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3378,(R Z6840 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z418 65),Z4942,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,(R (R Z5494 u114 114) u115 115),Z1328,Z1328⟩,⟨Z2345,Z6124,Z2345,Z2345⟩,⟨Z3591,(R Z7322 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5032 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u79 Z1598 79),(R (R Z5592 u100 100) u114 114),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2632,Z6352,Z2632,Z2632⟩,Z3833⟩,⟨⟨(R u65 Z856 65),(R (R Z5298 u114 114) u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z5693 u100 100) u114 114) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨(R u57 Z3031 57),Z6572,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4477 u100 100)⟩⟩,⟨⟨⟨Z152,(R (R Z4848 u76 76) u100 100),Z152,Z152⟩,⟨(R Z1126 u118 118),(R Z5420 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2126 121),Z5974,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3428,Z6893,Z3428,Z3428⟩⟩,⟨⟨Z462,(R Z4962 u117 117),Z462,Z462⟩,⟨Z1373,(R (R Z5516 u93 93) u115 115),Z1373,Z1373⟩,⟨Z2407,Z6190,Z2407,Z2407⟩,⟨Z3635,(R Z7491 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z700,(R Z5056 u124 124),Z700,Z700⟩,⟨Z1652,(R Z5619 u114 114),Z1652,Z1652⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6408,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z3880⟩,⟨⟨(R Z915 u114 114),(R Z5321 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1888,(R Z5728 u117 117),Z1888,Z1888⟩,⟨(R u126 Z3200 126),Z6632,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4735 u76 76)⟩⟩,⟨⟨⟨Z269,(R (R Z4879 u76 76) u117 117),Z269,Z269⟩,⟨(R Z1203 u20 20),(R Z5439 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2202,Z6008,Z2202,Z2202⟩,⟨Z3458,(R Z6993 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z514 u15 15),Z4981,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R Z5538 u93 93) u117 117),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u79 Z2446 79),Z6240,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3689,Z7605,Z3689,Z3689⟩⟩,⟨⟨Z758,(R Z5224 u93 93),Z758,Z758⟩,⟨(R u65 Z1695 65),(R (R Z5648 u117 117) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6464,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R Z4043 u76 76) u124 124)⟩,⟨⟨(R u84 Z1004 84),Z5342,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u54 Z1936 54),Z5773,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6706,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩,(R (R Z4778 u76 76) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4786 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5348 u117 117),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1957,(R (R Z5784 u117 117) u124 124),Z1957,Z1957⟩,⟨(R u126 Z3306 126),Z6720,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z293,(R (R Z4885 u76 76) u117 117),Z293,Z293⟩,⟨(R u84 Z1219 84),(R Z5446 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2214 u44 44),Z6026,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3488,(R Z7058 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z538 79),(R Z4989 u124 124),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5549 u93 93) u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6260,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3708,Z7705,Z3708,Z3708⟩⟩,⟨⟨Z773,(R Z5234 u93 93),Z773,Z773⟩,⟨(R u65 Z1704 65),(R Z5655 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2945 57),Z6492,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4197 u93 93)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4811 u76 76) u124 124),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1047,Z5374,Z1047,Z1047⟩,⟨(R u7 Z1995 7),(R Z5821 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3341,(R Z6808 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z341 7),Z4928,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z5477 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z6082,Z2295,Z2295⟩,⟨Z3550,Z7204,Z3550,Z3550⟩⟩,⟨⟨(R Z625 u15 15),Z5013,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1564,(R (R (R Z5573 u93 93) u114 114) u117 117),Z1564,Z1564⟩,⟨(R u57 Z2509 57),Z6318,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3759,Z7769,Z3759,Z3759⟩⟩,⟨⟨(R u1 Z814 1),Z5276,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R (R Z5678 u100 100) u124 124),Z1765,Z1765⟩,⟨(R u121 Z2963 121),(R Z6536 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4399 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4833 u76 76) u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u54 Z1095 54),(R Z5399 u117 117),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u57 Z2095 57),(R (R Z5862 u114 114) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3386,Z6848,Z3386,Z3386⟩⟩,⟨⟨Z440,(R Z4948 u117 117),Z440,Z440⟩,⟨Z1340,(R Z5502 u115 115),Z1340,Z1340⟩,⟨(R u126 Z2384 126),Z6138,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3610,(R Z7434 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z683,(R Z5038 u117 117),Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5601,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2723 54),Z6368,(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z3854⟩,⟨⟨Z881,(R (R Z5308 u117 117) u124 124),Z881,Z881⟩,⟨Z1825,(R (R (R Z5703 u100 100) u117 117) u124 124),Z1825,Z1825⟩,⟨(R u121 Z3057 121),Z6584,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4537 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4855 u76 76) u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1137 7),(R (R Z5426 u93 93) u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5984,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3439,Z6900,Z3439,Z3439⟩⟩,⟨⟨Z484,(R Z4968 u93 93),Z484,Z484⟩,⟨Z1385,(R (R Z5522 u93 93) u100 100),Z1385,Z1385⟩,⟨Z2418,Z6202,Z2418,Z2418⟩,⟨Z3647,Z7541,Z3647,Z3647⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5202 u114 114),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1657,(R Z5630 u124 124),Z1657,Z1657⟩,⟨Z2839,Z6420,Z2839,Z2839⟩,Z3886⟩,⟨⟨(R Z942 u20 20),(R (R Z5328 u93 93) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1902,(R (R Z5739 u114 114) u117 117),Z1902,Z1902⟩,⟨(R u126 Z3209 126),Z6650,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4741 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4792 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1013 84),(R Z5354 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1971 u118 118),(R Z5794 u124 124),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3320,(R Z6769 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z4890 u76 76) u114 114) u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1235,(R (R Z5452 u100 100) u124 124),Z1235,Z1235⟩,⟨(R u108 Z2221 108),Z6044,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3501,(R Z7097 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z551,(R Z4993 u100 100),Z551,Z551⟩,⟨(R u126 Z1542 126),(R (R Z5555 u93 93) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2481 108),Z6276,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3716,(R Z7734 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z777,Z5246,Z777,Z777⟩,⟨Z1724,(R (R Z5661 u100 100) u124 124),Z1724,Z1724⟩,⟨(R u121 Z2949 121),Z6502,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4249⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4816 u76 76) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5380 u124 124),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2035,(R Z5831 u115 115),Z2035,Z2035⟩,⟨Z3355,Z6818,Z3355,Z3355⟩⟩,⟨⟨Z387,(R Z4935 u124 124),Z387,Z387⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5483 u115 115),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6102,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3569,(R Z7248 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5019 u124 124),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R Z1574 u15 15),(R (R Z5580 u93 93) u115 115),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u57 Z2524 57),Z6328,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3764⟩,⟨⟨(R u65 Z843 65),(R Z5281 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,(R (R Z5683 u100 100) u117 117),Z1771,Z1771⟩,⟨Z3018,(R Z6548 u28 28),Z3018,Z3018⟩,(R (R Z4415 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4838 u76 76) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1110,(R (R Z5406 u114 114) u124 124),Z1110,Z1110⟩,⟨(R u121 Z2112 121),Z5956,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3413,Z6885,Z3413,Z3413⟩⟩,⟨⟨Z452,Z4953,Z452,Z452⟩,⟨Z1358,(R (R Z5509 u93 93) u100 100),Z1358,Z1358⟩,⟨(R u126 Z2391 126),Z6168,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3615,(R Z7445 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z690,(R (R Z5043 u114 114) u117 117),Z690,Z690⟩,⟨Z1637,Z5607,Z1637,Z1637⟩,⟨Z2732,Z6376,Z2732,Z2732⟩,Z3861⟩,⟨⟨(R u84 Z891 84),Z5314,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5711 u114 114),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6606,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4677 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4863 u76 76) u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5431 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2166 108),(R Z5992 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3446,Z6920,Z3446,Z3446⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4973 u93 93) u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1391,(R (R (R Z5526 u93 93) u100 100) u114 114),Z1391,Z1391⟩,⟨(R Z2427 u15 15),Z6212,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3658,(R Z7588 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5208 u93 93),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u1 Z1666 1),(R Z5636 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2848 u56 56),Z6432,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z3997 u76 76)⟩,⟨⟨(R u84 Z997 84),(R (R Z5334 u93 93) u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5749 u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6662,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R Z4746 u76 76) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4797 u76 76) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1017 84),(R (R Z5361 u100 100) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1976 u118 118),(R (R Z5803 u114 114) u117 117),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3324,Z6786,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z313 7),(R (R (R Z4896 u76 76) u115 115) u124 124),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u57 Z1245 57),(R Z5462 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2225 108),Z6060,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3519,(R Z7128 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4998 u100 100) u117 117),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1547 u93 93),(R (R Z5562 u93 93) u117 117),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u108 Z2491 108),Z6296,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3735,(R Z7742 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R Z782 u15 15),(R (R Z5254 u100 100) u117 117),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1736,(R (R Z5666 u100 100) u114 114),Z1736,Z1736⟩,⟨(R u121 Z2954 121),Z6510,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4345 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4821 u76 76) u93 93) u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,(R Z5386 u117 117),Z1079,Z1079⟩,⟨(R Z2053 u56 56),(R (R Z5839 u114 114) u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3373,Z6832,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z398 1),Z4939,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1320,(R Z5488 u114 114),Z1320,Z1320⟩,⟨Z2336,Z6112,Z2336,Z2336⟩,⟨Z3575,Z7280,Z3575,Z3575⟩⟩,⟨⟨Z657,(R Z5025 u117 117),Z657,Z657⟩,⟨(R u79 Z1585 79),(R Z5589 u100 100),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2570,Z6340,Z2570,Z2570⟩,Z3823⟩,⟨⟨(R u65 Z851 65),(R Z5290 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,(R (R Z5689 u100 100) u117 117),Z1791,Z1791⟩,⟨(R u57 Z3022 57),(R Z6566 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R Z5414 u117 117),Z1119,Z1119⟩,⟨(R u121 Z2121 121),Z5968,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3424,Z6890,Z3424,Z3424⟩⟩,⟨⟨Z459,Z4959,Z459,Z459⟩,⟨(R Z1364 u28 28),(R Z5513 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2402,Z6180,Z2402,Z2402⟩,⟨Z3620,Z7461,Z3620,Z3620⟩⟩,⟨⟨Z695,(R Z5050 u115 115),Z695,Z695⟩,⟨Z1646,(R Z5613 u117 117),Z1646,Z1646⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6400,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z3866⟩,⟨⟨(R u84 Z902 84),Z5318,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1879,(R Z5719 u114 114),Z1879,Z1879⟩,⟨(R u126 Z3195 126),Z6626,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4691 u114 114)⟩⟩,⟨⟨⟨Z247,(R (R Z4872 u76 76) u117 117),Z247,Z247⟩,⟨Z1182,Z5436,Z1182,Z1182⟩,⟨Z2187,Z6002,Z2187,Z2187⟩,⟨Z3452,Z6965,Z3452,Z3452⟩⟩,⟨⟨Z493,(R Z4978 u93 93),Z493,Z493⟩,⟨(R u84 Z1422 84),(R Z5532 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2433,Z6224,Z2433,Z2433⟩,⟨Z3666,(R Z7592 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5221,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1689 65),(R (R Z5641 u114 114) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2913 120),Z6452,(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R Z4023 u76 76)⟩,⟨⟨(R u84 Z1001 84),(R Z5339 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u54 Z1930 54),Z5767,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z3259,Z6678,Z3259,Z3259⟩,(R Z4771 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4801 u76 76) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,Z5365,Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R (R Z5812 u117 117) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3328,(R Z6796 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z337 7),Z4921,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1265 121),(R Z5469 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6072,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3545,(R Z7134 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z618,(R Z5006 u114 114),Z618,Z618⟩,⟨Z1557,(R (R Z5568 u93 93) u117 117),Z1557,Z1557⟩,⟨(R u108 Z2498 108),Z6308,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3754,(R Z7753 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u79 Z794 79),(R Z5264 u117 117),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1760 u100 100),(R Z5672 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2959 121),Z6522,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4367⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4826 u76 76) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u54 Z1086 54),(R Z5393 u117 117),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5852 u124 124),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z3380,(R Z6841 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z421 65),Z4944,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,(R (R Z5495 u114 114) u117 117),Z1336,Z1336⟩,⟨Z2346,Z6128,Z2346,Z2346⟩,⟨Z3593,(R Z7355 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5034 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1601 u87 87) u93 93),(R (R Z5594 u100 100) u117 117),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R Z2634 u52 52),Z6356,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3835⟩,⟨⟨Z859,(R (R Z5299 u114 114) u117 117),Z859,Z859⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u115 115),(R (R (R Z5694 u100 100) u114 114) u117 117),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u115 115),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u115 115)⟩,⟨(R u57 Z3032 57),Z6574,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4479 u100 100)⟩⟩,⟨⟨⟨Z156,(R Z4849 u76 76),Z156,Z156⟩,⟨(R Z1127 u118 118),(R Z5421 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2128 121),Z5976,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3430,Z6894,Z3430,Z3430⟩⟩,⟨⟨Z463,(R Z4964 u124 124),Z463,Z463⟩,⟨Z1375,(R (R Z5517 u93 93) u117 117),Z1375,Z1375⟩,⟨Z2409,Z6192,Z2409,Z2409⟩,⟨Z3641,(R Z7502 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z701,(R Z5194 u93 93),Z701,Z701⟩,⟨Z1653,(R Z5620 u115 115),Z1653,Z1653⟩,⟨Z2825,(R Z6410 u28 28),Z2825,Z2825⟩,Z3881⟩,⟨⟨Z917,(R Z5322 u115 115),Z917,Z917⟩,⟨Z1893,(R Z5730 u124 124),Z1893,Z1893⟩,⟨(R u126 Z3202 126),Z6634,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4736 u76 76)⟩⟩,⟨⟨⟨Z270,(R (R Z4881 u76 76) u124 124),Z270,Z270⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5441 u124 124),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2207,Z6010,Z2207,Z2207⟩,⟨Z3469,(R Z6994 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z515 u15 15),Z4983,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1458,(R (R Z5540 u93 93) u124 124),Z1458,Z1458⟩,⟨(R Z2448 u103 103),Z6244,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3690,Z7607,Z3690,Z3690⟩⟩,⟨⟨Z769,(R Z5225 u93 93),Z769,Z769⟩,⟨(R u65 Z1698 65),(R Z5649 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2924 120),Z6468,(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z4053⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5344,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1937,(R (R Z5774 u114 114) u115 115),Z1937,Z1937⟩,⟨(R u126 Z3293 126),Z6708,(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R (R Z4780 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4787 u76 76) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1010 84),(R Z5350 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1961,(R Z5785 u117 117),Z1961,Z1961⟩,⟨Z3317,(R Z6721 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4887 u76 76) u124 124),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5447 u100 100),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u108 Z2216 108),Z6028,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3491,(R Z7072 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4990,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5550 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6264,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3710,Z7707,Z3710,Z3710⟩⟩,⟨⟨Z774,Z5239,Z774,Z774⟩,⟨Z1712,(R Z5656 u100 100),Z1712,Z1712⟩,⟨(R u57 Z2946 57),(R Z6494 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4213⟩⟩,⟨⟨⟨Z35,(R Z4812 u76 76),Z35,Z35⟩,⟨Z1049,(R Z5376 u114 114),Z1049,Z1049⟩,⟨(R u7 Z1996 7),(R (R Z5824 u114 114) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3351,Z6810,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z342 7),Z4929,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1282 u93 93),Z5480,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2308,Z6090,Z2308,Z2308⟩,⟨Z3563,(R Z7217 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z626 79),(R Z5015 u114 114),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1566,(R (R (R Z5575 u93 93) u114 114) u124 124),Z1566,Z1566⟩,⟨(R u57 Z2512 57),Z6320,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3760,Z7771,Z3760,Z3760⟩⟩,⟨⟨(R u1 Z817 1),Z5277,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1767,(R Z5679 u100 100),Z1767,Z1767⟩,⟨(R u121 Z2964 121),(R Z6538 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4834 u76 76) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z5402,Z1103,Z1103⟩,⟨(R u57 Z2097 57),(R (R (R Z5864 u115 115) u117 117) u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3388,Z6849,Z3388,Z3388⟩⟩,⟨⟨Z443,(R Z4950 u124 124),Z443,Z443⟩,⟨Z1341,(R (R Z5504 u117 117) u124 124),Z1341,Z1341⟩,⟨(R u126 Z2386 126),Z6142,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3611,Z7436,Z3611,Z3611⟩⟩,⟨⟨Z684,(R Z5040 u124 124),Z684,Z684⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5602 u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2725 54),Z6370,(R u54 Z2725 54),(R u54 Z2725 54)⟩,Z3858⟩,⟨⟨Z882,(R Z5309 u117 117),Z882,Z882⟩,⟨Z1831,(R (R Z5704 u100 100) u117 117),Z1831,Z1831⟩,⟨(R u121 Z3060 121),Z6592,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4565 u114 114)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4857 u76 76) u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1139 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5986,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3441,Z6903,Z3441,Z3441⟩⟩,⟨⟨Z485,(R Z4969 u93 93),Z485,Z485⟩,⟨Z1388,(R (R Z5523 u93 93) u100 100),Z1388,Z1388⟩,⟨(R Z2423 u15 15),Z6204,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3649,Z7547,Z3649,Z3649⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5204 u117 117),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1658,Z5631,Z1658,Z1658⟩,⟨Z2840,Z6424,Z2840,Z2840⟩,(R Z3973 u76 76)⟩,⟨⟨Z943,(R Z5330 u93 93),Z943,Z943⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R Z5741 u114 114) u124 124),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6652,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,(R Z4743 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4793 u76 76) u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5356 u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1973 u118 118),Z5795,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3321,Z6782,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4892 u76 76) u114 114) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),(R Z5453 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2222 108),Z6048,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3503,Z7107,Z3503,Z3503⟩⟩,⟨⟨Z557,(R Z4994 u100 100),Z557,Z557⟩,⟨(R u126 Z1544 126),(R Z5558 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2485 108),Z6284,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3719,(R Z7736 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z778,(R Z5249 u100 100),Z778,Z778⟩,⟨Z1726,(R Z5662 u100 100),Z1726,Z1726⟩,⟨(R u121 Z2950 121),Z6504,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4289 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4818 u76 76) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5381,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2041,(R (R Z5833 u117 117) u124 124),Z2041,Z2041⟩,⟨Z3357,(R Z6819 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z389 1),Z4936,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5484 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6104,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3570,(R Z7254 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z652,Z5020,Z652,Z652⟩,⟨(R Z1577 u15 15),(R (R (R Z5582 u93 93) u117 117) u124 124),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z6330,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,Z3776⟩,⟨⟨(R u65 Z845 65),Z5284,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R (R Z5685 u100 100) u124 124),Z1773,Z1773⟩,⟨(R u57 Z3019 57),(R Z6550 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4437⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4839 u76 76) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1113,(R Z5407 u114 114),Z1113,Z1113⟩,⟨(R u121 Z2115 121),Z5960,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3415,Z6886,Z3415,Z3415⟩⟩,⟨⟨Z453,(R Z4954 u100 100),Z453,Z453⟩,⟨Z1360,(R Z5510 u93 93),Z1360,Z1360⟩,⟨(R u126 Z2393 126),Z6172,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3616,(R Z7446 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z691,(R (R Z5045 u114 114) u124 124),Z691,Z691⟩,⟨Z1638,Z5609,Z1638,Z1638⟩,⟨Z2735,Z6380,Z2735,Z2735⟩,Z3862⟩,⟨⟨(R u84 Z892 84),(R Z5315 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1871,(R Z5713 u117 117),Z1871,Z1871⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6610,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R (R Z4685 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4864 u76 76) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z5432,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2173 108),Z5996,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3447,(R Z6922 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4974 u93 93) u115 115),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1392,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1392,Z1392⟩,⟨Z2428,Z6214,Z2428,Z2428⟩,⟨Z3661,(R Z7589 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5210 u100 100),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u1 Z1672 1),Z5637,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u115 115) u117 117),Z6440,(R (R (R (R Z2877 u87 87) u103 103) u115 115) u117 117),(R (R (R (R Z2877 u87 87) u103 103) u115 115) u117 117)⟩,(R (R Z4003 u76 76) u100 100)⟩,⟨⟨(R u84 Z998 84),(R (R Z5335 u93 93) u115 115),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1924,(R Z5759 u124 124),Z1924,Z1924⟩,⟨(R (R Z3233 u61 61) u64 64),Z6664,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4747 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4798 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5362 u100 100),Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R (R Z5805 u114 114) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3325,Z6788,Z3325,Z3325⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R (R Z4899 u76 76) u117 117) u124 124),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u57 Z1248 57),Z5463,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2241,(R Z6062 u28 28),Z2241,Z2241⟩,⟨Z3521,(R Z7129 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5000 u100 100) u124 124),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1553,(R (R Z5564 u93 93) u124 124),Z1553,Z1553⟩,⟨(R u108 Z2493 108),Z6300,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3737,(R Z7743 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z783 u15 15),(R (R Z5256 u100 100) u124 124),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1743,(R (R Z5668 u100 100) u117 117),Z1743,Z1743⟩,⟨(R u121 Z2955 121),Z6512,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4347 u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u54 Z1080 54),Z5390,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z2054 u56 56),(R (R Z5841 u114 114) u124 124),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3375,Z6834,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z404 1),(R Z4940 u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1322,(R Z5490 u117 117),Z1322,Z1322⟩,⟨Z2342,Z6116,Z2342,Z2342⟩,⟨Z3579,(R Z7297 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z663,(R Z5030 u114 114),Z663,Z663⟩,⟨Z1586,(R Z5590 u100 100),Z1586,Z1586⟩,⟨(R u54 Z2579 54),Z6346,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3824⟩,⟨⟨(R u65 Z853 65),(R Z5292 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R Z5691 u100 100) u124 124),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u57 Z3029 57),(R Z6568 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4461 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5418 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2123 121),Z5970,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3425,(R Z6891 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z460,(R Z4960 u114 114),Z460,Z460⟩,⟨(R Z1365 u28 28),(R Z5514 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2403,Z6184,Z2403,Z2403⟩,⟨Z3632,Z7463,Z3632,Z3632⟩⟩,⟨⟨Z696,(R (R Z5052 u117 117) u124 124),Z696,Z696⟩,⟨Z1649,(R Z5615 u124 124),Z1649,Z1649⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6404,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z3868⟩,⟨⟨(R u84 Z904 84),Z5319,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1882,(R Z5721 u117 117),Z1882,Z1882⟩,⟨(R u126 Z3198 126),Z6628,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4695 u115 115) u117 117)⟩⟩,⟨⟨⟨Z265,(R Z4876 u76 76),Z265,Z265⟩,⟨Z1184,(R Z5437 u114 114),Z1184,Z1184⟩,⟨Z2189,Z6004,Z2189,Z2189⟩,⟨Z3454,(R Z6972 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z496,(R Z4979 u100 100),Z496,Z496⟩,⟨(R u84 Z1425 84),(R Z5534 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u79 Z2437 79),Z6232,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3668,(R Z7594 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5222 u93 93),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1692 65),(R Z5642 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2914 120),(R Z6456 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R (R Z4025 u76 76) u114 114)⟩,⟨⟨(R u84 Z1002 84),(R Z5340 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1931,(R Z5768 u114 114),Z1931,Z1931⟩,⟨Z3260,Z6680,Z3260,Z3260⟩,(R (R Z4772 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4806 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R Z5367 u114 114),Z1038,Z1038⟩,⟨(R u7 Z1990 7),(R Z5817 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3333,Z6798,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z338 7),(R Z4923 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),Z5472,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z6074,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨Z3546,Z7173,Z3546,Z3546⟩⟩,⟨⟨(R Z620 u15 15),(R Z5008 u117 117),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1558,(R (R Z5570 u93 93) u124 124),Z1558,Z1558⟩,⟨(R u108 Z2499 108),(R Z6310 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3756,(R Z7754 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z800,(R Z5266 u124 124),Z800,Z800⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5674 u100 100) u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2960 121),Z6524,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4828 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R Z5395 u124 124),Z1088,Z1088⟩,⟨Z2083,(R (R (R Z5855 u114 114) u115 115) u124 124),Z2083,Z2083⟩,⟨Z3382,(R Z6843 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z422 65),Z4945,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,(R (R Z5497 u114 114) u124 124),Z1337,Z1337⟩,⟨(R u126 Z2377 126),(R Z6130 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3596,(R Z7356 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5035,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1606,(R (R Z5596 u100 100) u124 124),Z1606,Z1606⟩,⟨(R Z2635 u52 52),Z6360,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3837⟩,⟨⟨Z864,(R (R Z5301 u114 114) u124 124),Z864,Z864⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z5696 u100 100) u114 114) u124 124),(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,⟨(R u57 Z3033 57),Z6576,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4489 u100 100) u114 114)⟩⟩,⟨⟨⟨Z159,(R Z4850 u76 76),Z159,Z159⟩,⟨(R Z1128 u118 118),(R Z5422 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2136,Z5978,Z2136,Z2136⟩,⟨Z3433,Z6895,Z3433,Z3433⟩⟩,⟨⟨Z472,Z4965,Z472,Z472⟩,⟨Z1378,(R (R Z5519 u93 93) u124 124),Z1378,Z1378⟩,⟨Z2412,(R Z6194 u28 28),Z2412,Z2412⟩,⟨Z3642,(R Z7524 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z702,Z5195,Z702,Z702⟩,⟨Z1654,(R Z5621 u117 117),Z1654,Z1654⟩,⟨Z2836,(R Z6412 u28 28),Z2836,Z2836⟩,Z3882⟩,⟨⟨Z935,(R Z5323 u117 117),Z935,Z935⟩,⟨Z1894,(R Z5732 u114 114),Z1894,Z1894⟩,⟨(R u126 Z3203 126),Z6636,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4737 u76 76) u93 93)⟩⟩,⟨⟨⟨Z290,(R Z4882 u76 76),Z290,Z290⟩,⟨(R (R Z1205 u20 20) u56 56),Z5442,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2210 u44 44),Z6012,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3470,(R Z6995 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z518 u15 15),Z4984,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1461,(R Z5543 u93 93),Z1461,Z1461⟩,⟨Z2454,Z6248,Z2454,Z2454⟩,⟨Z3691,Z7613,Z3691,Z3691⟩⟩,⟨⟨Z770,(R Z5227 u93 93),Z770,Z770⟩,⟨(R u65 Z1700 65),(R Z5652 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6472,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,Z4081⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5345,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u54 Z1940 54),(R (R Z5775 u114 114) u117 117),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u126 Z3294 126),Z6713,(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R (R Z4782 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4789 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5351,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1963,(R Z5791 u115 115),Z1963,Z1963⟩,⟨Z3318,(R Z6738 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4888 u76 76),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u120 Z1223 120),(R (R Z5448 u100 100) u114 114),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 Z2219 108),Z6036,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3498,Z7083,Z3498,Z3498⟩⟩,⟨⟨Z547,(R Z4991 u100 100),Z547,Z547⟩,⟨(R u126 Z1539 126),(R Z5551 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6268,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3713,Z7713,Z3713,Z3713⟩⟩,⟨⟨Z775,(R Z5241 u114 114),Z775,Z775⟩,⟨Z1714,(R (R Z5657 u100 100) u114 114),Z1714,Z1714⟩,⟨(R u57 Z2947 57),(R Z6496 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4221⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4813 u76 76) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5377 u115 115),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1997 7),(R (R Z5826 u114 114) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3352,Z6811,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z343 7),(R Z4931 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1288,Z5481,Z1288,Z1288⟩,⟨Z2310,Z6092,Z2310,Z2310⟩,⟨Z3564,Z7227,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z629 79),(R Z5016 u115 115),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1568,(R (R Z5576 u93 93) u114 114),Z1568,Z1568⟩,⟨(R u57 Z2518 57),Z6322,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3762,Z7777,Z3762,Z3762⟩⟩,⟨⟨(R u1 Z823 1),Z5278,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1768,(R Z5680 u100 100),Z1768,Z1768⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6542 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4836 u76 76) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R (R Z5403 u114 114) u115 115),Z1105,Z1105⟩,⟨(R u57 Z2100 57),(R (R Z5871 u117 117) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3390,Z6851,Z3390,Z3390⟩⟩,⟨⟨Z446,Z4951,Z446,Z446⟩,⟨Z1353,(R Z5505 u117 117),Z1353,Z1353⟩,⟨(R u126 Z2388 126),Z6150,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3613,Z7437,Z3613,Z3613⟩⟩,⟨⟨Z686,Z5041,Z686,Z686⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5603 u115 115),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2726 54),Z6372,(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z3859⟩,⟨⟨Z884,(R Z5312 u124 124),Z884,Z884⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5707 u100 100) u124 124),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6600,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,Z4595⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4860 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1141 7),(R (R Z5429 u93 93) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5988,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3443,Z6905,Z3443,Z3443⟩⟩,⟨⟨Z486,(R Z4971 u93 93),Z486,Z486⟩,⟨Z1389,(R (R Z5524 u93 93) u100 100),Z1389,Z1389⟩,⟨(R Z2425 u15 15),Z6206,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3651,(R Z7568 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5206 u124 124),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1659,(R Z5632 u114 114),Z1659,Z1659⟩,⟨Z2842,Z6428,Z2842,Z2842⟩,(R Z3975 u76 76)⟩,⟨⟨(R u84 Z945 84),(R Z5332 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5742 u114 114),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨Z3211,Z6654,Z3211,Z3211⟩,(R Z4744 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4794 u76 76) u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5357 u100 100) u114 114),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1974 u118 118),(R Z5796 u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3322,(R Z6783 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4893 u76 76) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),(R Z5458 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2223 108),Z6052,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3505,(R Z7108 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4995 u100 100),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u126 Z1545 126),(R Z5559 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 Z2486 108),Z6292,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3722,(R Z7738 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R Z779 u15 15),(R Z5250 u100 100),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1729,(R Z5664 u100 100),Z1729,Z1729⟩,⟨(R u121 Z2952 121),Z6506,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4819 u76 76) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,Z5382,Z1076,Z1076⟩,⟨Z2048,(R Z5834 u117 117),Z2048,Z2048⟩,⟨Z3359,(R Z6829 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z392 1),Z4937,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5486 u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6108,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3572,Z7272,Z3572,Z3572⟩⟩,⟨⟨Z653,Z5021,Z653,Z653⟩,⟨(R Z1578 u15 15),(R (R Z5583 u93 93) u117 117),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u54 Z2566 54),Z6332,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3787⟩,⟨⟨(R u65 Z847 65),(R Z5286 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,(R Z5686 u100 100),Z1787,Z1787⟩,⟨(R u57 Z3020 57),(R Z6558 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4840 u76 76) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R (R Z5408 u115 115) u117 117),Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z5962,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3417,Z6887,Z3417,Z3417⟩⟩,⟨⟨Z456,Z4956,Z456,Z456⟩,⟨Z1361,(R Z5511 u93 93),Z1361,Z1361⟩,⟨(R u126 Z2394 126),Z6174,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3618,(R Z7447 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z692,(R Z5046 u114 114),Z692,Z692⟩,⟨Z1640,Z5610,Z1640,Z1640⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6382,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z3863⟩,⟨⟨Z895,Z5316,Z895,Z895⟩,⟨Z1873,(R Z5715 u124 124),Z1873,Z1873⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6618,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z4687 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4866 u76 76) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z5433,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2175 108),Z5998,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3449,(R Z6936 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4975 u93 93) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1393,(R (R (R Z5530 u93 93) u100 100) u124 124),Z1393,Z1393⟩,⟨Z2430,Z6216,Z2430,Z2430⟩,⟨Z3663,(R Z7590 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5216 u114 114),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u1 Z1677 1),(R (R Z5638 u114 114) u115 115),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6446,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4017 u76 76)⟩,⟨⟨(R u84 Z999 84),(R (R Z5336 u93 93) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1925,(R Z5762 u114 114),Z1925,Z1925⟩,⟨(R (R Z3234 u61 61) u64 64),Z6670,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4749 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4799 u76 76) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,Z5363,Z1025,Z1025⟩,⟨(R u7 Z1984 7),(R Z5806 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3326,Z6794,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4900 u76 76) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1253 57),Z5466,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2269 108),(R Z6064 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3524,(R Z7130 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z599,(R Z5001 u100 100),Z599,Z599⟩,⟨Z1554,(R Z5565 u93 93),Z1554,Z1554⟩,⟨Z2495,Z6304,Z2495,Z2495⟩,⟨Z3752,(R Z7749 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R u79 Z787 79),(R Z5257 u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1756,(R (R Z5670 u100 100) u124 124),Z1756,Z1756⟩,⟨(R u121 Z2956 121),Z6514,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4353 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4824 u76 76) u93 93) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,(R Z5391 u114 114),Z1082,Z1082⟩,⟨(R Z2055 u56 56),(R Z5842 u114 114),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3376,(R Z6839 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z415 65),Z4941,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1326,Z5493,Z1326,Z1326⟩,⟨Z2344,Z6120,Z2344,Z2344⟩,⟨Z3589,Z7300,Z3589,Z3589⟩⟩,⟨⟨(R Z673 u30 30),(R Z5031 u115 115),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u79 Z1589 79),(R Z5591 u100 100),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6348,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3830⟩,⟨⟨(R u65 Z854 65),(R Z5294 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115),(R Z5692 u100 100),(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115),(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115)⟩,⟨(R u57 Z3030 57),Z6570,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4467⟩⟩,⟨⟨⟨Z141,(R (R (R Z4847 u76 76) u100 100) u124 124),Z141,Z141⟩,⟨(R Z1125 u118 118),(R (R Z5419 u93 93) u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2125 121),Z5972,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3427,Z6892,Z3427,Z3427⟩⟩,⟨⟨Z461,(R Z4961 u115 115),Z461,Z461⟩,⟨Z1372,(R (R Z5515 u93 93) u114 114),Z1372,Z1372⟩,⟨Z2404,Z6188,Z2404,Z2404⟩,⟨Z3633,Z7469,Z3633,Z3633⟩⟩,⟨⟨Z699,(R Z5053 u117 117),Z699,Z699⟩,⟨Z1651,Z5616,Z1651,Z1651⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6406,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z3875⟩,⟨⟨Z907,Z5320,Z907,Z907⟩,⟨Z1885,(R Z5726 u114 114),Z1885,Z1885⟩,⟨(R u126 Z3199 126),Z6630,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4715 u117 117) u124 124)⟩⟩,⟨⟨⟨Z268,(R (R Z4877 u76 76) u114 114),Z268,Z268⟩,⟨Z1196,(R Z5438 u115 115),Z1196,Z1196⟩,⟨Z2200,Z6006,Z2200,Z2200⟩,⟨Z3456,(R Z6992 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z503,Z4980,Z503,Z503⟩,⟨(R u84 Z1431 84),(R (R Z5536 u93 93) u114 114),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2439,Z6236,Z2439,Z2439⟩,⟨Z3670,(R Z7596 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5223 u93 93) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1694 65),(R (R Z5643 u115 115) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6460,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,(R (R Z4041 u76 76) u124 124)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5341,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u54 Z1934 54),(R Z5770 u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3261,Z6688,Z3261,Z3261⟩,(R Z4776 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4807 u76 76) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,(R Z5369 u117 117),Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z5818 u115 115),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3337,Z6799,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z339 7),Z4924,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),(R Z5475 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),Z6076,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨Z3547,(R Z7192 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z621 u15 15),(R Z5010 u124 124),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1560,(R Z5571 u93 93),Z1560,Z1560⟩,⟨Z2500,(R Z6312 u28 28),Z2500,Z2500⟩,⟨Z3757,(R Z7760 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5271 u114 114),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5675 u100 100) u115 115),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z2961 121),Z6530,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4377 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4830 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u54 Z1089 54),Z5396,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u57 Z2086 57),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3384,(R Z6845 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z431 65),(R Z4946 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,(R Z5498 u114 114),Z1338,Z1338⟩,⟨(R u126 Z2380 126),(R Z6132 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3608,(R Z7357 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5036 u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1614,(R Z5597 u100 100),Z1614,Z1614⟩,⟨(R Z2637 u52 52),(R Z6362 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3839⟩,⟨⟨Z869,(R Z5302 u114 114),Z869,Z869⟩,⟨Z1819,(R (R Z5697 u100 100) u114 114),Z1819,Z1819⟩,⟨(R u57 Z3034 57),Z6580,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4491 u100 100) u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4851 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1132 7),(R Z5423 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,Z5980,Z2145,Z2145⟩,⟨Z3434,Z6896,Z3434,Z3434⟩⟩,⟨⟨Z476,(R Z4966 u93 93),Z476,Z476⟩,⟨Z1379,(R Z5520 u93 93),Z1379,Z1379⟩,⟨Z2413,(R Z6196 u28 28),Z2413,Z2413⟩,⟨Z3644,(R Z7526 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z703,Z5197,Z703,Z703⟩,⟨Z1655,(R Z5626 u114 114),Z1655,Z1655⟩,⟨Z2837,Z6416,Z2837,Z2837⟩,Z3883⟩,⟨⟨(R Z938 u20 20),Z5326,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1895,(R Z5734 u117 117),Z1895,Z1895⟩,⟨(R u126 Z3205 126),Z6642,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4738 u76 76)⟩⟩,⟨⟨⟨Z291,(R (R Z4883 u76 76) u114 114),Z291,Z291⟩,⟨(R Z1206 u56 56),(R Z5443 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2212 u44 44),Z6018,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3471,(R Z6996 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z519 u15 15),(R Z4985 u114 114),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5545 u93 93) u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2463,Z6252,Z2463,Z2463⟩,⟨Z3696,(R Z7633 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z771,(R (R Z5229 u93 93) u114 114),Z771,Z771⟩,⟨(R u65 Z1701 65),(R Z5653 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2940 57),Z6476,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4089⟩,⟨⟨(R u84 Z1007 84),(R Z5346 u114 114),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1951,(R (R Z5777 u114 114) u124 124),Z1951,Z1951⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6717,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,(R Z4784 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32481 ok32481)
