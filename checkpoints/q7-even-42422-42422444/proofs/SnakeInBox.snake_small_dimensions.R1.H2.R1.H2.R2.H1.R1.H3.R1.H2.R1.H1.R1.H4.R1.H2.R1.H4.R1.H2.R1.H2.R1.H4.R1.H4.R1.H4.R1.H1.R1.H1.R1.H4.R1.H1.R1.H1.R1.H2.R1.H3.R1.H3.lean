import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s33617 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293511) (lf 936849887898239002) (lf 155653)) (node (lf 15101075615) (lf 1080989262411497483) (lf 15101075615) (lf 15101075615)) (node (lf 12819292335) (lf 1026919677798334516) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 1080989262411546724) (lf 1826911) (lf 1826911))) (node (node (lf 614411) (lf 3359091) (lf 891817192172601406) (lf 614411)) (node (lf 88859811120685952352403462) (lf 8486367048604578218008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047094341) (lf 1116992771199549494) (lf 7047094341) (lf 7047094341)) (node (lf 108203214755541699262988326) (lf 1103490772168654896) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10403094675) (lf 864785690750451723) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 8486322014807327686684) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 1117009263874179130) (lf 6375989319) (lf 6375989319)) (node (lf 132507124760752) (lf 792708308187611144) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10268893333) (lf 116557561364538) (lf 10268893333) (lf 10268893333)) (node (lf 11437512780695877238806) (lf 8412535047308448284716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106488855) (lf 9150666030031676768320) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 909828289194442764) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3391829) (lf 936838889426518052) (lf 1597575)) (node (lf 1008911880117485712) (lf 8412417942723020161048) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 15235326147) (lf 918833285802065972) (lf 15235326147) (lf 15235326147)) (node (lf 193520556818520) (lf 1103490769484300296) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 112711552966797) (lf 3383707) (lf 972891881070067792) (lf 112711552966797)) (node (lf 12416589961) (lf 1008889885857857560) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385855918090) (lf 954863182332723254) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7047274597) (lf 1103500669249847366) (lf 7047274597) (lf 7047274597))) (node (node (lf 46732801155093) (lf 1080958476085461003) (lf 46732801155093) (lf 46732801155093)) (node (lf 11215908654132681342992) (lf 7822284264148849655836) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7583965261) (lf 1117018059967332410) (lf 7583965261) (lf 7583965261)) (node (lf 1859763) (lf 7674737322161552801800) (lf 1859763) (lf 1859763))) (node (node (lf 119309428007049) (lf 918839882200645639) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653868811560468630) (lf 864785692227010604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401625) (lf 9150611993433217990732) (lf 5973401625) (lf 5973401625)) (node (lf 3178773) (lf 828752501322055700) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3342687) (lf 7969876236634862157862) (lf 2483200005)) (node (lf 15235113123) (lf 7084360455804573614104) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 1035926877187522612) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 1103478675661520916) (lf 7181475939) (lf 7181475939))) (node (node (lf 1433739) (lf 981868287690473483) (lf 7969930296323065118788) (lf 1433739)) (node (lf 783720904639398026) (lf 6715389547731715719196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495237412451287052) (lf 9150593966940080570422) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177901) (lf 630578721601978376) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516339626117) (lf 98965106901044) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607889) (lf 9150539909450900865052) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728595) (lf 8043735284817523802176) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 6124985642184786214924) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944730714125) (lf 1116998270033264704) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526425) (lf 8486484153190006341676) (lf 12953526425) (lf 12953526425)) (node (lf 136354476007636) (lf 8855473099850629562452) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195173) (lf 7674737328758622568468) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3342697) (lf 972870984980430890) (lf 319495)) (node (lf 12148121765) (lf 918817891968040984) (lf 12148121765) (lf 12148121765)) (node (lf 113263053914246) (lf 1035926877456089140) (lf 113263053914246) (lf 113263053914246)) (node (lf 130307497681061) (lf 1103490771363348516) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 9731940489) (lf 864776899690758172) (lf 1071975465952804952) (lf 9731940489)) (node (lf 95119232770189) (lf 7822230220953321111580) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 105560230330426) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080995317645164718) (lf 7969687068957837836296) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 84023517546408279781031942) (lf 1116991672963498036) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187621) (lf 810742494819418156) (lf 3557187621) (lf 3557187621)) (node (lf 1531270608053633044) (lf 8855419045659984740416) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941725) (lf 6272586616372495335436) (lf 1941725) (lf 1941725))) (node (node (lf 6375858207) (lf 125353654517846) (lf 6375858207) (lf 6375858207)) (node (lf 532509) (lf 7527091336166825705524) (lf 532509) (lf 532509)) (node (lf 122610245001371) (lf 8412724223781565628506) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309873) (lf 882806692101259286) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286731) (lf 3490121) (lf 7305676355290286866468) (lf 286731)) (node (lf 12953297041) (lf 1117019160485757030) (lf 12953297041) (lf 12953297041)) (node (lf 106115691389105) (lf 1116991671687921716) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393488019486) (lf 9150666050922397696102) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1663115) (lf 3506547) (lf 936856486981271620) (lf 1663115)) (node (lf 15503646887) (lf 7822338305145354944536) (lf 15503646887) (lf 15503646887)) (node (lf 7046995977) (lf 8265006136212335362102) (lf 7046995977) (lf 7046995977)) (node (lf 135805726941383) (lf 134703463465030) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12013723795) (lf 954857684640038923) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 864776894657544220) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 131948912230458) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 972878683709308936) (lf 811091) (lf 811091))) (node (node (lf 14563877015) (lf 119856096297018) (lf 14563877015) (lf 14563877015)) (node (lf 101717107859607) (lf 918828887084318764) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 8855392030659290234956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293449) (lf 1071957875780075532) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3359063) (lf 828759099599880230) (lf 1335443)) (node (lf 3422855203) (lf 9150287705672744402968) (lf 3422855203) (lf 3422855203)) (node (lf 14161633475) (lf 8486421107193269551156) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212113) (lf 1103503963624030216) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 7527046286980976582794) (lf 126452897726475) (lf 1071978769453793374) (lf 7527046286980976582794)) (node (lf 101166211170440) (lf 8265123213309972791320) (lf 101166211170440) (lf 101166211170440)) (node (lf 8043708269824413548682) (lf 8855392018564662329398) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642341) (lf 134703731245130) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 83418980840616371454885892) (lf 819754091852234759) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132503030849709) (lf 8486367050803601473564) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510223377) (lf 131948912394298) (lf 6510223377) (lf 6510223377)) (node (lf 2007269) (lf 8781541966586139164680) (lf 2007269) (lf 2007269))) (node (node (lf 50031738740763) (lf 105562176667712) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297269) (lf 864785693569187884) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287332377) (lf 1008922871206690900) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211543) (lf 7969786154746709934100) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 936839988938145830) (lf 10000343173)) (node (lf 55528357404677) (lf 8264952076524132401176) (lf 55528357404677) (lf 55528357404677)) (node (lf 125908377182341) (lf 8412697181293080428596) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 134700107366420) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695879) (lf 1035911486239457304) (lf 972885278631592004) (lf 1695879)) (node (lf 1417261) (lf 7822194192156302082076) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 9150611981338590085174) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080994217999302828) (lf 7231790284410349322248) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 6641530511650192507012) (lf 1008905279020367883) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959857203) (lf 1080949679992782876) (lf 3959857203) (lf 3959857203)) (node (lf 5839151171) (lf 954868681233039424) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 7010429357724455305228) (lf 2039929) (lf 2039929))) (node (node (lf 10537361549) (lf 1080976068271767563) (lf 10537361549) (lf 10537361549)) (node (lf 9150449853405433594008) (lf 9150593961442522431532) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 136354476007576) (lf 1026940568519524438) (lf 136354476007576) (lf 136354476007576)) (node (lf 3211559) (lf 7674755343157132083220) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1368199) (lf 3457387) (lf 101166881767472) (lf 1368199)) (node (lf 15369412773) (lf 1008889885857628184) (lf 15369412773) (lf 15369412773)) (node (lf 1035941177349128326) (lf 1116991671688314932) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1099008066820260004) (lf 134702523793446) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1187977) (lf 85767678558219) (lf 1187977) (lf 1187977)) (node (lf 792728653582860428) (lf 8412526031313100505116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707800064226900869260) (lf 112155958018106) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856716849) (lf 7969732104954111623176) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6715326495144419672198) (lf 954863185621057590) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973740181) (lf 810742496698466348) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 1008911876761583680) (lf 117112149942421) (lf 117112149942421)) (node (lf 16510730462) (lf 828753600296828940) (lf 16510730462) (lf 16510730462))) (node (node (lf 1826975) (lf 131950724382806) (lf 1826975) (lf 1826975)) (node (lf 1564735) (lf 8264961099116549947444) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 8855473103149164445786) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3408183) (lf 101165136936982) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 7969786163542802956324) (lf 77978150488493595035746308)) (node (lf 15100747921) (lf 1117024658312331376) (lf 15100747921) (lf 15100747921)) (node (lf 106115624272048) (lf 8043645206227906461748) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321423) (lf 1103464381204840456) (lf 15101321423) (lf 15101321423))) (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 936857586492899398) (lf 81000833945388945089052676)) (node (lf 12416508069) (lf 918817893981454360) (lf 12416508069) (lf 12416508069)) (node (lf 7047159817) (lf 8855301946572114755638) (lf 7047159817) (lf 7047159817)) (node (lf 1108016365720846534) (lf 134702925938750) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7748434236364146507923) (lf 981879286095626284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 981870486714007580) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 1026943867054456890) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 7674701293364533772296) (lf 2023669) (lf 2023669))) (node (node (lf 10268876937) (lf 126450682773515) (lf 10268876937) (lf 10268876937)) (node (lf 105015642742935) (lf 1008900880973905964) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 1117004865827684428) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260685) (lf 7969885229540465754124) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3359067) (lf 891813892429758502) (lf 1089541)) (node (lf 11208532131) (lf 7822194189957278826520) (lf 11208532131) (lf 11208532131)) (node (lf 6778560579) (lf 954862082821095476) (lf 6778560579) (lf 6778560579)) (node (lf 15101321425) (lf 1103472078054785036) (lf 15101321425) (lf 15101321425))) (node (node (lf 647199) (lf 774702708119928856) (lf 7969885257028256448574) (lf 647199)) (node (lf 58826892337187) (lf 9150593950447406153752) (lf 58826892337187) (lf 58826892337187)) (node (lf 981897982089117834) (lf 1035927976699150390) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13282196226605860044900) (lf 134704670769240) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 99516339626131) (lf 98959939239947) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686289) (lf 918820091662532636) (lf 11879686289) (lf 11879686289)) (node (lf 132505178579089) (lf 918839882871832640) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147495) (lf 8191291192222633558024) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407194837147) (lf 1026926274868150279) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639129) (lf 918828889097732140) (lf 12416639129) (lf 12416639129)) (node (lf 8120967257) (lf 1117009263874195540) (lf 8120967257) (lf 8120967257)) (node (lf 3326231) (lf 972878684514615316) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 7969786166841337839658) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 8855247886883911794712) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276495052932) (lf 8486511179185817124916) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504007331) (lf 134700241584150) (lf 15504007331) (lf 15504007331))) (node (node (lf 7600842271574581133446) (lf 1116976279800709144) (lf 8191291226307494019142) (lf 7600842271574581133446)) (node (lf 3020251173) (lf 8486276978811053899804) (lf 3020251173) (lf 3020251173)) (node (lf 112713566560397) (lf 9150666024534118629430) (lf 112713566560397) (lf 112713566560397)) (node (lf 110620845065368920025317422) (lf 8191020976244990836744) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957683957892) (lf 1035926877187244043) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959840787) (lf 9150593952646429409308) (lf 3959840787) (lf 3959840787)) (node (lf 14295916691) (lf 1008911876090413120) (lf 14295916691) (lf 14295916691)) (node (lf 206716307046488) (lf 7674512144379207122956) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 121506572181645) (lf 1008922873824018516) (lf 121506572181645) (lf 121506572181645)) (node (lf 32439015923739) (lf 9150611975841031946284) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 1035953265466703958) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326247) (lf 999880488116797460) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9739988966106397196292) (lf 3309935) (lf 7674728336952530599984) (lf 9739988966106397196292)) (node (lf 125905692565637) (lf 1080947480969297944) (lf 125905692565637) (lf 125905692565637)) (node (lf 4765294601) (lf 954863182198292534) (lf 4765294601) (lf 4765294601)) (node (lf 1892455) (lf 134701315325990) (lf 1892455) (lf 1892455))) (node (node (lf 1712273) (lf 1035913683047514123) (lf 1712273) (lf 1712273)) (node (lf 1062946280693858444) (lf 9150395794262824747036) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 112157300195386) (lf 1695823) (lf 1695823)) (node (lf 1657386792259289136) (lf 7674593206973476683784) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 819742003734659206) (lf 1035927976698888203) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1098979476296319124) (lf 8486313016404165951532) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510330671253) (lf 1026926275271098432) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 7969759128750899150860) (lf 3162371) (lf 3162371))) (node (node (lf 12819095703) (lf 1026943869403299936) (lf 12819095703) (lf 12819095703)) (node (lf 11732417495893935505438) (lf 8855256909476329340980) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832853197) (lf 1026943867457142880) (lf 14832853197) (lf 14832853197)) (node (lf 3506491) (lf 7674737329858134196246) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 7674728330355460833316) (lf 1335429)) (node (lf 1008893188419813520) (lf 7084252369413516525592) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 5033746499) (lf 864790091615698996) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708908190) (lf 1103478674856214536) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 112711552868493) (lf 3539321) (lf 1071965575314260038) (lf 112711552868493)) (node (lf 12416508041) (lf 8412670144302153367576) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 8486421108292781178934) (lf 1663051) (lf 1663051)) (node (lf 1108016365720617126) (lf 1103500669115629636) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 29139004497941) (lf 1026915282369413164) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 85769020981276) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 1117015860944044090) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 7969876220142187741192) (lf 2023651) (lf 2023651))) (node (node (lf 119309428007061) (lf 131950724382778) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651925158) (lf 1080958476085575724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 9150593979034708475980) (lf 6510288983) (lf 6510288983)) (node (lf 3244303) (lf 972854492306014220) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 999900283486847014) (lf 4630585349)) (node (lf 11476983971) (lf 774702705905336344) (lf 11476983971) (lf 11476983971)) (node (lf 6778691653) (lf 8855392017465150701620) (lf 6778691653) (lf 6778691653)) (node (lf 15101272273) (lf 1103490769752735756) (lf 15101272273) (lf 15101272273))) (node (node (lf 1302673) (lf 954846692946640920) (lf 7674737355146901635140) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 8855473066865280729112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 9150566945342316298294) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545428901930) (lf 6272523563778688778248) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 117108525703317) (lf 918833289358835764) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030833297) (lf 9150503880653881835548) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080978823360118928) (lf 918839884214009920) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7986798647) (lf 999873891047030792) (lf 7986798647) (lf 7986798647))) (node (node (lf 981871590655615114) (lf 1035933476740448320) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 136902151184565) (lf 9150539918246993887276) (lf 136902151184565) (lf 136902151184565)) (node (lf 136904298930389) (lf 8486529211176512684116) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244315) (lf 7453367392674450538516) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221798021) (lf 3539301) (lf 101166479114282) (lf 13221798021)) (node (lf 15369281699) (lf 8264961083723387158552) (lf 15369281699) (lf 15369281699)) (node (lf 6912860231) (lf 8486529193584326639668) (lf 6912860231) (lf 6912860231)) (node (lf 1603338648727339076) (lf 1103475378200330276) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 5435957261) (lf 810733698323546123) (lf 999907975907491910) (lf 5435957261)) (node (lf 3288702989) (lf 6715425576528734748700) (lf 3288702989) (lf 3288702989)) (node (lf 130306155323589) (lf 981890277923356730) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194319) (lf 7674521149379438624776) (lf 16175194319) (lf 16175194319))) (node (node (lf 47830836387863) (lf 1080962874132037643) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388643) (lf 8855473069064303984668) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 1080969471202082880) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 8781316788803793485836) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4228112411) (lf 1117009265149542484) (lf 4228112411) (lf 4228112411)) (node (lf 483373) (lf 1116987273641803820) (lf 483373) (lf 483373)) (node (lf 1558295504352788506) (lf 126450951569494) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309867) (lf 7969732112650693017622) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1138699) (lf 3441009) (lf 891809490222497840) (lf 1138699)) (node (lf 56628540203047) (lf 864774697110732824) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159879) (lf 1026920777309962294) (lf 7047159879) (lf 7047159879)) (node (lf 57731273252903) (lf 1103489672254357546) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812111379) (lf 810742500255236140) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 7822239228152575868956) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 981901273039798330) (lf 7449747535) (lf 7449747535)) (node (lf 132507057660081) (lf 7305676339897124077576) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 48929945346057) (lf 112159246352442) (lf 48929945346057) (lf 48929945346057)) (node (lf 1499191) (lf 819749694074175532) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 8855473088855513284672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 7969786150348663422988) (lf 3318163) (lf 3318163))) (node (node (lf 12953313437) (lf 1117015860944044043) (lf 12953313437) (lf 12953313437)) (node (lf 106115691372703) (lf 954862082686664756) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101304989) (lf 1117015860944126048) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 936831192845123606) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 972878684917268506) (lf 286725)) (node (lf 10537345169) (lf 1080989264223535204) (lf 10537345169) (lf 10537345169)) (node (lf 12819292319) (lf 1035926877187293236) (lf 12819292319) (lf 12819292319)) (node (lf 53332690034775) (lf 1117018059967381604) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1155211) (lf 3391859) (lf 972881985465417790) (lf 1155211)) (node (lf 15503515811) (lf 864774698452910104) (lf 15503515811) (lf 15503515811)) (node (lf 5436383241) (lf 7527136373262611120182) (lf 5436383241) (lf 5436383241)) (node (lf 131407143526599) (lf 1103496269726875696) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 12013707411) (lf 864785695783780396) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 819740901202378780) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 123151745466426) (lf 7449731143) (lf 7449731143)) (node (lf 132506990543024) (lf 882806691161735176) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 101715094462613) (lf 5771837451) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957911) (lf 819749697295401004) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 954875276960628812) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 936849886958714892) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3424597) (lf 972867686445547556) (lf 1204363)) (node (lf 1335331) (lf 8486204919017992585240) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 8043699249423435006004) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315920) (lf 1103492968507588616) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 6346382602072256233604) (lf 83571943604235) (lf 114361558171728) (lf 6346382602072256233604)) (node (lf 828759099600830600) (lf 1026904284635775000) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291233317385788735498) (lf 8412670160794827784246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642343) (lf 1103503967784779846) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46732801187861) (lf 1080958477897957420) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124826914795126800) (lf 864776896133988380) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192781) (lf 126450951569466) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 7969885227341442498568) (lf 1728691) (lf 1728691))) (node (node (lf 7969822186296669536392) (lf 918839886428602432) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719541) (lf 8265006130714777223212) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426882073) (lf 8855473095452583051340) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195157) (lf 828753600833699860) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 7674737338654227218470) (lf 4630683653)) (node (lf 1351717) (lf 7527082313574408159256) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 98963160743988) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778806339) (lf 134702523645972) (lf 6778806339) (lf 6778806339))) (node (node (lf 1695883) (lf 1008889888475185176) (lf 8191291225207982391364) (lf 1695883)) (node (lf 95669055742090) (lf 774704901707366428) (lf 95669055742090) (lf 95669055742090)) (node (lf 1495239061920055308) (lf 8486529194683838267446) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906676941) (lf 5534689829625983565832) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670533) (lf 98961818288139) (lf 117108525670533) (lf 117108525670533)) (node (lf 8855301943827497320592) (lf 1026906483659030556) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839167571) (lf 8265096213702441074752) (lf 5839167571) (lf 5839167571)) (node (lf 2023655) (lf 6272559594774731063308) (lf 2023655) (lf 2023655))) (node (node (lf 1946378253) (lf 112159246434380) (lf 1946378253) (lf 1946378253)) (node (lf 16711688377) (lf 8412724198492798189612) (lf 16711688377) (lf 16711688377)) (node (lf 123159866671256) (lf 9150621005030519259220) (lf 123159866671256) (lf 123159866671256)) (node (lf 3227941) (lf 7969885233938512265236) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3359083) (lf 891813893100847152) (lf 581639)) (node (lf 11611185285) (lf 954846689523875864) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 8855473082258443518004) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 125909316706469) (lf 1103496268921569316) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187981) (lf 954848891969896476) (lf 1187981) (lf 1187981)) (node (lf 97318390243469) (lf 810733700605444124) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 1080969471201902650) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 6272631650169745866760) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834835) (lf 100064618299446) (lf 100615582834835) (lf 100615582834835)) (node (lf 29140480991253) (lf 7084360466799689891884) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531272257522401300) (lf 9150566950839874437184) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16376496348) (lf 7305649320498383061004) (lf 16376496348) (lf 16376496348))) (node (node (lf 1302683) (lf 126452897726550) (lf 1302683) (lf 1302683)) (node (lf 434221) (lf 7822239241346715402292) (lf 434221) (lf 434221)) (node (lf 999920078253867210) (lf 9150593986731289870426) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391797) (lf 891813891356016662) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548875) (lf 3162443) (lf 7969759141945038684196) (lf 548875)) (node (lf 15100780689) (lf 1117019159478976523) (lf 15100780689) (lf 15100780689)) (node (lf 12953575609) (lf 7527136372163099492404) (lf 12953575609) (lf 12953575609)) (node (lf 12913148743045081579550) (lf 1117024657037197418) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1155085) (lf 3252619) (lf 972885284000301124) (lf 1155085)) (node (lf 127005875298467) (lf 8265060162915189489688) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047159889) (lf 8412580088802280210486) (lf 7047159889) (lf 7047159889)) (node (lf 135805726941351) (lf 134704134553680) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161207443) (lf 954857688331354156) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 918820090991296540) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 136347495612474) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 999900281473581064) (lf 811059) (lf 811059))) (node (node (lf 101715094462601) (lf 123154631229498) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669463) (lf 954857684640153644) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511405016791359471638) (lf 9150539935839179931724) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178765) (lf 7674728317161321299980) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3408215) (lf 7969786164642314584102) (lf 1597587)) (node (lf 2886000675) (lf 6641602569237720039448) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 918833287144243252) (lf 15235375299) (lf 15235375299)) (node (lf 15101321437) (lf 134699302060040) (lf 15101321437) (lf 15101321437))) (node (node (lf 7527046286980775231620) (lf 702645113813434392) (lf 7674728344649111994430) (lf 7527046286980775231620)) (node (lf 101166882275464) (lf 8412724187497681911832) (lf 101166882275464) (lf 101166882275464)) (node (lf 927853687049044106) (lf 9150539923744552026166) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584161893) (lf 1103500669920936016) (lf 7584161893) (lf 7584161893))) (node (node (lf 86321931657363) (lf 819754097288069172) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174686383) (lf 864776897476165660) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595533) (lf 136347495776314) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007253) (lf 7969903241739952013320) (lf 2007253) (lf 2007253))) (node (node (lf 85231410240267290920763402) (lf 105562445103168) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526455) (lf 8855301941074556616748) (lf 12953526455) (lf 12953526455)) (node (lf 8120901717) (lf 1026937269984608340) (lf 8120901717) (lf 8120901717)) (node (lf 3227927) (lf 882806691967041556) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 972868785957175334) (lf 11074084997)) (node (lf 55528894275589) (lf 8412526029114077249560) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026937276964839618) (lf 981883681927544884) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369789635) (lf 134702523662358) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433759) (lf 83571944275992) (lf 7969903275824812474438) (lf 1433759)) (node (lf 26941055131685) (lf 774704903586414620) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 1035927976967716918) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 7305577260705321746440) (lf 1957999) (lf 1957999))) (node (node (lf 7822122132367603810436) (lf 1008905281906409524) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959873587) (lf 1116978477548617756) (lf 3959873587) (lf 3959873587)) (node (lf 5839151123) (lf 8855392024062220468288) (lf 5839151123) (lf 5839151123)) (node (lf 1693419988264484952) (lf 7231790286609372577804) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10537312397) (lf 1117004867103031372) (lf 10537312397) (lf 10537312397)) (node (lf 4228341803) (lf 8486529189186280128556) (lf 4228341803) (lf 4228341803)) (node (lf 1117015867454554264) (lf 1117012562409111638) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227943) (lf 7969930269934786052116) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1630343) (lf 3506539) (lf 1071957878195994672) (lf 1630343)) (node (lf 15369281669) (lf 1026904284635545624) (lf 15369281669) (lf 15369281669)) (node (lf 5436399685) (lf 9150666023434607001652) (lf 5436399685) (lf 5436399685)) (node (lf 1099004218327990436) (lf 1103489671985922086) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11879456905) (lf 981870486713761803) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693907620) (lf 8486313007608072929308) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132620) (lf 981896874993221690) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454063665) (lf 738665112659066888) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 711652314142883974) (lf 954863182198259723) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 99517816152213) (lf 8043591158634331406380) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237829) (lf 8855446067257749012544) (lf 121510599237829) (lf 121510599237829)) (node (lf 16510730430) (lf 828755799320117260) (lf 16510730430) (lf 16510730430))) (node (node (lf 10671579287) (lf 136348502523990) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244535) (lf 8412535051706494795828) (lf 35738356244535) (lf 35738356244535)) (node (lf 999919527894007962) (lf 1117012562409242714) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424567) (lf 1071957876451164182) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 792723701350400036) (lf 1106053)) (node (lf 15101075609) (lf 6346382606463792283672) (lf 15101075609) (lf 15101075609)) (node (lf 1597507) (lf 8265006135112823734324) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 1103472077786349576) (lf 15101321375) (lf 15101321375))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 972886383511928902) (lf 81000834017446539126980612)) (node (lf 11208532105) (lf 8855355973274968883224) (lf 11208532105) (lf 11208532105)) (node (lf 12101532535098593296452) (lf 9150449851752004452406) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 1108016365720846502) (lf 1103490773510832196) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1220629) (lf 1008900880973791243) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 1008892084880883740) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 1035951066443415610) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 7969849198544423469064) (lf 2007267) (lf 2007267))) (node (node (lf 12416393365) (lf 126453166161978) (lf 12416393365) (lf 12416393365)) (node (lf 135802505322663) (lf 1026915279751823404) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401685) (lf 8412697194487219961932) (lf 5973401685) (lf 5973401685)) (node (lf 3293453) (lf 891789699013197836) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3391835) (lf 909828290939273254) (lf 872488965)) (node (lf 11476967587) (lf 774702704563159064) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021443) (lf 8265096207105371308084) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961617) (lf 1103475376589717516) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 81605370723245044590002182) (lf 810731504870522904) (lf 891817186803892286) (lf 81605370723245044590002182)) (node (lf 58827831877675) (lf 8486529178191163850776) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 100062672371766) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 134706147213416) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117108525670547) (lf 98965375107124) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686381) (lf 8412634117704157593628) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353681) (lf 8265060184905422045248) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147479) (lf 936823496263729160) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407060603027) (lf 1026926274868150283) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622839) (lf 9150503889449974857772) (lf 16711622839) (lf 16711622839)) (node (lf 6510288921) (lf 9150566961834990714964) (lf 6510288921) (lf 6510288921)) (node (lf 3490073) (lf 101165002719252) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 792726999885283370) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 9150395792063801491480) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 1008905279691817012) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1035953273856082082) (lf 134702523695130) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1187857) (lf 774704907143184412) (lf 936857581124190278) (lf 1187857)) (node (lf 24741897609229) (lf 774704904928591900) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 918839882200645690) (lf 121509793849485) (lf 121509793849485)) (node (lf 13503521126143398363182) (lf 666607518621007880) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7822230220957885309060) (lf 98965107064884) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282405043) (lf 8486529180390187106332) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 1026926274868330560) (lf 14698569923) (lf 14698569923)) (node (lf 136905775325369) (lf 7969660049559096819724) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 990878240020267148) (lf 1035944471588290644) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11584834533905444192282) (lf 1035922479409578028) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1558297154224275530) (lf 125351439925334) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 828747003898052630) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10268778629) (lf 3342703) (lf 7969876242132420296752) (lf 10268778629)) (node (lf 125906229436549) (lf 1116976278525132824) (lf 125906229436549) (lf 125906229436549)) (node (lf 5973352519) (lf 100061329965110) (lf 5973352519) (lf 5973352519)) (node (lf 57731273482279) (lf 1103512761730449446) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 14027202705) (lf 1116978478555529244) (lf 14027202705) (lf 14027202705)) (node (lf 1433647) (lf 819740897981153308) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 1080976068271767610) (lf 5436465227) (lf 5436465227)) (node (lf 132507192107217) (lf 7969741112153366380552) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1253401) (lf 1116992772206690358) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 810742498040643628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406084) (lf 8855464081656258527296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 765688909446594572) (lf 3195139) (lf 3195139))) (node (node (lf 14966579351) (lf 1035951068658057312) (lf 14966579351) (lf 14966579351)) (node (lf 11732417495893667069982) (lf 9150404814656219037748) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853149) (lf 8855464099248444571744) (lf 14832853149) (lf 14832853149)) (node (lf 3522875) (lf 7969885235038023893014) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 7969885242734605287460) (lf 1597573)) (node (lf 1008911880251736216) (lf 7526974227183351070744) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 13356277955) (lf 8855301945472603127860) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 134702523547656) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 3187075) (lf 936859785516154954) (lf 95118293049477)) (node (lf 12416589989) (lf 8486457120597125791768) (lf 12416589989) (lf 12416589989)) (node (lf 58829979623499) (lf 918834386655871030) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 134703328591940) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46731190542357) (lf 1035922479140667403) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 1080949679992553500) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 1035953265466703930) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 8191237149027105013768) (lf 2023635) (lf 2023635))) (node (node (lf 12416393353) (lf 136348502523962) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361651925142) (lf 1116987273641410604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 8486529206778466173004) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260687) (lf 828744804740546580) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 101166210678822) (lf 1409392645)) (node (lf 12013854883) (lf 8855211858086892765208) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 9150539922645040398388) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714764496) (lf 1103496267310956556) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1433745) (lf 83571944112152) (lf 7969885260326791331908) (lf 1433745)) (node (lf 90068884532267569981440010) (lf 1116976278525526040) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 8486511180285328752694) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630361895557480490) (lf 6493884492663606050824) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 99516071190661) (lf 954862086109429812) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460881) (lf 954848888681562140) (lf 12953460881) (lf 12953460881)) (node (lf 8855446076609906966672) (lf 8855355995265201438784) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7986667575) (lf 5534689831825006821388) (lf 7986667575) (lf 7986667575))) (node (node (lf 981870491076804746) (lf 105560230330375) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12416622745) (lf 1008900880974135340) (lf 12416622745) (lf 12416622745)) (node (lf 123709622493337) (lf 8855464092651374805076) (lf 123709622493337) (lf 123709622493337)) (node (lf 3277083) (lf 7674728321559367811092) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1105927) (lf 3359079) (lf 1071957877793341482) (lf 1105927)) (node (lf 99517413499043) (lf 8486322012608304431128) (lf 99517413499043) (lf 99517413499043)) (node (lf 6912925767) (lf 1026919678201331764) (lf 6912925767) (lf 6912925767)) (node (lf 1603338648727339044) (lf 1103478676735262756) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 3288473609) (lf 819740903148535836) (lf 972888577166475338) (lf 3288473609)) (node (lf 97318390292645) (lf 810733698726395932) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 1008911876090232890) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194287) (lf 7969669054559328321544) (lf 16175194287) (lf 16175194287))) (node (node (lf 47832447000599) (lf 1080962875944468532) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388627) (lf 1116978477548781596) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 1116998268757917760) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521802424) (lf 6051207673089068548108) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375596059) (lf 119855827861590) (lf 6375596059) (lf 6375596059)) (node (lf 483357) (lf 9150666019036560490540) (lf 483357) (lf 483357)) (node (lf 12765570287405265141786) (lf 1080990361923141718) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178801) (lf 828753600967917590) (lf 3178801) (lf 3178801)))) (node (node (node (lf 106507) (lf 3457393) (lf 7969930285327948841008) (lf 106507)) (node (lf 10846928735012479320070) (lf 8043645190834743672856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5973270537) (lf 1035927976698921014) (lf 5973270537) (lf 5973270537)) (node (lf 61029808136231) (lf 1103490771766001706) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3422724115) (lf 819749699509993516) (lf 3422724115) (lf 3422724115)) (node (lf 7449485359) (lf 819740899860201500) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 1008922871206674490) (lf 5302214727) (lf 5302214727)) (node (lf 132507124990160) (lf 765686710423339016) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 48929945329673) (lf 112155286781963) (lf 48929945329673) (lf 48929945329673)) (node (lf 30239992635415) (lf 7084369473998944649260) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834291348) (lf 9150620994035402981440) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3482023) (lf 792710507210866700) (lf 3482023) (lf 3482023))) (node (node (lf 15100797085) (lf 1117015862219309152) (lf 15100797085) (lf 15100797085)) (node (lf 12953575607) (lf 98961818337332) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 9150666047623862812768) (lf 14832804045) (lf 14832804045)) (node (lf 3211591) (lf 972859989864153110) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548869) (lf 3408201) (lf 101165405372442) (lf 548869)) (node (lf 12953297049) (lf 126450951569419) (lf 12953297049) (lf 12953297049)) (node (lf 864796144030826654) (lf 98963160514612) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105784551419033653416149022) (lf 9150666049822886068324) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1269899) (lf 3424627) (lf 104465953521726) (lf 1269899)) (node (lf 12282355879) (lf 8855301930079440338968) (lf 12282355879) (lf 12282355879)) (node (lf 7047159877) (lf 7822284278442500816950) (lf 7047159877) (lf 7047159877)) (node (lf 131407143526567) (lf 134701986414640) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14161191059) (lf 918828887084204043) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 8855256896282189807644) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 125351037157434) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 891813890416492552) (lf 974947) (lf 974947))) (node (node (lf 10268893321) (lf 9328836666) (lf 10268893321) (lf 10268893321)) (node (lf 105015777091751) (lf 9150404810258172526636) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 8486457149184428113996) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227913) (lf 972878683977744396) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3473749) (lf 828755801064947750) (lf 1335435)) (node (lf 2617548835) (lf 702645111867277336) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 8265060178308352278580) (lf 14161600707) (lf 14161600707)) (node (lf 193520556769360) (lf 1103496267042521096) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 7526974222789667537028) (lf 98965106622475) (lf 118759604682840) (lf 7526974222789667537028)) (node (lf 101166882275492) (lf 83569997955096) (lf 101166882275492) (lf 101166882275492)) (node (lf 113813212455107) (lf 8486457137089800208438) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584161895) (lf 134703462809670) (lf 7584161895) (lf 7584161895))) (node (node (lf 83417800140907063963435012) (lf 1116987273641295883) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333678096) (lf 8265006121918684200988) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843418129) (lf 1080990361923141690) (lf 62127843418129) (lf 62127843418129)) (node (lf 1108019663920054450) (lf 8191246156226359771144) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1269787) (lf 954868679756480519) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 8412580083304722071596) (lf 12416639157) (lf 12416639157)) (node (lf 6510288981) (lf 1117004865827848268) (lf 6510288981) (lf 6510288981)) (node (lf 3277077) (lf 6494019607249497178132) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 7969885243834116915238) (lf 4630814725)) (node (lf 55528357404707) (lf 7822230218754297856024) (lf 55528357404707) (lf 55528357404707)) (node (lf 117111747289221) (lf 1080962874132316212) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181492323) (lf 1103489670777962516) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302663) (lf 1008889888743620632) (lf 936856481612562500) (lf 1302663)) (node (lf 94569476931722) (lf 7084324429206577840156) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724082885) (lf 1026920777712959542) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 6124985639985762959368) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136348821) (lf 981883680853491723) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 1035913683047989276) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 8412670166292385923136) (lf 6107603027) (lf 6107603027)) (node (lf 2023607) (lf 6493920523659648335884) (lf 2023607) (lf 2023607))) (node (node (lf 1946329101) (lf 1026932871938015243) (lf 1946329101) (lf 1946329101)) (node (lf 136902151184537) (lf 1008900881645305900) (lf 136902151184537) (lf 136902151184537)) (node (lf 1117015867454554264) (lf 1117009263874359380) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3309861) (lf 8191246162823429537812) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122439) (lf 3391851) (lf 936849889374634032) (lf 1122439)) (node (lf 15369347237) (lf 83568655548440) (lf 15369347237) (lf 15369347237)) (node (lf 126457193447558) (lf 9150620987438333214772) (lf 126457193447558) (lf 126457193447558)) (node (lf 130307497435301) (lf 1103500666968145956) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11879456909) (lf 954848888546885643) (lf 11879456909) (lf 11879456909)) (node (lf 130304007577741) (lf 8043591149838238384156) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 1116998268757737530) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856913489) (lf 6493992579054663139336) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985504407) (lf 100064886734902) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557072917) (lf 7527082324569524437036) (lf 3557072917) (lf 3557072917)) (node (lf 119311307530437) (lf 8412724209487914467392) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577716415) (lf 7969732107153134878732) (lf 16577716415) (lf 16577716415))) (node (node (lf 1302679) (lf 126450683002891) (lf 1302679) (lf 1302679)) (node (lf 434205) (lf 819754093999734836) (lf 434205) (lf 434205)) (node (lf 999920078253867162) (lf 8855464095949909688410) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522869) (lf 936849887629803542) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 765702103586127908) (lf 286739)) (node (lf 15101075613) (lf 131948912394251) (lf 15101075613) (lf 15101075613)) (node (lf 12953575601) (lf 7822284277342989189172) (lf 12953575601) (lf 12953575601)) (node (lf 123710025195727) (lf 1103458883646619656) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 42334217805837) (lf 3375481) (lf 107764488405060) (lf 42334217805837)) (node (lf 8486322024707295297670) (lf 8412634115505134338072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973352457) (lf 8486367065097252634678) (lf 5973352457) (lf 5973352457)) (node (lf 131407143297191) (lf 134704671424600) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013756563) (lf 94563771711499) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 954848888547131420) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 1026940568519524410) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 101164197412872) (lf 679987) (lf 679987))) (node (node (lf 119307280507017) (lf 125351036928011) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642841255) (lf 94563771826220) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215052822) (lf 1026932871938097228) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3195149) (lf 7969876222341210996748) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3424599) (lf 855785095410728998) (lf 1597603)) (node (lf 3422871587) (lf 774702702684110872) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 8855355988668131672116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 1103512759717183496) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 253969) (lf 702645106632753163) (lf 7969876249829001691198) (lf 253969)) (node (lf 101166882259080) (lf 1008889886529028120) (lf 101166882259080) (lf 101166882259080)) (node (lf 981897982156300426) (lf 981884780365398070) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8121032805) (lf 134704133898320) (lf 8121032805) (lf 8121032805))) (node (node (lf 99516071190675) (lf 819754091852234763) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607919) (lf 8855301932278463594524) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353743) (lf 1117024657037197370) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007221) (lf 909801898499457032) (lf 2007221) (lf 2007221))) (node (node (lf 85232590831888008332066826) (lf 981890277923356679) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288719513) (lf 9150449846254446313516) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973385241) (lf 1035944469373567060) (lf 5973385241) (lf 5973385241)) (node (lf 3277079) (lf 891813891221798932) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 828759099868315690) (lf 13221568645)) (node (lf 10773132750418740527108) (lf 8486313005409049673752) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 954875284410613892) (lf 9150566944242804670516) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15369789603) (lf 1103489670912180246) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695903) (lf 1080947482513244184) (lf 909835983359918150) (lf 1695903)) (node (lf 3288703019) (lf 8264916049926136627228) (lf 3288703019) (lf 3288703019)) (node (lf 121509793849541) (lf 8855473083357955145782) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856929895) (lf 7674512142180183867400) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7822230220957885309074) (lf 1026919677798285323) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3691405347) (lf 8412697168098940895260) (lf 3691405347) (lf 3691405347)) (node (lf 14698586323) (lf 9150539929242110165056) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161192) (lf 7305577262904345001996) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14832345237) (lf 116557292945492) (lf 14832345237) (lf 14832345237)) (node (lf 3959840795) (lf 1026915280154820652) (lf 3959840795) (lf 3959840795)) (node (lf 1794139) (lf 1026943867054456918) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 936830093333495828) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3539307) (lf 7305766433879904206896) (lf 1122313)) (node (lf 99517413499013) (lf 1035911484024504344) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973270597) (lf 864791188308705334) (lf 5973270597) (lf 5973270597)) (node (lf 9003074083391570215076) (lf 1103490771497566246) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14026940553) (lf 1008892087498440732) (lf 14026940553) (lf 14026940553)) (node (lf 1062946280693907596) (lf 810733701947621404) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854107422429315212) (lf 1008918473160097850) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792662138960) (lf 828753600028393480) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 819738705199775878) (lf 100061329932299) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101716973625493) (lf 8264952087519248678956) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 9150593972437638709312) (lf 121510599237781) (lf 121510599237781)) (node (lf 16510599358) (lf 7305676342096147333132) (lf 16510599358) (lf 16510599358))) (node (node (lf 12819095707) (lf 136348770959446) (lf 12819095707) (lf 12819095707)) (node (lf 34638576148527) (lf 8486322028001467220020) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305051) (lf 9150666044325327929434) (lf 15101305051) (lf 15101305051)) (node (lf 3506487) (lf 7453367393773962166294) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 972878685588357156) (lf 1138821)) (node (lf 15101075601) (lf 6641530511643681980440) (lf 15101075601) (lf 15101075601)) (node (lf 4765294659) (lf 8412580087702768582708) (lf 4765294659) (lf 4765294659)) (node (lf 14967070927) (lf 1103473177297993736) (lf 14967070927) (lf 14967070927))) (node (node (lf 81000834017453136196747268) (lf 3473785) (lf 999907981276201030) (lf 81000834017453136196747268)) (node (lf 12416589991) (lf 954846689658306584) (lf 12416589991) (lf 12416589991)) (node (lf 12101532535097922191368) (lf 7822338321638029361206) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1071983720075411622) (lf 1103492972534120516) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 29138736029715) (lf 1008900883859898412) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 1026906483658801180) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 123152416636986) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 7305793433487435923464) (lf 2007251) (lf 2007251))) (node (node (lf 14563877013) (lf 7114014731) (lf 14563877013) (lf 14563877013)) (node (lf 135802505322647) (lf 1035922479140782124) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882133) (lf 9150566957436944203852) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162383) (lf 909804097522712588) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 936849888703545382) (lf 1409359877)) (node (lf 12013838499) (lf 8264916047727113371672) (lf 12013838499) (lf 12013838499)) (node (lf 5704884293) (lf 8412670159695316156468) (lf 5704884293) (lf 5704884293)) (node (lf 15101305049) (lf 1103478675124649996) (lf 15101305049) (lf 15101305049))) (node (node (lf 1187979) (lf 83572212318232) (lf 7969930293024530235454) (lf 1187979)) (node (lf 58827831861283) (lf 8855464059666025971736) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388921925) (lf 1080963973643943990) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545429098570) (lf 5460866824533992112136) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 117110136283283) (lf 864790088797028363) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766673) (lf 8486421093999130017820) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898670284) (lf 8412634137495366893632) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121147447) (lf 8191327221019652587528) (lf 8121147447) (lf 8121147447))) (node (node (lf 711654513434574986) (lf 1026926277485690944) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953526453) (lf 954857684774584364) (lf 12953526453) (lf 12953526453)) (node (lf 66526963769369) (lf 8412724220483030745172) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162395) (lf 1071957876316946452) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 891813892698193962) (lf 11074183301)) (node (lf 11611185315) (lf 7084369463003828371480) (lf 11611185315) (lf 11611185315)) (node (lf 1026937276964839556) (lf 8855446060660679245876) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1876069) (lf 1103489671180615706) (lf 1876069) (lf 1876069))) (node (node (lf 1140957193) (lf 810733698323546119) (lf 8191327255104513048646) (lf 1140957193)) (node (lf 3288703013) (lf 8855211860285916020764) (lf 3288703013) (lf 3288703013)) (node (lf 130305886871693) (lf 954868679756480570) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194343) (lf 828744803935240200) (lf 16175194343) (lf 16175194343))) (node (node (lf 47830433718291) (lf 98963160465419) (lf 47830433718291) (lf 47830433718291)) (node (lf 12148170915) (lf 1026906484061798428) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 1035933474257289280) (lf 14698569875) (lf 14698569875)) (node (lf 136905708437720) (lf 8191020978444014092300) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1302559) (lf 1035944469373550603) (lf 1302559) (lf 1302559)) (node (lf 532539) (lf 8855473077860397006892) (lf 532539) (lf 532539)) (node (lf 1558297154224275482) (lf 1080989262411497558) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 6272631657866327261206) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10268844169) (lf 3375473) (lf 7674737344151785357360) (lf 10268844169)) (node (lf 8412526040113556504708) (lf 7527136356769936703512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094343) (lf 981884780365168694) (lf 7047094343) (lf 7047094343)) (node (lf 61029942616135) (lf 1103478677137915946) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1204243) (lf 1116978478823964700) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 7084369465202851627036) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 1117004865827602490) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107185) (lf 747672311913824264) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 13745439023113) (lf 105557411708939) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098977826827436180) (lf 8855247897879028072492) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834406036) (lf 9150611986836148224064) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260675) (lf 828759097855049740) (lf 3260675) (lf 3260675))) (node (node (lf 14966841503) (lf 1035951066443415563) (lf 14966841503) (lf 14966841503)) (node (lf 11732412989545260630046) (lf 864790088797077556) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305045) (lf 9150612004428334268512) (lf 15101305045) (lf 15101305045)) (node (lf 3309887) (lf 891795196571336726) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1204359) (lf 3539277) (lf 7674755351953225105444) (lf 1204359)) (node (lf 1008911880251736208) (lf 702645110525100056) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 13624713411) (lf 9150449850652492824628) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 1103486371437723656) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112710479093893) (lf 3219847) (lf 972888582535184458) (lf 112710479093893)) (node (lf 11879620745) (lf 8855392002071987912728) (lf 11879620745) (lf 11879620745)) (node (lf 99739700883462732043010058) (lf 8855355989767643299894) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454243941) (lf 1103512763743715396) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 29138736029701) (lf 1035922481624170540) (lf 29138736029701) (lf 29138736029701)) (node (lf 1450033) (lf 1116978477548388380) (lf 1450033) (lf 1450033)) (node (lf 6510223439) (lf 125351439925306) (lf 6510223439) (lf 6510223439)) (node (lf 2023603) (lf 882780300735184904) (lf 2023603) (lf 2023603))) (node (node (lf 14563877001) (lf 136347495383051) (lf 14563877001) (lf 14563877001)) (node (lf 9076626847213796245654) (lf 7527136367765052981292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348761) (lf 1026932872340865100) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293455) (lf 6272631656766815633428) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483134469) (lf 3277151) (lf 1071957877524906022) (lf 2483134469)) (node (lf 15235080355) (lf 9150359763266782461976) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 1008905279020646452) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 134699570495500) (lf 1859683) (lf 1859683))) (node (node (lf 1695889) (lf 83568655269899) (lf 8191246189211708604484) (lf 1695889)) (node (lf 96218878664867) (lf 9150666008041444212760) (lf 96218878664867) (lf 96218878664867)) (node (lf 1495239061920104516) (lf 1008906379203444790) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175177957) (lf 7305541231908302716936) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108257235077) (lf 954862082686615563) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174817457) (lf 8265096193911231774748) (lf 16174817457) (lf 16174817457)) (node (lf 1080987069898670224) (lf 9150503900445091135552) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2040055) (lf 5682263784414951669772) (lf 2040055) (lf 2040055))) (node (node (lf 981871590588432522) (lf 105560230330379) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 16711622837) (lf 1026915279752052780) (lf 16711622837) (lf 16711622837)) (node (lf 136903762026649) (lf 9150611997831264501844) (lf 136903762026649) (lf 136903762026649)) (node (lf 3293467) (lf 7969876226739257507860) (lf 3293467) (lf 3293467)))) (node (node (node (lf 73735) (lf 3408231) (lf 7969903260431649685546) (lf 73735)) (node (lf 125905692565667) (lf 819738702179123224) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 8855464075059188760628) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603336999258325028) (lf 134702523777060) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 5435957257) (lf 85765799510027) (lf 972891875701358672) (lf 5435957257)) (node (lf 97318390292621) (lf 7084360458003596869660) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 1026926274868150330) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911055) (lf 675614717875765256) (lf 16040911055) (lf 16040911055))) (node (node (lf 84022336846697872777953286) (lf 1116991672695062580) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 819754100241744018) (lf 9150666010240467468316) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1531272257522516036) (lf 8265123235300205346880) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007277) (lf 6272568601973985820684) (lf 2007277) (lf 2007277))) (node (node (lf 4228112407) (lf 123154362794070) (lf 4228112407) (lf 4228112407)) (node (lf 532533) (lf 819754092120686644) (lf 532533) (lf 532533)) (node (lf 122610245066955) (lf 136347495776342) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211569) (lf 6494019608349008805910) (lf 3211569) (lf 3211569)))) (node (node (node (lf 221195) (lf 3482023) (lf 972874283515314224) (lf 221195)) (node (lf 10847144907794593103878) (lf 8265006119719660945432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047012361) (lf 100062672142390) (lf 7047012361) (lf 7047012361)) (node (lf 108203214782563847118798918) (lf 1103500667370799146) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812127763) (lf 94561892663307) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 8264961085922410414108) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 1026937269984591930) (lf 6375989323) (lf 6375989323)) (node (lf 132507124990128) (lf 7305703361494888349704) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1261056275853262868) (lf 112159514787898) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 34638307581975) (lf 7822239236948668891180) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 1080969471202246720) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 882806691430170636) (lf 3514795) (lf 3514795))) (node (node (lf 12953313433) (lf 1035953267681312868) (lf 12953313433) (lf 12953313433)) (node (lf 12953575599) (lf 981883680853540916) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 8855473108646722584676) (lf 14832803997) (lf 14832803997)) (node (lf 3227975) (lf 828753601236353050) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155659) (lf 3457353) (lf 828755800930730020) (lf 155659)) (node (lf 15100780697) (lf 1080990361923141643) (lf 15100780697) (lf 15100780697)) (node (lf 1581121) (lf 1080962874132086836) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756454942) (lf 1080990361923174502) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1400971) (lf 3473779) (lf 891820490707484740) (lf 1400971)) (node (lf 15503581351) (lf 9150449835259330035736) (lf 15503581351) (lf 15503581351)) (node (lf 5973254153) (lf 864791189785149494) (lf 5973254153) (lf 5973254153)) (node (lf 127008828350631) (lf 134703329247300) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10403111059) (lf 918828891312324652) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 9150404801462079504412) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 7114244154) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 936849886690279432) (lf 974931) (lf 974931))) (node (node (lf 12416393367) (lf 119852807700491) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091735) (lf 864785690750566444) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 954875278302806092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260681) (lf 101164465848332) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3490133) (lf 7969759143044550311974) (lf 1597579)) (node (lf 2885984291) (lf 8855139800492854706200) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 8412634130898297126964) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212121) (lf 1103500665089097736) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 7527046280383705464964) (lf 9060401163) (lf 1071975470918910040) (lf 7527046280383705464964)) (node (lf 96768164659336) (lf 1116976278525362200) (lf 96768164659336) (lf 96768164659336)) (node (lf 120410416455883) (lf 954863183674900534) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121032807) (lf 1103512763877933126) (lf 8121032807) (lf 8121032807))) (node (node (lf 83418980732527781374738436) (lf 1116987274916986924) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 8412580074508629049372) (lf 11879702701) (lf 11879702701)) (node (lf 7584096337) (lf 1117019159478976570) (lf 7584096337) (lf 7584096337)) (node (lf 2040053) (lf 891787499989942280) (lf 2040053) (lf 2040053))) (node (node (lf 50031738724379) (lf 954868683447631936) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107974297) (lf 8486367059599694495788) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526963769429) (lf 9150666036628746534988) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162391) (lf 828759098391920660) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 891803992664358950) (lf 9463472261)) (node (lf 55528894341157) (lf 810731501582188568) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311429) (lf 1116991671688151092) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181459523) (lf 1103490770289606676) (lf 7181459523) (lf 7181459523))) (node (node (lf 1433735) (lf 1026904286984699928) (lf 8191327254005001420868) (lf 1433735)) (node (lf 95668988559498) (lf 7527046286976412385308) (lf 95668988559498) (lf 95668988559498)) (node (lf 121510062301387) (lf 8855464076158700388406) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906480301) (lf 828743704423596040) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136283269) (lf 1008905281637974068) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691421747) (lf 85769021210652) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 8486457142587358347328) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 828743704692031500) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361557) (lf 1035940071326973963) (lf 10537361557) (lf 10537361557)) (node (lf 16711622809) (lf 8855446056262632734764) (lf 16711622809) (lf 16711622809)) (node (lf 136354006204568) (lf 9150666041026793046100) (lf 136354006204568) (lf 136354006204568)) (node (lf 3162407) (lf 891794097059708948) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1237127) (lf 3441003) (lf 972878686393663536) (lf 1237127)) (node (lf 12148056197) (lf 981868287690752024) (lf 12148056197) (lf 12148056197)) (node (lf 126457663250566) (lf 1080962874132480052) (lf 126457663250566) (lf 126457663250566)) (node (lf 1099008066820260036) (lf 134701181108260) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 14026940557) (lf 85770967367708) (lf 14026940557) (lf 14026940557)) (node (lf 130303739076749) (lf 8264952078723155656732) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 954875276826345530) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913457) (lf 7305649318299359805448) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615985488019) (lf 954863182198259719) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387137825643986964) (lf 7822230229749414133804) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311307530389) (lf 8486511185782886891584) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040845503) (lf 738667311682322444) (lf 16040845503) (lf 16040845503))) (node (node (lf 1564831) (lf 131950455947350) (lf 1564831) (lf 1564831)) (node (lf 368669) (lf 8043600170231632674868) (lf 368669) (lf 368669)) (node (lf 999920078253801626) (lf 9150612001129799385178) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3359031) (lf 972878684648833046) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548899) (lf 3260747) (lf 7305703376888051138596) (lf 548899)) (node (lf 12953264273) (lf 1117024657037197319) (lf 12953264273) (lf 12953264273)) (node (lf 12953526449) (lf 864790090273521716) (lf 12953526449) (lf 12953526449)) (node (lf 15101321435) (lf 1103463281693196296) (lf 15101321435) (lf 15101321435))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 909835988728627270) (lf 80999653353768227677749252)) (node (lf 11879637157) (lf 8486421091800106762264) (lf 11879637157) (lf 11879637157)) (node (lf 7047094281) (lf 864791191127326774) (lf 7047094281) (lf 7047094281)) (node (lf 135805189808295) (lf 16443179112) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161240211) (lf 94567328825388) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 85767678803996) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 1117012562409111610) (lf 13893198023) (lf 13893198023)) (node (lf 1666396739890462770) (lf 7305766411889671651336) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 119309428007063) (lf 125353654517818) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642841239) (lf 981879282807029804) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 1035940071327055948) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 8191237151226128269324) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 882806693175001126) (lf 7158066364012550996100)) (node (lf 6644097059) (lf 7084324427007554584600) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 9150503893848021368884) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 1103463281961631756) (lf 15101321433) (lf 15101321433))) (node (node (lf 647185) (lf 774702707851493400) (lf 7674737351848366751806) (lf 647185)) (node (lf 1400875) (lf 8855446045267516456984) (lf 1400875) (lf 1400875)) (node (lf 981896882577490058) (lf 1026920777310191670) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8121098345) (lf 1103512764549021776) (lf 8121098345) (lf 8121098345))) (node (node (lf 117108257235091) (lf 819754097556504628) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460909) (lf 9150449837458353291292) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353741) (lf 7822338327135587500096) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023543) (lf 7969930263337716285448) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 981890281211904064) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184567) (lf 7822338316140471222316) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865689) (lf 1080980466318360660) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293463) (lf 936849887495585812) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 7305703380186586021930) (lf 10000375941)) (node (lf 10773348927599370608674) (lf 810731502924365848) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1026932878448541828) (lf 8412724202890844700724) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504007363) (lf 1103490770423824406) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695919) (lf 1116976279532273688) (lf 7969930297422576746566) (lf 1695919)) (node (lf 26941055131661) (lf 8412490002516081475612) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 1080963973644107830) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030076833839) (lf 7969660047360073564168) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7822230218758660702340) (lf 1026919680415924276) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691405331) (lf 8412724189696705167388) (lf 3691405331) (lf 3691405331)) (node (lf 14295916739) (lf 981890277923536960) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161176) (lf 7453151215494289850380) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14832345229) (lf 116554004594699) (lf 14832345229) (lf 14832345229)) (node (lf 34638576050203) (lf 8855464070661142249516) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1117015860944044118) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 972858890352525332) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1677795333) (lf 3285391) (lf 7969849220534656024624) (lf 1677795333)) (node (lf 125906229502117) (lf 83569997725720) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047012421) (lf 918834384642457654) (lf 7047012421) (lf 7047012421)) (node (lf 1099008066820014244) (lf 1103496269055787046) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1450129) (lf 1035913685262712860) (lf 1450129) (lf 1450129)) (node (lf 1062944631225090188) (lf 8855247889082935050268) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 1026932871938015290) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792662138928) (lf 7305658325498614562824) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 819742003801809030) (lf 1026920777309929483) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1098979476296319140) (lf 8412526040109193527340) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311307415701) (lf 8486529200181396406336) (lf 119311307415701) (lf 119311307415701)) (node (lf 15973728446) (lf 7453250294686092181516) (lf 15973728446) (lf 15973728446))) (node (node (lf 14966579355) (lf 1035947767908483083) (lf 14966579355) (lf 14966579355)) (node (lf 96111964126363120197550110) (lf 819754095341912116) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 8486529217773582450784) (lf 14832853205) (lf 14832853205)) (node (lf 3522871) (lf 882787997316579350) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 101166076461092) (lf 1204357)) (node (lf 864778000343957648) (lf 702645108646051864) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 5033730115) (lf 8486367063997741006900) (lf 5033730115) (lf 5033730115)) (node (lf 14967070879) (lf 1103475376321282056) (lf 14967070879) (lf 14967070879))) (node (node (lf 95118293082253) (lf 3506553) (lf 108864000032838) (lf 95118293082253)) (node (lf 11879637129) (lf 8265096191712208519192) (lf 11879637129) (lf 11879637129)) (node (lf 12101532535098593280008) (lf 8412634131997808754742) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1108012517094375590) (lf 1103496271069052996) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 46730922074131) (lf 1026915279751708683) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226791) (lf 1035913683047759900) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 1080987063388209210) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 7674728314962298044424) (lf 2007219) (lf 2007219))) (node (node (lf 119307280490633) (lf 9329000506) (lf 119307280490633) (lf 119307280490633)) (node (lf 7010591510958326464662) (lf 94565114003500) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603545) (lf 8412724216084984234060) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211535) (lf 7969930265536739541004) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 972878685722574886) (lf 2483101701)) (node (lf 15235063971) (lf 8412490000317058220056) (lf 15235063971) (lf 15235063971)) (node (lf 6778626117) (lf 954862084163272756) (lf 6778626117) (lf 6778626117)) (node (lf 15101305041) (lf 1103489670241091596) (lf 15101305041) (lf 15101305041))) (node (node (lf 1187975) (lf 918817895927611416) (lf 936853183077679166) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 1035911484293300248) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1116992771199778870) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545429098538) (lf 6051162634893771505672) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 99516339658901) (lf 918833285130780683) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607917) (lf 8855355975473992138780) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008921229322190992) (lf 8486421113790339317824) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798679) (lf 972852293282758664) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043492070650799079562) (lf 1035933474257109003) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288703129) (lf 8265096202707324796972) (lf 106115288703129) (lf 106115288703129)) (node (lf 8120901657) (lf 9150593983432754987092) (lf 8120901657) (lf 8120901657)) (node (lf 3195163) (lf 7305793440084505690132) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221666949) (lf 3506533) (lf 972878685991010346) (lf 13221666949)) (node (lf 12148056227) (lf 7822239225953552613400) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 9150593965840568942644) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 134700510019610) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288473613) (lf 810733703893778460) (lf 972886378143219782) (lf 3288473613)) (node (lf 26941055082509) (lf 9150359765465805717532) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 105558888153146) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192058031) (lf 7305586267904576503816) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 30238650343447) (lf 98965375500340) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 8855464061865049227292) (lf 12148170899) (lf 12148170899)) (node (lf 981901281160872082) (lf 105560230510656) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136905708437688) (lf 666609717644263436) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2080595991) (lf 1117009264881107028) (lf 2080595991) (lf 2080595991)) (node (lf 483381) (lf 9150620983040286703660) (lf 483381) (lf 483381)) (node (lf 1558297154224209946) (lf 1117018059967332438) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260715) (lf 6493992586751244533782) (lf 3260715) (lf 3260715)))) (node (node (node (lf 684626317392527492) (lf 3408241) (lf 7969885249331675054128) (lf 684626317392527492)) (node (lf 1368103) (lf 7822284261949826400280) (lf 1368103) (lf 1368103)) (node (lf 5436399625) (lf 1008906378532044854) (lf 5436399625) (lf 5436399625)) (node (lf 61029942616103) (lf 134702523826218) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1543675923) (lf 810742494416699403) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 7527091322972686172188) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 116554004594746) (lf 6376005711) (lf 6376005711)) (node (lf 132507191877809) (lf 6494019600652427411464) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48929945346069) (lf 105562444922938) (lf 48929945346069) (lf 48929945346069)) (node (lf 1098979476296204436) (lf 9150395803058917769260) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9002984002601856041108) (lf 1035933474525855808) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293443) (lf 7305703363693911605260) (lf 3293443) (lf 3293443))) (node (node (lf 10671595673) (lf 1117015861950873696) (lf 10671595673) (lf 10671595673)) (node (lf 106115691372719) (lf 918833285130829876) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305037) (lf 9150621011627589025888) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 7969930271034297679894) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 7969930278730879074340) (lf 1335431)) (node (lf 1008911880251703440) (lf 8264843990133075312664) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 14161584323) (lf 7822338320538517733428) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 1103489669972656136) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112711552835717) (lf 3416479) (lf 111063023288394) (lf 112711552835717)) (node (lf 12416491657) (lf 9150539907251877609496) (lf 12416491657) (lf 12416491657)) (node (lf 99740291179273090748661770) (lf 9150503894947532996662) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500755045) (lf 1103496271203270726) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46730922074117) (lf 94565113888779) (lf 46730922074117) (lf 46730922074117)) (node (lf 62126769446957) (lf 7527136358968959959068) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510223437) (lf 1080989262411497530) (lf 6510223437) (lf 6510223437)) (node (lf 1859795) (lf 7453376393276635529224) (lf 1859795) (lf 1859795))) (node (node (lf 14564139161) (lf 136348770959418) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651826838) (lf 7822284272944942678060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901719) (lf 8855464088253328293964) (lf 8120901719) (lf 8120901719)) (node (lf 3326223) (lf 6493992585651732906004) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 7674728331454972461094) (lf 4630618117)) (node (lf 12013887651) (lf 810731499703140376) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 1026919677798563892) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913040483) (lf 1103472078591655956) (lf 6913040483) (lf 6913040483))) (node (node (lf 1302667) (lf 83572212547608) (lf 891820485338775620) (lf 1302667)) (node (lf 783720904639398026) (lf 6641602571436743295004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495239061920104460) (lf 8855446061760190873654) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175177933) (lf 7969624018563054534664) (lf 16175177933) (lf 16175177933))) (node (node (lf 117110136316053) (lf 98961818288135) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686353) (lf 8412670146501176623132) (lf 16174686353) (lf 16174686353)) (node (lf 1080987069898653840) (lf 954868679890862144) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16712130791) (lf 6051198665889813790732) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 105562445267008) (lf 1286173) (lf 1286173)) (node (lf 136901614280857) (lf 1116987273641639980) (lf 136901614280857) (lf 136901614280857)) (node (lf 136904298930329) (lf 1035944469642133588) (lf 136904298930329) (lf 136904298930329)) (node (lf 3326235) (lf 882786897804951572) (lf 3326235) (lf 3326235)))) (node (node (node (lf 188423) (lf 3457383) (lf 909820590197129258) (lf 188423)) (node (lf 125906229436579) (lf 864774695634288664) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007486173379) (lf 9150611980239078457396) (lf 127007486173379) (lf 127007486173379)) (node (lf 1603338648727093284) (lf 1103489671851704356) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 5436219409) (lf 85771235573788) (lf 8781623070961850581072) (lf 5436219409)) (node (lf 130304007577771) (lf 7527082315773431414812) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323533) (lf 1035933474257109050) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 7305604282303086018568) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517438318590189256710) (lf 1116991671687872523) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 6715425585324827770924) (lf 1482805) (lf 1482805)) (node (lf 1531272257522515988) (lf 8412697187890150195264) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007261) (lf 6493929530858903093260) (lf 2007261) (lf 2007261))) (node (node (lf 6375596055) (lf 125353386082390) (lf 6375596055) (lf 6375596055)) (node (lf 532525) (lf 7084369478396991160372) (lf 532525) (lf 532525)) (node (lf 122610245066907) (lf 1117024657037197398) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244337) (lf 7969786155846221561878) (lf 3244337) (lf 3244337)))) (node (node (node (lf 352267) (lf 3506545) (lf 8781623053369664536624) (lf 352267)) (node (lf 10847144912193109417990) (lf 8412580072309605793816) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5973352517) (lf 1080963973643714614) (lf 5973352517) (lf 5973352517)) (node (lf 108203214782563847118798886) (lf 134701583761450) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10134659219) (lf 94567328596012) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 8412535038512355262492) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 116555346772026) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367919390896) (lf 7969786148149640167432) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1261056275853262856) (lf 116553870163979) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11437512784544503578646) (lf 819749695953223724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775720983) (lf 1116998268758081600) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 891813890684928012) (lf 3547567) (lf 3547567))) (node (node (lf 15100797081) (lf 1035953265466703883) (lf 15100797081) (lf 15100797081)) (node (lf 12953575583) (lf 1008905279020417076) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 9150621013826612281444) (lf 14832738461) (lf 14832738461)) (node (lf 3260743) (lf 891813891624452122) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p33617 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1192233c06b08cd48f639f8754a28b108c8a2523b809a44d2876c06921d948e618d91da8fa71f4c15c52378d861d8a0c1c183246b03fc0b6c06702d9473e06d91cea4671d8c36183b504e948c60f2816f80ce05ba90ac06703ca48528ddc6c705d51f568dd87d4a45f1b1c27251398c6244e2916c1732337011c032919a88c7007401584628f7701f43dd522b8c7214f2914c6350ec5489e0f4862f04314896317821a88d301ac23447d781e214f23ddc1af05761f5c3dd47f581e214e23e7c83f0fe91ef63de87ce90231fdc40847b591361ed2911c07b01ae0b5c01e808ea32700448c987cea44300ac229521f8056005c228521d83ca034290dc1630221441e0439106a2270134889427d80c209f290cc3d916111e6e074807780ca01da059c79b0165485e079850901a148560c28168a42703cc908c50b01a1483e8e58092a41b0cac06847a590de1e92905c07f23ad482633e888310b91e5e059880d0f2d46ae20c91aaa36746cc05951a185fa4682903c7fb101b22744065205810e0c2406844ad811212b2901c0ef01a146d605991b502bd12c604484b0a40301a418580d0a3ff09341ee8320a3fb0df400051fb86fa475a8fbd1f7096147e60198092a3ef008406851f581c603423cfc79f016546ae35984a28f2b1e5405951a5a34a09f2441c89f11061c3a000c05d000220fc3e7827b001a000c8d5400180ba1e243d78000a36746cc13f47d9907e1f6216dc23305b547ce067853ca3e3019c0f9816a90071fdc40151ef8fea1ef641f87bca397472c05951ed8f2e02ca3e6c3cf01661f340d551df810e477a16dc08705b60b128f5c7850f1d0ade1e782b68bab151c30185d4a3d301fc15b51e787ba47961ea8c04a3c70f5c8f0c3dd19c11f5e43787d6a3bf08e418882c6a32720fc3bb51558a8a16bc8c9477d8efa209a29fc53f0c4120ce44f88329123224c448479d8f3a02ca410c89f10411f4e3e9915506414776147839890f7038c43d51db8a1a03428e2c0e123894766115867b05011f2e44587ca8f0b222c3c251cf80c2473a8ebc05f016646d40b051d59a4a0f5c63151d381e218e410f51d18faa46ec19151cf806a01c23c6c89d0f191f6e3ed8322a3531c3c8d4884ea39b22743ea51b3a3661f2a8e1c0612385472e3ca889b0f15472631c8536a38f035c16b8322a38b020c02380a28f331e6405947fd91161ff28e1c22b04f9470620c858308b9452e024914a800301c4000815ca37f023c19091bd8f1a46ee44e87dca37302248dbc50701a11f863f080b28f57222c3d551b58f5646ce44587988fc31e6c8a3815c8ef31de43f0487b8106072c43d47a791361e9a8cec071016646743c051b190de1eea8d7c1d702b91ede44e87b6a35b021c1898233058d1f363db889d0f2d06e604281b88f5b1eb443787cca357057403887a711361e023d1c89d0f4546a64508880a347021c8d151438112450a8d3c7790f9d219644f8864a34b1f3c05987790f39468e18982c2a34308ac13d519f86421f6e05987db233b226c3ca487b809e028a3bdc77b10f5466e0708076a33309a48ae41bd810a06f23f7c6d50ed51dfe2d885270d5e45b211ec77f0fdd08ee11d823d0e49465e39e87578e4e0f0c3ab519587b62b3a8c9c55f2323209c3a7877d8efa225a8c7c7310d4e1d2a3f1c89f0fc546263969188a31b1d0439383af0ead462e39b845b0b0d46261a98370a30f2e941ea8b92a30b1c9c3ab47558e4e1d528c1c235005d4606411855e8fcf22843f3517f82b60dfa442c8850e1d208e4498822a2fb1cf43b547b38efa1eca3f8c839109a1fc28bdc81f1063228441851798b0e45de40f8829914220a28bac6530e490cb61a0832d01a1194e014802b0ca545ce39d859d02b6162215fc313057d45c618882c0a2df17ec361844309c945b63a5916b8c3e14fe4488893108d14d629a80bd0a7d45a639486670ec215ca8b3c59322cb150c2ae5163802e00ac226515f8bea457a8b0c5f722bf086c10c81e7082144862119120a2bb1cb41da836ea2b7060407f8148a2b3456479784751e4545668a68f3308f23c828abc3230f8f1f1c8aac89b0fb5454e05c80bd0c31454628a81f30c31453e05e80cd0431453624584731e4d11860358460a2970194074819100ed45263ff914790de1eb211bc0c3019200ba11ac235046e1c928a2c06b0a1e11828a1c511096145061b68148a26701940789132a27f03a40f28185042d44f628c80d0a27717dc27551398a1644de0f486188eb71cfc3ad513581d20194899c19d00ed44c60ca85caa25f060407f814aa25b17dc2774221816e031410e421b844202e410d512b8d8e1d8a894c7270e7a1d62893c631224b142c29e512381de0d0a890c0890a1e12a288fc6370ec544763148762a2371cb4134866ea223022420e9110a233142488bc06b0836118a88ac5090a79444e03280ed00ed444626285070951443e2848460a21b09cc12f802ea2171cd42da874ea21317fc3b15107862a0b0a882c239057d440e3a6865b2203223c428c89f10a143fe38a90fd8d8e43ee2fb8762a1f3126c2ec50f78e66168c3a750f58e6a1d3a879d0f307aa0f8458d50f3965a0f6c67150f18a9e154401750ef863e1bc2876c23906220a32875c6030a8e174a874c5990a3e438a873c59f0b623542872c5210a4e3662871c45b0925) (ReplayFast.packedGroup 6 0x4b544e392d7907627d43078a0525ae219c448876309921b0c31d89ff0b1e1aa43a552d7a58a48dc4ff52d5810201ec968c521097d4af641d89f50c1e15342f1876d0ed20c6c28986e0932301f404085d90a8e27924b8c07d010217b42fa89ef1002275241dd2bd25a625c403e808100fe20ec436886b0fe6206c41c899113de175c2ec86010e1a1db41f483d29323020403d85f125a2271a41dca0512e201f4040807f0d721aec365870b0ed21dac30083e925aa27bc2eb883b0fe60f4e1e98990a5ab17cc47883db13214b4e3b1872d12a20f5c4c852d18a3e12fa967c819106d4b3619b86fea57b4af450392bf8d824afa965c23305814af695e92c6a593020403d92baa58f4b1c4ff86c5257d4b1e50292c5810201fc95b52bd810201ec435881b257a4b0e36392bf92360f644c852b99122219a4b8c97113ca1cf4505859b0e5e020403d89910e9e223c405886525720f6495f8a06a5830cbc20852bf92361b1c95ec9c72577148c25f497193ca1cf4505859b0e5e1c4403e92bb13de17544b88834a57726443b185f307b623c24b8c8910e9d1fc603e808100fe1da43b586010c1e0fa41fd89ef13ca25c44c8854706960f4c3f885daa573020403f86bd13fe281495bc6410d7520062a285d88ffb018440087fd234e1e64004827ca3eb020c8fa52b58be217a2959c05301490fd61e783f4a4ff12b4258841d22594846078927ea29307a40789210910f017c2c1888722920582958c04701494abe36384eca55b04340da415d83ba0df40ae52ab8202078c0e381b4a55306d40dc810f0bc50ae6165822705714a7e94f887b0396013c17282e3043649d4395911ea54f15fc0b0438382da0e0c88752a583e205aa951c6330ec54a8637b853c8d13173430c46838d061a2439246f58dea0d0a94fc40f01de21ec0e5804f05ca0b8c0529275253b17ec94dc72b0ec54a662fe8762a52f0c341a1438b8e8a1da21c1c3830716109e21384250e491f3603f82ff0f994a1e0e78762a3a3072c943513fa3a244fa94ac84d106a174a949c6d90ed14a461a9836ea51f1e0427b8794a51b106c887528b8c62087a944c187042d10262048404a49f0bf4115807f00c21e643e5924ea50f060410b521d80ce4872942c4b301211be637c8762a50703540198070a50303bc29b85390df2447a93fc631043949f60fa8404a4f71afc3b15279879e07640d55213861a07d4909513d83ea44f293bc0eb00ed49d60a5815302060dba939c77b110148e60f88067247149c60158460872b46ac228438f872a0e3c392526f85ee19dc37386d0a27b0c6c89e526d8a2a119a935c41b24d314542305267830e05ba932c5090a6d498e20d8460a4c319943b1525f8836113292ec02d089d496e3938762a2af0bdc33b86e722ae09f292cc15f0f4e1e8292bc58302c149560988257005d494e2ad8126a4a3490c20247758f4a1dd2927c27b249b0de4202524b83e205ba173c2e70ec549262fd8762a48f08d413a51178a2e445a922c04b00ed490e18d8768a48314242345217819e1012907c31b23f3145c06851d1843e17e40e942b985ea474415c482f905e1c3a3c2c78500e1476607384db014d470620d8450a37f03c410c51b38bee08728d5c421083e1c928d2c05105ce138c053516185ee457e06b803d05ae22828a6c0f10a6d0e7e3e5827a872f0e5c38e839e8fa70bd43e948a180f646fa44fc07b241d227603091a4913701848d94893809201da15bc07f056d222e04091aa8c171414305488980c64762443c4fd238122162ff916090fb17f48af487380d6485a438c07b23f121be246914c80e3017403841ab80fa06aa13dc06104f5024e03d8092812b01ec04a42b980fe0ae20d6c07d035906be03e81ae811f01ec047449f8102127a22ec06308b90a06030828084ff018413f416180be05820afc05f02bd057602f815c893b020424e44a181021282048c07b0121214e29184bc857701fc15d44a38102128a426c893110920b6449882c8fd7224c3f548159126214a405c89f10291f0e44587c28f2b226c3ca477191361dc23fcc89b10151fce3fc87f28fcb1fe43f2484b909a212a41cc84d107120be426882e904f2134413481b909a206a404c84d101121a643e886890bf21f442f481990fa2062403c87d100d215643e88548eef22843bb48639142218a42dc8a110b51fde3fb887290c31fdc43048418fee210241fc83f10e11f1641f87c4907b21bc41e4773913a1dca3e0c89d0f811c3e444870e9103221c387477791021c3a008c77700211dd63ba80108ee71dcc00847718ee200421f7c3cf03b20bfc1f7523f86260b1a8d0c061234146be07e805f235d45c60439170857f021c15f475b8e4e1d6a887c06b221d44560769114a24f03c489344a9811212a2055c0830155029e04180a68cd31ca433443738e5a0dca1bac72d06e912ae04484aa895f0224257428d80d20a32163c087058d0b0604382c08587021c1615105810e4412162c087058915d6395857482d3019c0b4417180ce05c2052c0830149028e04180a28153020c054416b80ce05aa333c7290ccd19be394866e8cd71ca4335466d8e5219b22bdc72b0af515de39585768ae71cac2b945798e5615e21b8c72d06e10dde396837686df1cb41b747598e4e1d620dbc085036d06d604281b4837702140dd446580d6)) (q (ReplayFast.packedGroup 6 0x23fc1f388df041a262c44b884b0b624e049c28984a7030834310898aa61300940609383051a4e0406180b526114e0e19e8899116223fc152938b04d24e0a9c5c89911624d6c4cf88ff018602d49c5899327024c2636a874313ea1da435f9308a717263c19e8083010e1a7c9c4d0591f0e0b3c83453858c02180c9b18988916322c49ad93708fdf1d0c3f74f6b85ae3daa9c0c33d0daa1c029bec5210dd94d8e04480850be6179a9adc89926b31cf48c24fd38e7e4612458c3d91161256e2fb895a9f031b2c3b7492f8e1e2456413855c92231af43b1490f893643aa485c5ff09d523ee19e870291a709a4390915c9163226447d88b11216234c49749078bda4df2469c735041a2454469854526c617cc48848d38b4e022404180850e9e223c44b88211096157c2ae81130c4a074c2ff8907097612d47c048b191f622649ac935b270a4db4488808511624e0446981a71fa6056c4875381810602140e9814527014e169ad8083010a0f6c469813903a54d6e2fe892f87b6234a44cc3c326b64e1444c892f076a4e061eb88f8a6c7022404285410a8a17a4488495b8d7e4e02497c32f26ae020c04382ed05d21b1449783b507ae256a497c243076a24bc9b5888f10a20f5c4ab9363129d24be39a892ea6d71abc3a6510b84ca0ba244cd38511fe0f0c9ad89651132442c46f53578106021c19b9366a2170ed49ab4899841a4dac4c582432712044c1b68933068e0d9c3f2889922160f0445a53898106021c04281d3081e4e1e3b082eca70b0f641da938387c624ca9c0c089010614bc275537f8c82196a9bec089010a183c2f3537b8e420dd29bcc49b0d694dde24d85d2a6eb16a49b9c5450abd4db604480850bde4db28bfc73b22fd4d6e9ad899ea6e30f64493536f89361aea9adc3b526b54db62a685e8a6d7020c043840f05d14da619782e8a6cf1b041765365810e020c19782eca6c71904354865aa6c30984177423d8e6a0dfc3a7823d11314d7e29e84ea925f0f5c497535d87aa27029adc3d712c14d6601180bf02e14d5e1f28932a6ab014c0535353847e0904392520789f6106422e920709454d4627f84190cf611729a7c08109fa1e529a6c30303c21e629a5c22504994d261db813b06ed4d1e077934583ce03429a1c0ef268307a4068533fa116120c850533d8a2e119a99dc1e7061a1034202506d881e102c83653399f0e00ec7d953379ade4cd61ef8bcaa667190488153318d52197c997d1010e994cb6320865ca65743b41535329896e12d47a55327a5721ada992c6ef26471dec44a53219046219a98fcbef07ba323a98ec63f0c8a331298dcf5302f23cea98cc5170ed14c5e07880e31ea14c5637486b305714c4e01984b701214c462e7849ca61f01540a7530d8d1a0a320d5c1d701fa06aa985c30d08094c2631885368f0b1e143c7528581aa00cc90886310a6e06fc94252538086494a983c08706260342982c0db00e14c0e07b80fd1e7946d602f91b4a603016401751e9866a1b1c04c82ec8fab0bd419087d523d14bfe8de8322a5fb07ac0838170a5b3143c96c52fb83da0c4c20243a98e820ea43ac52f98c3e211442388211122158c2af846f0e0e1d2a97bc1cd0ec54bd61e292f38b7a44a2978cb0d07c23352977c63f0cb54bb62a185910abd4bae1e19128a5d304dc1b852e784c20dba972c13707760dc2971c13f076e0dc2970c5f50ec54b7e2fa857282a704040da414d82a6005c0a652dd8a9a15ca96dc3c50eb14b662118468a5af196496ac81510cd115635e87028897112c00d8454a5a70ef41bb52d189a21152963c0e7014d4b0e390866ca57f17bc2a68574a57b208442886590e1215728c0c54d0af1281e3948762940b09bc1ba49ff876e0dda4fac33d0df927561348376938f110c33649b78e5a1d8a4b8c64d005d254603e8081100215148c088349237223c3a748f18e5248da454c64d0c9600ba41dc5a70aba10bc277881d8a3618923f8c54d0bc50f4e3f892d307a620dc43492c68fe320741e98837103220ec4fa808100f61d842fc85f70bea23c44e389d5098210bc21d89ff107627d41f083e707ca26dc48d89510fe209bc38c866c903b0f4c41b88690d962814040807f0d710f4e50388f107a620ec4fa881d115201e495e87690e2225c295ec6db0db227ba505c6db01a1281e4b8872d07ca25424f7c20b03f603424b8c3d3107627d44b892bf0ec527960a28374932304e42ba481d80fa0204300860f13de27942a385da87a7281c41d89f512e2020403d807f132227bc30792c3138e0f4c2f1871b0ed21b2c50286b90fe721ac40d92d087a74b0c4e392bd13aa20ec4fa860f140e020403f8a0507a61b2c28986b90dc2219c18d88910eda1cbc39e89e5141616543a743d380fa020403f87690ede1cbc39e83e913ca282c2ca881d0fe61d3c44788650d761c2c1e9486d84d20dba40ec08100f601fc44c881d10da1d2c25f86e50d714b0e41d89f50c1e281c96185e325ae4b543b452d7907627d430792c30bc6129c50386e106361db496ac7110e5e1cf496b8a0aa58720ec4fa860f0e361db43b4831b2586129c37052c3907627d4307871b0eda1da418d86cb0a824af44ea808100fe281437086b90a1a219c31d88230b1e157421792c309c94af641d89f50c1e281c395854d0bc64af4397873d14161abc3a6888f1016) (ReplayFast.packedGroup 6 0x14dc121806900ca0aa49ed9435287706642e5872b27cd27f635386ad13f950d603294350ec638ac23c8e26a86b007400985fb0bfe50d4a1cc01d0026053c0a594338e5a4422a16c51d27b60194a19942d1e5d50ce032851d1e0e4f6ca1090719e2e11bc799503f8332031405b8069207e500410c840f039641c420381bf22c23e2a4aec80d0f9123ce2d885a50b66275c467813f027225741f288f2a7d3032405b847b27d24372831d06327b650840cc85cb0e5615b4a1c847128664312a1cd3db0b961cac0359437a1a650ce9f28762a0c71244244847d20c5507e06480b700d6433c9f4d3dd0a79418e06480b700d64fa234cc69920c6147406480b700d6507ca19849109124fa69f48ea12176507486753e9a7b601aca1081991d2642e49f485caa86b0eec0a85433a7b650b403590d327ca3a949ed90d703324f9c2e5541f8d32418c28e93db019202dc238847d08f6507c8648e9b218a066429b93e52492172aa0fc47b27b6418c34c942108fa032405b851d21ba14dc26b93e51d621d8a34cc51d019202dc34c847108fa4fe47e68fbf283b14dc9f293d68d33147406480b700d63f047238fc70a6e4f9424493d71f6d1a5634c87190d29500606280b728394fe601080130e561ca42288e44a0c701ac8318fad08fa3eca831d3f9032a418a9fcc51d019202dc03593bb1d1a424c85084710a6e4f949eb908aa7774f6ca16508fa11e124423d9096a0c74f6c03590630b95423e849847d214942062e090638ade415682a848908e2425a82ad08708fa42323c4c6f9055514769ed806b00ca507c9fc8f05091a5004849851d1f5a14a62b785c08a3b4fe4035941f00ca3c142469093280242540338fe300d240c428e851f0a52149c9ed80c5022605d401a80f728661e043c187890f4e1e343d1877902ba420482a8f7f20c64eec0df81270ab21702831c06700d63f8c0349031016e016c009906305ee0c8c16480a70146134484780810f2a075c0e48ffea0ab01940358f05006a044c0628067003e024443881bf05920afc9dd9055059e418aa19c06500d63c1401a80671fc605d4038542b89c61d8a9fcd41f28564fe40cf848f091a01ac86b53f9a86650ac241848f091a507c9ed80c9018a01ac03385c927f23fcc7e1861902ea4afc46788bb11721d443be9166a86750ac247848d283e4f6c03581930b92435aa18c48f21ad50be32093ad0ea150ae9ed942b285b16c42cc89eaa857507c032806b1e46067c035941f00ca3c8c9ed85c8a8531b1c05084eea84f153430c53c3844a4f0aa12d3db0b81507e23b847527b60194a0f8f0ca847008400986bf0d7a113aa10c1990ade172aa0fc06508ea11dc2398f37033e17229eec74327b950760cf821ea83714fc3a8541983321722a08c0c900425042a0bc41909395056062801d221206daa09c5ef0ec5504635f84aaa81f01ac0328f0508ea3c32a06c06b00ca3b4c23a8eca8e830ecc3a0540b80d6019c0328edd08ea3b5aa04c6bd0ccd501e31f8658a80b150c8c554038be226da9fbc8c327ee147c35f88b6a80311dc2419086a7ff1b143b153fd88ee11d479c53fb8242158a9fcc06b00ca3cd423b90d4a7ef230c29388cca7eb0f1c89453f38b4a164c4ee53f1a7e216842d989dca7e3230c2cc88baa7df1cf43aa53ed85021eb40b048efa21223ba9f5c1751fc94fa69f293e78ada1d8a9f2c0c9016e14f435f8536a7c70f0c10f47418e8246129f0c7630026007c36186c704e94f6e9e7873d0eae4f6a9efc6bf24914f7603580690daa1a629edc0c5016e087a9ecd3cb08a14f5e26b876291af4f2c46348ab91ae22aa9eac5f30ec54f4e464845b11754f46362826f25860dba9e7c73d279b0f1c8c253cb80d601a49e4c6490d2d4f1e39b882f23154f162a1918b0c3e20a442153c385ee22725a7cb430b362d3a9e0c225277f0c1413e53bd8a2e11a29ddc0ef081a087410b862f03454ee63a2876a8bbf177c0de53b78b9e06ba9dac1d701fa05829d9c42b0e494ec60c0816aa75f0bf4140510580ae113a684c30b05ba441259fc72d225527a6289842b0955238e399872f0e6a1cc44718d5907aa342249dc869106d238e65a8ddb07f64e74309876b0dbe18444f489e7042a0342459c8b311c628840908b3e91c704640918a989167292c574811b186922ae45588b9024622ca46bc93b11ae0484471493b8236046449d53ad911e214432c53ab8daa4ea63a18768a74f1cc43a553a58a9e113a385c70b06cd4e8e21c93a18c8219629cfc3a723114e763a283fb0ed94e6e21b86ad0cb14e660f39306a72f1694355939588724af29c9c4bd2723206c42b52d78c824b5c35a538f86ae04d41ba538d8d9a191435a53698d8e02841765221802e48824c9c5bb257d259602980aa91bf3bb48178471206121e681290330d6640f242cc81510f11f9645887e526d24d5c4cc889904ca263c354869d133e3f4c4c947e592ca22c40418087010a4da4121832f04c209941768933131e1d841a389970c82196c42c87e506ce0f9408981d311bd4da64588083010e4da29c5d38311614e1604180870d8a09bc17753838106021c197938184c20ba29adc26106ed4c262de8758930b10bc2bb48b191624d6c4cf9309133222644b2873511fe26143a6874f0d52263c1f383e311be24cc10689d5131605142d38980930b))) (q (q (ReplayFast.packedGroup 6 0x3c2470d846d0df23c0c29e911da842447a863c06b211d3f160358fc5218e11ec23b90a0a18f424c2469090a17b01ac03294272535147628e822e9e37160c4f386af13d53b4676890bb092242fa768c4871da11476035851d20c642f44f9c6291d42121c749462988e211f423d90c88a3b18043b180c9018e031405b8193081e087c31d92810df21b1c1a1422f845e14744f98f1b283e11dc238847b286244748638629218150c678d941f13e650c2a1dc22b113950c6238847b286e50c4a135437a0c63a62a18c47b08fa11c43b194212191509e23d847d08ee4372a0fc9f31e3601ac34c851d13e63c6ca0f806b0c52509ca16cea121ae1224a1290baa3870bf48e154279e361244243851d13e6507c314806b217e3a94a12c7632843032405b84d9284614e24ebc59f0b26275aa0fc06b21aa124486c541980d61a629fcc1dd23f93c6e4f9806b00ca3c6c8ac8f2700d6019494dd1591e6e01ac032915908e63cca478c021002623c288ec021002615c42fb844c9f8b01ac0328f051e1211cc7834f1b8a3a27cc78d80c9016e01ac0328fc50a724a6c9fc8479090a388488e8f14a7f34a6ca0c93f8a83b1f043ee5419a0c602dc0648539223b508c88e53f980d601949f4cf2708da3c7294dc0b7019214e431480651c4e01ac79187631e6e508c2378f18a12b1b043b14fc593e601ac03290952536227e7e28f2288b30bdc11282d7113e024c22c878f27771f2c13e529ba12a4926035806524923c542428f26a493019423684791e3942f603580651c4e38842368e1ea12b14744f98f1b09b24474831c02100261cac39484509e73008400984d70ae2113278dc06500d63c9479a84791e7127ce28e822f00d60194010801313e6418c3168f0b1e4a066479c846f1e3542062b79248a0c727cc11780650042004c84090951e623c2c23581991e37418c78d5095845e14744f99081212a019431390bd08d64a6c0cc85bb1c363c0c97ccec30ec549269249438a53701948c78f1d249315bc76150c3803a004c39690c2a31f26dc00e80132536053a861c72b029d42f684089f300ca08bc799909580ca0084009847508de3c5c4a38f06a10327cc117806b00ca00840098f211e0a0664840848120c63c52840c9f300ca01ac79349f38a3a27cc2388489090601ac840862d21b14206035862f21a127ce117851d0c5e27ca838c48f217d3b0e010801308a21b0c22649f38042004c4f984771d860654831c56f11e31144478844c9d8718e486149f380d6008400990bd212a251e2b78451089a0664478c6c3287123b6010801308a223c422645298d86442228ec22f128e147447693db00ca14a4a0c89f19e1a11bc78148eda7b601ac23b9063210114764a3851d11da274623b847d13e24fa44f948ed93a214749ed89f700ca3b0c4f986a711da3cda761d3db13ee032405b806b00ca27742cf8f3727ba14f48ac49f188b627724e8c9470a3a4f6c4fb806513a216ac76189f11f8b3c642378f3693e314749ed89f713a216ac0328ec3128e01ac2178fc522b227c27e2c0c9016e14f403480651de63cdc9ee867913e53b0e28e93db13ee27442d5894708e211f44e889f19d861d424a3c51d27b627dc0358065128e27c44e885ab284a3c8c85d8ed18912435a4f8c947045e01ac4f88ed11f8a123c83190549f8b3b4411789f10ada1cac4a38fc49fa301ac8694fc580d642fc24194369da308bc4f893db00d60194a0c8f0493e301ac03289f111da3c8a4f8c9470192031405b806b11da435485d8483219e14dc2fd94270ae5251e28e93db13ee08bc0358ed113e2251c28d93db13ee01ac03289d10b5617047e249f18a3a4f6c4fb89f113a216ac2e093db13ee01ac86b941f0d4e27ca4f8c51d045e4f6c4fb8ed100d6251e2b7844313e21ab486b88ed8a3a4f6c4fb822f0b6e230c09c813f11da0f944a34ed1819202dc03580650042004c29b844d0ade3f4476886991e413f4606480b70a6e0084009844d0ade01ac0328fc58d323c8a768c06b00ca21ba34cc699091a50c234cd0cf0922434a117c06b00ca08bc76586991f823b162478fc69d87223c479c8210ac51a66117851d00ca01ac7658fc5019202dc7e384911f8618b49ed89f70a7a1a9c9ee89f2845f032405b822f08ee11c423e847b27f23f3c7e68fbf1fa218b4a0e422f80ca3b4434c822f27b64fc42e48ece845f0194479422d845e08b43bb4a098e9627f63bb888c91e718bc31888d79d9e11cc766469980ca3b440338ec31d8e14740cf8ecf08e61604766863113b9147606480c5016e019430d851d0d324f6c47988d71d9a3b44767853d0a6e170430c85fb0a9a15e4221806500d23b140358ecb1da64f7433c89fd1411235e479861b27b61a6428e806b00ca235c7908f0527ca50ec79148f38c364eea46bd3db11e6147434c942d11ae463c9ed8065249250842e5856d25f241c2a1ec46f1e2d4be69f2929aa493032405b8065003a3cbc7138ee90a6e4f941b69249261d463e46b93db0d3201942e48f0891af1a64032918f11ae3c328c7c6990a3a4f6c06480b700d201940cc8f2f1de6463c29e853708de19e478c93dd14124be44fe844313a5463e34c80651e6d235e03286991e124f6c23785291e052326467874f231e1d4439788c90d5a235aa16c699285950d63248668a85b50b49f280c9016e) (ReplayFast.packedGroup 6 0x1bd41178ebd1c4202dc00987a3014a028c363876300d6019426e84e11e4211fc78a47a380ca01ac0338ed702ee03dc0eb815f0f521e8c1178ebd037e049c02180411e2a3b9c05b91a500ca01ac7109286845f019403580671dae03dc4578edf03ae496411748af818a00740de46f58b1e4afc4e6415980ca01ac7628f2102b221bc791422f80760704093415980ca01ac7628f21045e019c76b8f051c42008400988af02b6056431a862f1e4a1d8c37a86c70d8a113c7f246f589ee01a403580651dde031c05b88b911960bdc18183051dfa41b437a8f2891973b2c034806b00ca3bbc063805b003e1e643e591a111953b2e063806b00ca007c03f88cb85823be245cc0c7016e01ac032801301b2037c75e8efd014e1afc2078342916f019403586351c4216e476948af9d963b1411788b90bea16e4032806b1d8a3c847108763115e22dc29088cd2846504478a84b51e3d22be467873300d60194063801f0d7e1b0c36388cd118e22bc46582c10d5e190477c82d1220522e6032806b1c4222e42fb8ed3a5f23f92765c06500d6067c7824ec98bee49ea762cec5045d22e645c806b00ca008400988b7089a10d478a4ec580ca01ac0338ed70c6218e4792857f1e45391e33389418e3e15e228ece210ec508be032806b1e0a08bc28e819f1e4514762cc859f27b627da117c06500d6031405b93f11e464f8c2e44221819202dc0358065044214741179001207e14dc9f290711c8e25047628eca9283391c9f280651da625047644ed39c8e032405b853727ca01942378ed31d8b06647625071845e14747e3c06b00ca3f1a81fc51d045e3f96035806520323f9478a50199f8a3c742358f32a00308bc28e82211fa301ac0328fd11e2a18e47f2cf2109023c9a7e8c0651fa218e47e28f1c9fa318e4237846b00ca3cca7e3c9f11e093f1623a943c9c8f019400e80130e5a1cac7078199029d276e99186ec845f08bc110806b1f8a3f444ed86331c8e3a243b14e478c6601ac7e38e470ec53f1e0cc918e93b73f447e289db091208bc28e822100d641540358fc7019202dc29b819921863b127e8c9db0912120c1178fd09f8b276c2448483045e08840358f3921a53ede16b80929e7318e49f249db845e147403589db1d9b41c485c49db80d61474117908704423edc06480b713b614dc9f2806b03323a4c762d3e72871276e31c8220928f1af4478c6490ccd187644a8750845f11f423b84710a3a43141108639045e05cc30e847d08ee11c428e822111e23efc8618947207e4064863836d27c1251e86193e51283431c3b148f180d64152117c51d00d64154110851d08e211f411781991f7d08be117851d08e211f44788583117523c60338fee8c3b11f423b84710a3a088406480b72392431228ec221019202dc01080130c3a1474226856f11e211dc23e91c91f9923c60328021002611342b7856b20c65034a128ecc8df315ac940451d8a3a088437c819921011be637c861d128211f483188f11f99250603290631d9a23c6a1093d68df31874032847708ea3b4a30ec06b00ca187437c8fc11d8a3b2a476c22504f51be628e82210042004c4a3461d8442187431986f88c3b032405b853709ae1be228ed0630a3a509430e46f9a8424a0230ec22100d6019430e856f1d8e3eb423b8fae8c3b23b428ec22100d615ac37c851d0c3a3eb237cc0650ad63b1c30ec19511e114763b08021002608842b5844d20c617c4a0a84cd09ae08bc03384771fca426c80085830b9e276a110c0c9016e0084009851d0df2088430e894109ae11342fa8536928301ac03289411e0a121c843494188f611b4781461d84421be428e806b00ca3ec478490931e7211c484542218a3a008400e8013044217dc2fc85f5089a250430e90da93af1ccc3a74941803a004c4a0815102960efc4eb89cd0b5627aa4a0c06b00ca250476584871f6d250623d846d1d91088637c851d019202dc29b84d70bf617fc7e290db27e225041e28220a1b701ac0328ecf1f8611c47de4fc5a18e14724a0d3f313ae273237cc51d1f8a1be44a090c7818a02dc0e681930431250600e80130bf217d430ec19302951476117851d128242f403580650c02019c7908f231dae18742bf863b13b92506a1394188a3b08bc28e9249218e436c4a0847108fa11eca1b911d21912506924806b00ce2504a0fcff309223fd24a0c22f0a3a492486390db00d625040bc8ea12282447a4a0d249045e431ca0f857f11760f041dd89a907ba2502a0fc06b28594506a108ed0a1b7507c06480b70a6e12cc034806700ca016c00e8013228211f43148fcf20fa412c7fd84c509b6036c17b81df21b63e649a78033054e1e2c3c0809106da01c40df817302914506a0f80c9016e14dc259853d0dc601ac034806700b600740098fc320ee3fcc8228ed101b6077c17b84c509b6432c7c8808109fa4d3c01987db0f161e0404882d700e206fc80d81732281507e035849108f64fc40c98fc6a18f431c924529b9c4e1d8a924c06b00ca49247918e271e6e11bca128f18a4934924a1092492503418c3b14fcb88f2121478a451d80d6019428e8fcb1d963b3c23c8ed29f9714747e5847d08f63f3a7e5c06b1f8612447e346f980d61be47e58fc3091a3f027e5c47b11af11dc7e546f980d6019446b8eca8a3b032405b806b00ca14747e290c71e0a)) (q (ReplayFast.packedGroup 6 0x57403280c71d82228c271820d0ab5031e0db815d000211d423b90630f0601940108013089e3b0405b80131146029c10686c50ab5016e3e4827c803f00043c181b7044203dc0ae803b099a03240ab862f003e11d423b80651e5a4ff425b85831385007e31780d9011601ec23a84f508ee146c063806900ca016c00f913b0d8e0b0477a8f2d1df64ff420c82fd07e6077c8f641578ad6418c0108013003e5004207876327ee0e7c22784b30d8e48cc06c847508ee01a4032805b1dea3c040ab8eea873f036423a847700d2019402d86651dea3cb47808eeb096e055a064c0c9036e1e0c37c84cc8193032401084cf0955055e11282f71f6e11643c78157073d13368318ec30042022c4558013099a1132455cec30042004c226851b018a02dc455913b0bfe0862455c0210026113476184ea914f469c13e48418c5a1a223d8c72b0f471c9c2e04783836e067c0ae46f58aae1c920dbc001217a1bd40db862900011bd637a8637000206dc23d8471286e509237ac0010f0606dc110817502ba4f6c46790bd27b611ec2389437019202dc29b93e50ec601a437a84d708160eb482090ad06fa25ca3c1c0010f0627440db4783800206dc23d847d08ee18163a8851d912e212c31241b7844206dc0bb80010b02057445d851d0426081c4d483e111cd14764ee85b1078e27aa0dbc001217a14740328e2700d23bcc0ae80010442032405b81b70a6e4f94302840b1e261e0c3b1837d075a0edc10285fb12d2236c091892a8c0b019400080b7044214740db80c90a6e1bd49f2929a836f03dc06280b700ca0074009861b0c623cd40ef85010b06056445d87b1040e210447386050b9a06dc77081c10b9e3afc79584cb014914760328e2702ba00041108113018a02dc0b9851d1e3211ac79787a3043e085c31b86310af63cd42c189cd086a10e44e1852913bd1e8e08987830c6e15ec45547838192031405b853727ca442410c451d800242f40328e272842447ca1080c9016e14720aec22100ca05743c187a302ea05dc78447a38f06000403380651daa11ec7f3478384420574032800100ce1e0c76a8e4b08e211dc7f087a327d51e0e110815d02ea3f1c032815d044205d470d87830f47032405b8f390c7214769eb853682bb01940ae851d0f07503c78344cd899a1d8a304c5bb11751476032815d000227c4032815d00d2386c06480b70c12135c28e87890a7914760ae80010442044c03380650a3918260ae80010442044c06480b700ce019429b851d8c7218c478481a31e1615f445d415d8002032405b806b08ee11f40ae80d520aa423c8518f8709b647220aec221006a01c4000847d08ee088401a80c9018e02dc035806900ce016c00f87830f1a4154847903b1fd2428c31c80f70a6e12cc26284db213e3e1c20c809307e60b24160905882b3077c2c1815e800301ac0ac800120aa05740ac822100ce01ac0008fe302ea00d406480c5016e007484b848f212218e429b84b309b63dfc06a80710f061e3404881bf038206d47ff415d82b201ac847800182b2088403587a30002057483b849120f10576000851d20c608840ac815d00d6032405b86090d32229c88f853682bb232c07b817501b6044c06480c5016e01ac034805b0d32279c76288af0922411c86682f7239e1e043c187a70f1a0574859840b250a278c86c48af82ea036c06480c5016e01ac034805b208a22bc86582f7239e102c3c087830f1a4a144f190d49d8b00840098ebd898a44444fbd2bf0899279e7c984911f21278e0ef934e919701ac033941e80031474831822102b222e400048a3818a02dc0098219014a18d4a15422f88161012000c19f0f46031c062806b00d208bc0ba88a31196102ca00862f13c6123c821907521a20bdc06d81df249a00024f1c17500d601a402d904721a641e486c82f701ba473c0ef928e919708bc03580691196411c869907921660bdc06e93f8919701ac034848f208641d485782f701b64fe2117c06b00ce08ba28ec15900d6147476888b9116d22ae109820d076a22aa45cc0c9018a02dc0cf8f390c7208648848536915f036c035806900ce3fcc82290b105ee4fe23d1c8af0a3a1e8a457c40f00d6229c79c88af116f3b34241848921a522be06380b70042004ca1183430d8e1b1422748a780d6450434c47a380d6044c06480b70042004c3d188a70d323b4429b844d089e18dc2ba871f053619a2453c40f0ab51e8e20787630deb031405b85ff2365182634c84db1da1156e91494008a3b01ac8318ea509bb1224749422f9fe2123c7fa415980d601941108f0502b208ba1f9c07f04561dca117c06b00ca08bc79180671dae03dc26e9401080e019403580671dae102c78781dd00d23bbc2078efd05ee0df40b087af0f9e0fca26ec06500d608bc791861b0c7218bc7908f25116e229c4f584dd0a3a3bf479386ad0d4e1abc4ef89e313ce0a6c32494230cd11476032806b00ce3b5c0ef84f700d23bbc02d82f701be1e7c420860889bb01ac032822f1fa23c8a117c06500d6031405b8021002608bc2ac85a50ab616ac78a844d0a3a13742fb821d04320f144fb44dd9d86137228ec22f0ab20084009806b00ca156c78a844d1d8617fc26ec06500d61472117c06500d6019c76b81770226031400e86f5045e3af426e8edf039206da26ec06500d6019c76b81770226) (q (ReplayFast.packedGroup 6 0x2bac1f08c169f8f1a8c9d34fc58d5e1d2a7dbc3e507ba2cba7c9caf107c2307279acf351ddd2d6e1f28b5a9eff223c3a84ed3a642157a4eec9dd1da53ce643288770dd93b661978ed89e6b0f941ee8b2c8f071cf494947538f061d4a798c545100245ec2ae4f2da57a223a795c05908a13ca61f28af490874cfc78446238c4620c44214f258a261bfa78fd1910ac53c6e1ee8ce49e1f479460c4f0b866a0bc2780c3dd19a93bf65fc83d518193bee065821e9df3116c33e4ef5909a219c35d4ef38872459a4e6c9e313993bc619782f09ddf2bbc1f08c1a84e3111c138866c9dd718ec773c2130b8d3b860f180d09dbf4b5432d4edb911e1d2a76cc26505e1274e4ef89d29daf30541f08ae896433b5c1f283dd16413b5e57083e118193b4e57683e118313b4618a86fc9d9b0f5c6854ecb980e0f6c5774ec5817602e4163802903693b0e39e876c9d830f1c2e14e4d87ae285a506c1e3043927f619882f093e327c41f283d7162527c65ff83db15cd27ae1eb83e51619279e57083db17f1278e1f283d71631277e1ee83e507ae2c224eec3dd07ca2caa4eacc0107b62ba24e9c9c913a30f841ea8ada939b30141ed8aec93932b741ed8bf4938b099c92a4383831e0e0a3e6c1d90f99228606b88a08fa701fc3e941578d3e055a4e1c0612699221e0ef888687eb0bfc1fa49a981da224a45dc7331175228e28d88a292f700f47db43f380c20fca4b9c47d1f8918a63148ed092d3076c9db495583be4a9a4a4c037269524de1869346856f0bfc15b488b89f6222a305c1e10c1522261808888924b17fca14492183ca4ec248fc3c52611245e34e92ee92270c64986490d83d24842484c3b513a921c606a88708bbf07bc2ef4905826e4e7a480c4ad0956153420e857891df0a8438046b98312453a2ebc6b90bae12fa40dc519062a03422ebc3e311de175c040807b1202248435e881b122d24062eb808100f61b14360881b140123be50686c1123d21ae291861e90270f741eb89748d7312fc35c83d713291fce1eb83e311f91df63be90f68d730f5c1f186b90d8a23f235cc3d70bae020403d807f0d721fcc35d46b98c8226322ebc5d70d8a1b0c40945d78bae271436383e3122d175e2eb86b910d61afc46dc3e3124121ae35c881387c6241235cc6c10d8e27222ebc3e30d56175c363891f258a1904433886b1122205442593a30cb20f74484842f12021ae449283c31026163c2dc8913114b149c31248138ec2252235cc74d0e6624322ebc3d712f512fe2eb88db12b2229447b84bf126e1b0c4a689550d5623ba25fc08100f6236c4ac8521097e204c43188310bae229447b831f126a01f403f89550d761c2487c86b912892296040807b0d8a1b1c45249498ae61c6c3ac48efa58a190443382d5102a196a35cc8db12b2175c040807b00fe1ae49c686cb0dd20f4c25f93a90e862064300860f0eae21244a4894312be166c30f48db810201ec46d45d7810201ec2eb895911b71afc35e88a592aa24dc4a6881ba58a21ac40d84370981175e4528079010201ec03f895512e6236c1e985d70d724b1435d86cb129a18f43a193a90d8a1a4c348876b050e156c28a81f501a2414c0728f728baf236c1e9897300fa02044358865107221dc37786cb275218042eb89450c1e252447789370d8e25a246dc97312aa020436688db271925ce355894d0d8a25a647b83d9126124ae39f875691df148c96486f1103621fa473c3fb2771236e43288770ddd233e95c874e919b1bc49918750919708ac9d748c987ae0f5452048c7a5e20f541ed8b2091870f541ed8b22917716542a1858a91730f941f38b76915f17d42ba48ab8d561a943578dfe914711dc45b486f8c921a423c1c69922b11d4e34c8f3310de3cda34cd4270d31177e08785de8df30894181827a8c13038495845858a9a17922b5c651005d156e11c9170899f079407191d087170e2c20243bf877e4612266c5f92129116601a9304873f08c4146422180a6028a0dbc5970b3a168c6db415d809a01da0abc7310c7e4eb43a640b793fa1d32009c67b277d00060338001002602dc0ab847b08fa3fea0abc06700ca3b6c23c8edc816f019c032801302ba000405b8e111172055a05bc471036e22e405b41b780ce418c7264157a8163b6205bc06708ee11f47fc4013800202dc238847708fa004c8628783036e057445c80c98c721cac39385ca818f17ec2bc40b7800205740db878300263f4405b40c58392029205bc5c900ca1c9c45c901880431b0c39490fa803f15142ae4013803e1e0c0db815d0002088405b81750026031c83180c500ca0084a1194210b9218bc78d8f30804305d437c8013a0c600840098451089a3b0c06493cb0ea6171a064c06900ca0314064867911723bc2064c9d3023623ba062c06511723cca05bc1b7016e0314063c5b927b503160ae81b7016e1d4c3c180010042004c06240b78f0606dc2e38783119e007c0db858f016e230c28e88c8818b4f649e940b7816e007c3c181b70b1e000403580690c12110c9e98585118e1a5435686cb0e9622543bd93dd0dda233205bc78300020084009844f27a61d0c9e5401f800211d423b8783036e007c0639063018a02dc032802100260864064844d089e15ac3b186c5014e3b02064d06300ca17fc3b184e31d81031e00f800108ea11dc8318783036e) (ReplayFast.packedGroup 6 0x99c01754dd81161302a6dc7330e6a32baa6cc3dd17d5535e36a93ab0dfa484c37d47f98ff21e2a30ec8550c390b56133837485a30b5443b885110ca4dfc16894bea20344043a854d581be1ba417d87da92371cd448d54d387c62efaa68c73b125d533e3a59101a2024dfa76fc85110424dfc76f855ea99b20a4446483190624cb2a65c73b068e1c3aa64c6db259f082406844bda59e12f2a52c73b2949531e3bb884f26fd4eb62e193ee8bb317649d651f7811247da426c3470e762132404c80910ad53162c89190a9870f8c5ea4edf8226090c1ba42d58c821bbc16682d51dbe52faa2dc3dd28b51976217865ca97b52f460d54c1827216f42ba54bf8c821adaa5ec3e3175552ee18a917ca97345f428c8ec2a96f185425385e6977b0f7c5de54b592761ad28fcc06b23f1155e0168556a96715847f293a0a51f126c25e4c19a51e30625e6c3df179952c60898562a95f46ac22754218a8e5082a56c3df146d508630194210ba920c6418884ea9573f9432f54a98a4212f2a53c737294b150c497546d8e6651b2a51c6010b1152860668536a93f116c86b549d906a20dc44888690e9a1c1435b549b819e0c54a4cc6190edd525e3a1876aa82b505487554958a2212b2a49c2690cd52a862c985ad154152462cc85b31529523e0a0827306e952362e19128a91751e4a44c05303a5521e2a3860322e521d638e918490b7126c9c6431f863e1bba3bac85b10e90d3e28884aa869b10d48b34125869e0d343ba8124a6eb04849ba548585061a5aa41c6490cd5520635e9434a8ff1af4337547d8a8a126c2d284350a3e157425e947b903220928b5d16b0e9d51e60e980e3014d51de00c802d089951d602682a6a8e709ac33753b1887e19b2993d3270e994ebe9d893aea7af35341ee8c3aa5634ac49eb8c0ca8e316c46a1546fa8de315c2d28c3aa8df16c42d58c32a6bf020c04480b501864d7aa36c6450d9a4cfaa35d46d0b4a16c4a3541b7a8da16942d88a9f036e36c2a36d46f0b5651b2a37cda90b3e36daa36c5931b9d51ae2cc8db0a8d3193412c866ca8cf144428992f0a8cb151c8b9534fa69e2d92a31c6450d9a1adaa30c7350e662f92a2fcb6907be303aa2ec52113b55166a2c8a490b4630f2a2dcb7507be306aa2cc5b50b36291aa2bc6af18cd515651e859d177d514e28c9136a8a302d405f821ea89f16dc2cf8aa0a89b021404181d2a8971cd43998c86a80317f4a008572a893149c877544783a6038c10f46238936188a277c4ef09d9511628384b0a8870c241605441885a00baa1fc5190ed550f6067861892231ca44885439888650de20e84aaa8630a448c246238c06188c875542d8e8e0a243248692a8571c6c2b28754a85315042b954278516509634b86932847145c23045d987c60f745d141a5834a1762a10c835105a45caa0fc41d095d50662c39415905a20d2a08c6af0d5a3802a07c04f01454a3e1ee928ea81b0f746b74dff8c8a37fa9d7d3af1839502e07280a2a69b4d345b854018af204e42e453fd8a3e187a5d3c3e3174d4fe6245848508f242e29fbc53f0e9d4fce45c8af0a7e344043a553eb8bde15342b992bf083a44129f3c3e3158d4f9632682590cd14f8e02c80550af13f8635e8fe0a7c30f0c19e82a4a7b71af437d53d987c62ee2966c6c125994cbe99793a0a7af0f7c5b34c1998322dca9e9c43927974e8c48ac91510ad4b562a292a78a86372a56ecadd07ba0f9496a528187ca4a9a56ed28115b94efe21d8f30a1b7436c3a553b7982e0f7c5b853b187ba4ec29d6d3ad1825246e1a3888312354ece21d92bca7630f8c5d653af87be2dda9d6c3df16d94e7e38887130d21418e2fb9062a423484442b534f87be302a9a6c3e715d54d2e1f38ae8a67f116c353859f267d4d1e38d876ca67f1d3c44a885f0cf91ce61a387390eed4c8e19f870292e319bc334844712e14c8619e8410a61b032c10b530987ba2ba260cc3df18314c1619e86fea41b0cfc90652f98d5a4e8a978c73d0ed14b561f18ac495bb2afc1ef8adca5930f8c56b52b78b2a2b2a3e1c429276509363e1824ca5030f8494052b187ba0f8c5cf52a787c62b3a94dc51301a14a3e1f18ba8a50b1c6c2f2528187ce2d8a92cc44d0cd9495602880a4a49b150c5915249866645ea919c3dd15cd48a617582ed0e06098c07380a4a423209c2b151e587ca2d028e8c2ad239f18241784b2987ba2ca28e4cadf07c2302a792c5071e4946ce28384aaa34b0ccc3815191887645928c7c4230a1e12aa8bdc26505d545c68ac88dd87ca0f5c46e515991b20f6c49848e587ca23928aac12312a14506283863aa23b478c78750db911e20cc87550d987ae2c727dbc32f054a0a9c1e080769f273edc7c944ef8962141c27750d58b6216dc55550d18c061dfa866c3ab072d432e1eb8d149e370f5c78d50c78056006c0a750c387aa2ff285ec0a12167169c41d8750a15f2ffc780c3d518253bf677e83d71e0142b61ee908f87ae336a843c3dd21030f5c66c507990d24ada838c3dd1ae941b6492831d0a362332831c52f0c7541560909154a08f0f746b1504386660bc281fc86310e9406628d8924a00307dc0684fff8e0a1d2a41dc5ff111e225c410884b107502de3228731016d3fce3a186490d353f9641388569fc310ac20e8666848309041198668919f1cc4467938c9fa3))))) (q (q (q (ReplayFast.packedGroup 6 0x50de2839436ac2306d4b04c0172c11583e5ba960d87ae2e62b05c1f302dd016e17e805aac1300ac2275607805a00ac1ae91aaac0b1b14333544783ca511a0f5c10703d5580e074821e8017002c007889cac0310741a743f38d7a27d202dc3f300b51a7e34f8680abff466c15155fd8d820baaafdc3c1264157e62f6860f0bc9450630691410bc557de09f8376abeb0f945b255f38daa1a42af8c3d7171157be02c8274abdb21d41b755ebaa7e00bc0968370abd318042f1512f874e1d141a992e92b8257541fd92e300aa44bc1cd55e7828a4622215c71f0bca17a4215834eabcb17cc92d55e1abc228d42d38a30abc72ee45e485a9147957862da85af176d5426a89950890b3148421b86ed10b21962aefc4370cb1577625a86ecabb743c42b955d984d25702566cacd07c62b9aaebc92b0786463487682a4abab0e8c8c455c187464a4242ac64110aa21a4ae0865a9e733ce435a55d380b23de2a3dc59110a651ec8b255d18cf619dc84b51b783c6021407891b6ab9f078c0da55cd83be15fcab0525783be495a2c2c5ef0b0920164108804ab971d242e4427984f219fa4c8c5fd1321572623890c4a7ef169c9fb55c78e421c641ce55c586921ddaae1c3450eed5706a5f8243055e0baaadfc6c1066e1bf2adec0a505e155be9a982c6a3270e9c1b846f9844a464c37c52af81424abaa5bc5f1296d53062fe94c084e31b1c13849c78d86271a4e8c3dd13a125ee06b897aaa4717cca9152dd8d8a55ba490c5ef25b91f8607f892089d3017c3f044e789d21d8427355bb80ae458c0a555b98e7a1da418d8ec2ab6f1cac2e38e8cab6b31f41eb8beeab671d0c36f876aab63484c37e55af8d7a56b6a6b87eeab57015c22655a982e2569e1ab8370ab4b03c48ed5599ab4a566464755a587aa31f2ad1c2152b25568635e8668ab3f16ec4574a0b8db2282aacecb0307c2323aacdc4a70bc556661068b0307b631f2acbd5930ed61db42089595861e4d0aac9c3ff07fa0342ac8c50d0ed1563e7d88f0902ea3f9a785c0971e1555160009544ab1b0004017558b810602242765589810a02242f4489f8c52227aac3c5cb0ea556161cd8291074151ce0b1839c888f1af42239472ab07452c3a940e18e8e0a24a1240a781c2029aac0c64b0882199aabfc66f0cd2192c2265533800254caabec6bd089251caabdc7210e320e6a4dcc6a7137155e63458724aaef0cf41049540aaeb01d41555573a8de35b61ee8d6caa771124a9d55718bfa513409c9450aadf193412e8668848309041634efb81763beaab2c1e30379554e02b814ea00f1934803551185de0bc419482c6a8ab09ccaa9525987aa2d82828c5ab2a214136a2a8bc8a02311042a78578a00f1af492c4f6ba09a3dac803500ba0ae419c1678f849ef30224ab24f719eca41447bc82d320213d967b282cb05ae3dc27b2cf65059e402aa91c1b32a4555b618482c29fc33f8425554a1817252820f5c1eb02d555ae11982c4aad307ac0838168aacf07b40de54f99b9653e46ee5565883a00baab1c3e307ae2e4292cc019005a4962ab0c0f702bd557e19b82f0aabb169c5315549aa922dda214c4290951556e1ce92a5073147be29792c687eb03e493c91ef07e953b62f98555036653b41a785e8a9db17cca9385e5095606cc11b52a7a9da4a9c6d9555983621792aa0c7032a821bf2aa9d10d2a7e554aaabc74706b21c92aaac30b0d25554e0988370aaa3106ca9f544f8b62513aaa7c54d2a4d55361ce810b0e49552e83390150596415aaa4cc09056631a2782c475091e3c12aa3c6690e420dbaaa2c6690e42192c32683752a8704c4017553f86aa0d5c017553b888254ea1acc3592a7d476602991d8aa83143429b553f86b600baa9ec50b0a6d54ee0a29536aa73147c3125537a71e0dd41aa802eaa6b05141bb5143a4fe450aa99c5fd21e200bc099857483ef074c0fb81bc921702844855531826e0ddaa97c5a718e135b6a388d4d0b4a35b2a38c5ab28e1438e29090e2a9231694a48552d86ba1c92a95c76703e60e5a081c103020a1c92a94c0bd019a087a800c20320014abe2ff92aeaa4f17cc2f1552586920d1c63b55218a3e5482a91c5550bc9548621a85a52181547e13282eeaa3b17e43b1550d812e0cd41765143a286353293fd27f0b2a49fc2d78a78aa17154c255527f9a7e168c53b513baa1a16b4a8544a5894a44ea8a1cd5b0b2e2a1a252d27f094a450aa8dc5b7148954662d58a958b6e2a52a8bc59f0b6e28caa8ac02329e1544ea8985950b5e28caa89cbb50b4628c2a88c59f1a7d543e2648762aa1b36c42d08a9eaa17164c553550997722efc2cb8a3caa0f323c541815b1aad54162a3891aaa0719049cd55018d3e1aa463146bb855e126435d54ff88361192a7ec6410d6947de28991f6a9f70aac92282a49c131a8470454f989363642a7bc15b1fcd516ea2d94bca9eb537c1b754f38a8a150c6a754d188765342a78c015029e513277cc6cd1df153be5ed824718d5531e3208247068e531a9e5c4390d564f2a48bd1a9122d3fb60ad8feca9db15142a38db085a31a7436682d0a9d717f42ba493b927643e2a74c59b1b5552162db8a348ad7193c2b546518ca25212a14c42f2851539e300876ea9cb10f42bc54e38d961da230ec61d0cb5411e8238c4c995b1ccc39a8caca9c317242ba54df84ae) (ReplayFast.packedGroup 6 0x39cc33a8e6c9d7307cc0f78110937f014cb1a49b9a3d611d42478e2086e7537c1b9498f88ee11ac78e491da14611ac84649038902433a3e2c903131e1f1432486d50e864d9c34847c58f8a1a9c481898f137e3ae44dc83df123926e64dc87c49db3520414682a69d73240cb24898f12064d5caec88f8931f1f14356898e94070cf41564999828a57ca4c7c98f129e26641ee89b49333263c4a7890326ae0f8c48c498f931e240c9b083d91231240e4818a0292470a2415549039db23ae44cc892291c3238448155f38bfa5132436c13728990e9e1d3835310d94d7e00a802504ea59bc9af510b8e3e1c6caf94f618a4618924dfc333221526be2a185950abd268e361967092ef0e948c448e191c226fc4d789a31ec225da9b0c083010e1b049b04f6185663d827b7c083010e4d827b0c0890106021c042808d1ede3d8424d81a7132d59c62fd84432b15280e76c87c50d5a280a76cc6af0f8926264c4897d0936265a499c6c51db123e6b3888f907b224cab38c3d707c623fab37c015004a59ba4ccc3d9133149fea8983df24fd59be1998274a96b126ca5a85d29f3f0b4c1678f9eacdb0ccc37e53678186009c23051098d8e44224e0c3db133d1f163e2874126cd1f163e289c12706267a4e0c7c527160f544e09383877a4d629b8c3bd1fa54d9e3e2935d933e4d9c9c1935ca6cf4dc44cf47c58f8a25841eb899ea6bf020c04393668f8b4f3c9af9197017e02d43e2821eaa3f1914a78c5470e7122de23e88b68f8b17e4011873d0f8a53c29afd197017e02d410b4ee58d864d7a75dc3fb08213ae63628083010e547a75bceb91dca3adc1658eba9dcb0b3c1698ee4a863192439f8697286250d2885c083010e442ab31cee32cc559ae06080bf11621012b34c0b5002a01dab33c2cb1e89599679f86571e953bde3a38ef6acc74b044584ef785121a5c39083989dc70eac44c4eb99d723b8c16b8ef692e31b0c4b85661a5b24904275565f805a00ac1ae465d8a821c2432e962cacbb1b0c333565ba3360bc2b2cc2612a6121362a3849b109a219c35a49418bf6110c4a089c6acaf4fc49d056558d5a58ca306c4a70c1a178ab29c6c5140d0976326825d138d594613082ea90b31aac42c55dd88764e828f5ce2b2bba3ab2438d1eb10e1593e24c94fcab9b573461d564d81d24912727c4770906393ab25c3fb2c934d5c4584e4f9c9e3a92aeec4771d495406a808c590d463172ae6c43b185d4e462f09136a5a7037406d8e82a353214432f4a9589864e4432f4071952a01c48d481210b561c9c55351a98b56577254ac0710e4e1cac54a8db09d4746a432c4e4f9d360164b1a407180e2066cb244071ac9e592403892d31adb121c74d478185ee09f2038cd6d2c9605cc217964d030e449c94680710f0211ec3d38e4f2b9a3a8ab26c48d25a63ab2038c7290e5601c4246847b01aa3a7c749964d1c71593e9698e2aac9b136c225564ba5a600d4715564589b64aca921c1dd2ac135b6b2082132c821c9c3968d6d188e081cb224d6da48659046b681130ebe1c44395872d20a200043b6876b0c26282ca2689d0ac934b4c74756478eba1bf2921d2d3248656c61d88e8ea48759040ff95b10002490aad8c0c10809490e6b6875d248644f437d875d2b61490eb208d6d0b1e1d7c388863b0a5a490c06856458e4e1cac6d8812316955906393872b28d535b6108872d0e4e1caca37820f1ad958de02691c0ac6b1ca439591c0abbb1c9c39685ad14a556b65a0812115e150be1ee8c92a64f1b6c37e52d38e4e1cac39692d3188e36c40908123154e2d2c393872b040e51aa969c5ab0e521cac3568daa955f1af49ed96350df92ab681d8fe906fa4212554c6450d9a1a8c9934a7d876a4c8252cc6cd2bba4e32462c8c514b22aa453e4097812e0bc2554c3b5285d215618e885495171cac94c48c5918a4d6455848c5918a2ab252cc3d514d128d61cc839d03e255340b54a1f87f64b02462d64115561904ad68aaf0d5228d4462800114d20f6c1eb83d5143e292453e872d2c6e1d8ca198a590bfa17cc545873506962a5c554843b0a8a46a49d04a3594d24b4c36383d9146958fe95e8edaa85f58fc52452d3a5a62ac4b22842f289e56b4557964115561aa4a178aaca5a7591454595ad155e590455585350d561484b23805700b259249698a48ac9340841b28fccac8f5904b228a8b089e106c21095ad155e590455587430d562ab434886410d96216292ec01924b95916ad6964115562a2c5578535086e1aac29090c4ac7f0f5c53455ad80022314ad686c12c7d590e362826f28695906324963d2c7f28d41ec8a68ac7b09943628668ac7703a410c56398bf6110c2b9563787f64e7447384112b2b1464aca4ef98d4a3be2a09c72b282558d6978921322f945b6399860322d9576e2fe95da814f011c05352c780a24b1ab19d2f90b564fc2b18c0570ae545e68b2854322f14dde2a39376a3ff1f243e587c10fbe47fab17c6c30cdd041608081050bc958b62fe8578a5230e94948562b8dc214643b65629862a0b1ab13c3cf1a0158962848466ac470eac14482a4ac43564c3b6561f8bf615ea386c70d0b155876078863a8f8b16e43aa43f7ac160fdc9dc47938f8a1e4a970c72b25c1586e013844e82bf03f40af561981fa06b2b0bc2cf05ea0c82b0ac0f30a71584e05c80cd0a71)) (q (ReplayFast.packedGroup 6 0x101c9448f4683174c0c3e08f5683134c0c33d93c32d0d02ce015839b260600340838f3d00fa0bf405780cf005648742308f4d0cf6226c1bc818a801b02bc06780bb020e3cf400e8023243a02c40ed81d91eaa3d2489e80311eb23ad40068f4d08ee11ec7a88f5303120fdc8e9400da43a00347ab40af805602bc05984611e9902ce011801d243a5a44057c2511e82128c9da8f43045613c40578f4900c2041c79e807d02160bf407a921d056e3d3428a850f0a2e3d542f58f4f1eb2076c2e786b30f3e1eec9278811016624241eb8c4a856f203c7a88017056d203e25193b51e8613c405e80af1e9209447a081071e7a0bf401185092472142c7a68f591eaa19ec0ed943a894702bc7a4921d24de3d442848f4d00623ad406d8f45081a474cb3d42b7817a11dc2398eb52d3201da059c4f10056005c25184a1082e12cc2278f4a815f041c79e80f5005202bc05991b1056e1464289880f1ea90ade05991b1015e15f40838f3d04a23d040858109005238bc15b86710d063d34303883d83b20bf407a802b079e50ec3ecc1af09f61a3e2e684b11e9d0ade01580af0afa041c79e807d05fa07641288f4100c2008c00e921d01a21a3c3ce87d901ea00a41638f4304561f341f382b6901f3d3c4b483cf0c0d1a3e3478f550a021ae69de8f4c8d1f4ef47a684f51ea21a3c27d8f4e8d1f1b84298834e816702bc2be81071e7a07641288f4100c201f4085810905fa38bc059868f09ea13cc7a68f4f0d064b62347c0af020e3cf40ec807d05fa09447a080610afa02cc011801d243a13c4305d31701a115f600e8023243a034c93780d10a1a3d42057c1071e7a07641288f4101ea00740118029243a3d6434780d324de03447a885090a16141c7a68f551e9e173c305857d1ea602bc407888b0c0f0b1c7a140afa4de3d442858f550a0e3d3c2e780af236220f40d68607037e186c35c460ba6a2483c305468f9eb25a4c1288f4100561a3c33d84651e995a4e3388f590d1f041c79e81d904a23d0417e8029058e3d0ca1d802b073713e42818f51221e3d32128c39b021604240148e2f051a09447a686878d0e1a3c392433f88ee3d42128c251067d5a46b4a80d0ad1300c44aac47d1d690cfeb538eb485fb0bf419f8f5905f6255219fc33f0a1a145c7a8967f1e990cfe17e82f3003a008c014921d01a20b1c7a182f51e8a5aa419f86e0aaf31a14abc42fd9e820bf47a182f3276b00a4163526783c2499c1c38f48860b0c142c1867b2769476e18791daa3a706248e95667a34e232a358c4830d61599600d8076a4df0374937521da43a49baae5c7610e054fb623e8f4ca607036c937c0311d691f0617d87c0a43b3d5c06684891e9611f49318f4ca41f20f43ff51578a0613fcb5049559e8a23b614a8f468f831b9c19246b1a4c63d2a006c06b0f8a034498382f3062e0c347a18f411e8a08ac006827d01b61f443fb848f24de3d4435991571e9d0a0628481f1891e3d420b8c1f102e100c6018825185323d1a018cf5701d23d0435887c11ea6067491d88ed1e9a0a0489a92451e86006c0188f3f2cca08ac12848ed8f823d4c91d8f4b08de3d5a3e0cf5711da12147a54251a77a19c48e187c90f823d1c12882a12ccd1ac635888edad262186026879a8d633d5c7a586b1090a3d4a358cf5911da3d2c7ab8f410cee06744aa8f3f2cca4f0424087d11ea2218431c95cb0d6125560ce964c91db3d5c37396908f8f1224234841b1e950a0628b80e900ca021c9cc83151e92034490e830303d2078c79d8f5506fa4c0c14087af234e23b4b43428192aa3d4c89a801b284500363e286790cee3d349078f58800f077402f837d000e1e648eb87cb001a0a02003c00700124fb2191c6e901be0bcc18b83131e823d0cb448f3f23861f1c19156ab85e60c2c1868f411e9208ac1be93b585021eb49da56a9ad5203a475a56a98d1a3d34b53c47d1ead5a962048f46ad0f5a1c79f56a3830e3d1ab50d6811e995a7e213910ead3b108c8875301a3564c02b4dd67f1ea15a660c68f52ad2f19e47ab5695acfe4c5ab49c19b1e8d5a467a282a11e8d0c8e165832287370e247a3416582ca0e6aa1dc07f28755a3e97d8f3cad1311dcb445437898a50dab46c7c51ead5a2e17b8061113a1f6c111822b05920afc7a151578a1e01ac9838f430456455c1658f3f231e13147a584892d133ad4b43c29f1e8d5a168a28f4cad0707a428a806b1eae1f14b41914901a23d44074848f1d695a0e3468f4105ee19c418a86d71e8601fc115889d224e3d442799681a28a3d3a8fecf3b263647f2b3fc4751ead59f61488f46831705bc7a3818b031e3ad4b3dc47b1ea5499e0ea9266acf3004c7a644158cf61054281845cacef034450592930a161bfab3ac33f0e0603b41565673ace63c6423b90c0ace711ac2388f2eace316ac2db85b1152d59be2d785b51b692eb65d683d517353f5e36083332ca12fd6aec83d907be2fd27afc39f05591a7e31f869e9eb73d6c16982cb1ebd3d6e7ad82cf1fad578e1ea8b8aabc35784af155598be65562af9c68d267957661ee83e307ae2e1a6a0cd411a5e4ddc69f53299192297c1ee8a3e9f934ca47dd44bb89763f2425c8f50897712ec25a8f4ea6cf07940b553618c224a4a968ceb31d4a19ec7384ea780a61ca439592d09ce759bc1774e6d9cda19dc33c8ea69cdb) (q (ReplayFast.packedGroup 6 0x2c7aa800f1e7a003479d82fd01ea17847a78081031206bc7ac831b1e9207748fd41af8312003c79e800b1eaa17847a785cd002602bc7a080091e9a003479d82fd0cf6001c9038f490d660c4c7a14189819e004c0058f55001a3cec07a80ad24de4c0c7a88f45056e0c3c18481611eb23d0c3d4880d035d004e0578f4100163d540048f4d001a3cec90e85811ea60624937930300263d447a280cf0c5a0adc18783090c323d647a1867b119625740d7418980123d340068f3b0b023d4c0058f55001e3cf400e8023031207747a480311d6a06cc8a4833e836718bc05d80cf226e0ff40d98a0c831309440578f4103120de41178f4900123d34b4b80af1e82003c79e800d1e76017c17e8029287622747a18225057e4bec79f82db0592101c8cf8f44831300247a680af03123d02117c0091e9a003479d80af1e820df40c4c22f03125a5c17e80af11363d02128c00b1eaa003c79e802b01023d3c2888250845f002c7aa800f1e7a00ac067822f010209fe7a782518bc212c2117c0af1e82003479d805f05fa1e643e5822f1eb20c548d08f42845f00247a682fd0cf609fa0d7c00f1e7a00247a685cd0bc2222c7a740af815e0c447a1807f05fa0c2c7a29303001a3cec02f83171e9207743cf881106323d64067800b1eaa003c79e80091e9a06bc2c08f530c5e062c89b8f4f0b9a222a0d7c0311d6a02bc1858f452606003479d83171e9207741888f4300fe033c05d800b1eaa003c79e82fd01ea48748da81732636489c31781b30c3102be0048f4d2cfe02ba0c5c5112721041e23b8f4c815f002c7aa801d004645247a84013803a008c90e80d324de03442858f508017002c0c58f40801702bc7a280091e9a06bc7ac867b020e003479d921d0016004c1fb410780123d340068f3b01ea0c241868f431e920df40839256835f02bc7a2800d1e76077c0048f4d0b060bf407a921d061e15f40c491d700270de40094189805201fc30340afa606002e0068f3b03be00247a6858305fa5a5c3fe800b08b9003e057800f1eb20074011921d061e480c0078f5900123d34286969a815f3d140068f3b03163d040c48f4706fa3d241bc80af243a08ba0c4cf45015e00247a6801d004648741288f4503123d24981800f1eb2003479d81d700fa00247a682fd01ea475c2c187671ea906260579303005206241928606831300247a6801d0046487412840afa606003c7ac818b1e82003479d81d700123d3417e80f50056033c18d83151e923d0c1be83cf015e1f64192400f83163d040068f3b03ae00247a682fd0cf6140c00781891e8a4c0c251837d08c63d220c4c00f019e00247a6818b1e8219ec0068f3b03ae03d490e8309061a3d0c7a4822b2d560f3c1be83050b0222242518f551ea61f2493787b71ea221040d7400f80123d340c58f410cf6003479d921d0812003c98183f71e8a004e1be96a51e91003e0048f4d0a06062c7a0867b001a3cec0eb807d00be0bf43ce879f234e200c25185eb1e8a06240098eb5001e000c22e815b233917ae0068f3b03163d047a380091e9a140c0eb82fd00fa017c3ce91a70cf60a6c9e08f3e894700247a68503001a3cec0eb82fd00fa062c7a0867b113510260048f4d0a06062c7a0867b001a3cec0eb807d05fa0de444d83f780123d340068f3b01ea0074011921d01a649bc0688f510a16141c7aa88871e9d0fbe285862d0c31062e0c58f56864b00247a6800d1e7601f40eb80f505fa475c2c08f530b063d54274817300be1e743e791ed0f6e49e41f781bf080e4892128c4f109ea182a0c5c0091e9a3d1c14c89548013003479d805f05fa38bc128867107ee00247a0868d1eb23d5c0c58f3d00fa075c192879d107e23b47a286e70da50c9612880091e820a1c00e8023243a034c93780d10a123d420c5c10d021e1a1a004c00d1e7600ac00481df24d23d52004c00d1e76062c1be8f4905fa094433883f708c60de490e8f47001210247a240098012145c938400985fa4c0c1fb82510ce250ec7a1800d1e76062c1be8f4906f20c94b45800900fa101cb4743259eb200ac374910f1ea10026981968b064a00249dd87de88c70c341898f451e864c0ca1d43f7805613c4230439b9e924c1c7a142b7801a3cec00e8023243a484c0798f4924020df47a04251805611920c5d2710a2a3d540068f3b09e2077c2848f5124de03d417e850f1e9e02042748173017a005c03b810b9d6a123c7ab41078f5a232a059c8ed1e8102be3dc87cb04560df413d400d805602cc7ac810b0d7202bc0598f5906323d0418a8f4304560bf4006969704f9003605780b31eb20c647a08061020e3cf418d8f49062a3d0c1e7830f1e8a4c0c00680cf00fa0bf407a802b0f921f2c3db87d90f31042e05780b31eb20c647a083151e8608ac1878f4526060c6c7a480cf020e3cf4085810905fa38bc33886831e9a20f43de827c816702bc0598f4506120c2c7a18f4103161f241288671238509460c587c9015e02cc7a2830b1e820c247a1822b2cf202bc06784628317041c79e80af01663d141868f4906123d0c1e7830b1e8208ac00680cf05fa03d401591cd0f6e0aec0d786b30d1d02ce0c58f4d01663d0405780cf00560a1c234418b81663d040188eb500ba041c79e80af062e3d241888f432606003405d807d05fa03d490e85030f3a1f343bc81bf0316) (ReplayFast.packedGroup 6 0x52c24aec28921991e3e352892b18c10936126878e92ab004c60c493b93b63f12485c50d001d23b62d194f691970f6c60248ab8b724baa44dc89b1e1d227629786bf03fe084450587690ede1bfc3a2930a913708344e6488b8c7e10ec8c88fe50cb11df608d877d135d222631f86a10cf906a60d490ce910f2dcc1ec8c0490eb183c97848418d8a0cbc8bd483fac3a14e431d483da0b63e24167906a90231434950480f844a0b5c06b803d23fd200e95485e68ffb143499080f1001d1fde2cf95188fb352445508a970b4236a23e8c5fb0ae51ae62b786b88f8f18e48a646b18d623d6c7ae47c181de087a0a7c0570ade458c0a747bf87f657623dec3170519016e115805a8f770ee41b7871d0eb11ee624d893b0d6909461fd82508f5b1b4c3b6479f87ae2e6a3cec34b110516962d2859917691a2e144868b2af208ec1ae4779887210dc6c4470b98d60f5c69646f9828615bca2046d78e86184436e87688da71044aca876a8da31b4456283d515851b461ef921880d701acaa841bb836a06ec0f785e28d73015c86384508d63022c7ad8fd505ae3f72347c42708c11a1e18b927c8d0702ec986466d805200b4a3b897108a1196e02b83948c17038c05446078e861db22f5d2510ed9178627e931086e70eec2fa813f0aea1c8c2a7855106e515f636094128a3b22a4137810a8a0b09bca9b4503820206ea280c0e309ff013c05244bd90ea0dc20b4c26f02d1128e28e874a89431ab421b86412726577a0b4c76102d24b0c1ba44639156118c35686a71bf9118e45584631c091276388912a88c719544558e08882b02bc35693f0881300b416243f7832e26a21cdc3bb2a610df60fa87ee867f148c376432b90a21f8c385865a864b1b04131904286470cac99343118d820cdc381430baa7e0dd2182d37b0cd50bf621d865885b7111406342bbab820154aea417d8ea205f43d988968573421482c83cf20090ade0898a0485030984948427f8d8e0bc2128c3532b820e8c8ee8410845f0f841ea8b1083e300ac00d814880d3022403483192535078604485112681002e0058f7b1ece0b2c7b941df96ba046463541b3ab1e06cc7cd817b1da906ce0bc81771d8d06be19b8410835359cc2418f228313126c25e937682d3110422485712a6d058636686a50dd9042e362866c820f081466d40b38e221d8a058c3d917fd02be356865e815b09b40a3837480631b1c48540138d8a0994a1a400f86364d12006c0f706fa1be2002c4f701b212dc2e781ad0f7e46c44088791093a0014048400b8016414c169901280170b5c167900c800f0c3c37b83428007000c05e80311d6a4c5c2418f4b24c6041a001c10b1e9a000c0038515015e3d52003c0071ea2042c7a680310d623ad2001c0071ea200c475a800309063d2a001c10b1e9a106c0858f4d08c2001c7a8800f02163d3400680b31e824c0c28b850f1eb23d3c374808108ca19c4001968b1e91001e007810b1e9a01ac00680b31e820bdc0188eb52606487428480071eae1f1406883151e86002ca1d86710912004a005c00702163d340358509243a3d5c3e280d1063602c2003c10b1e9a05840568f4f1eb2042c7a68509243a01ac0b480b1260e3d0c35980b31e8208ac007800d05ee001c8e187c90fa2473440687f705761b443718539096612842e681a9001505a60568f4f0102042c7a68509001e01ac00680b31e820bdc981921d02d250ec001839a82d3042c7a681618ce25892001c00f001a02cc7a082f700623ad4981805d000e487444e889b00060de41be919d02d23cea058cf4903c23d5493687ef224d02b60859684801f042c7a6800f1eb213fcb40400f801e02c47aa400f801a02cc7a082f7260600c475a800f02c202b47a4810b1e9a01ac90e84f70a0a13f47a88f591e9e0c6c8dc416189e2042c7a6806b243a455c7ac81611eaa13dc27e8f511e9e46e496c86d7245505868ab8f59016302c40858f4d001a4c0cb41933c816705840598f5082c305841888f4306323d64006930300623ad47ab86e72cfa3cfc15c86b31e9e50dc2448f4a82c305840858f4c82c302cc7a88069243a1424b4680d082175a247ab40af815e3d1a059c031021502be93381df1e7500367a28f57016600343e2921d0cee19e47ac8f4d061e47e2006c0311d6a003403593ec801b02bc7ac87c5006248740c481af1e821a540b0920501a23d0c006830d00fe470c7a487cb00623ad42448f4b24d6455c4e18f54835f00c475a81af27d905a60b98168835f00c475a830b0f8a487443981f0831300c475a816127da00c43e38eb482c300c475a847d05023d32057c7c500623ad490e8009061e3d440688517020d02b679d81dd23f9004e88c8f4a801b3ad49f6800d1d69003eb518007243a05aa006d26f1ea212249468f4a801706f479e400981e6476a003c02b00123d340078f3d000e13c428084fb04fe3d52003c0091e9a002c7aa8007003a008c0189149067e3ad2003c013015e3d040048f4d001a3cec17e8189015a06bc7ac867b000e3d2418683131e8a3d0c19191c31ea21f444019351082a3d3c8888f4a815b033c00980af1e82002c7aa80091e9a003479d80f5015a49bc9818f511e8a0adc187830902c23d647a187af0cf6599a0d7c013015e3d040068f3b05fa03d418d83151e923d0c0ee837d2415062600980af1e82)))) (q (q (ReplayFast.packedGroup 6 0x10bc02c802f088234448ee84151722163c4c883e71625477609f83b726b53df61db92e30e4604fc1ab800123121f944ff8c770e3a247c68c8f7d005e3c3c6768735048615dc2c791dd27a23444057c6ad086e4fc405751dd827e4b8c391962d16260f9c5c84f7d85b609cc136805900a233b46888b912c5a10dc589808d1ef9476e1aa92e29c8f1b0c22185fb1c8d475e0879478a3a717f42bd50e98d9a271687486ec92ef046c4d7401d805600744bb89c5252141fe37286eb20fd47368ef82eaa0cb504470186ab1c153b860428ee09f071caca358eb09eeb41947c180df1ee9419606b80d920c947262e0946b2149471e1eb8b8aa373013420d91b900ed470e228844d237b1b0ca1a51b9817a1182481c46f1205177686490d708d64372214c5dd0a2210a28dac49b277d46c62fa857aa34f43c42bc51a18e4a15542a9802e9ebf1c7c7af505d80fe020482e519d81de10341a151838eda242c31d517b8e9a223c43289db05961ada554c73115513d4e8e483dd1ea545d61ed83d715e145ce1f28c5ca2cf18b429a51578a2612aa40dc087103545062bf815ea27707b49564d859b0a10e46cd51278172033429e51198822083c00750e9896a1ad27e3cfc72572518a2d2c5ab0b49437e1ed83e71715433e1ec8ad69f3f3e7c00150cda1be1b9c83d4bd797ae2f6c34e8bd0a18f1dacaca876c976f03cc29e45a58b4a2eda369d5a308210e8e9ce83fb07461b4a110c5f70a5e1c0c27580e5044142e6391854f0aa2537c4f250858876484417e422189d60884272480581421b1c27744938b26459c4028492a0d71a8431f95dea0b71d14307876ca0a71004ad95043ac721c7c4e350278b32151c30193c6a02710e4497500d83de06e2802c5230de13ffe4bd91bd238d3f7600a961a9fab09947cdc33328fe115470482f09f13020c1744f7b8c120ba27b3c4632149098e12a8263005d2a7e1138225204d28a651495ad0236046461d4a29953e28a40918a529ebf04442b541df83be2af27aed2ad22ea06d27adc52f0e053d666b983d51a3d3d5e0f685ea9eab477c1744f5387ca2c7a4f4c9e90bc53b2e132947e963733741f08b148e2f1c7438b87232add05c676583d707ca2c6a084c10902e13d46390871d0e464d4c8ef96290d253d3e0dd85e89e9b3d345fd83db15c53d361f283d7161d3d2e1eb8d069e931ccc2a386030e9653342c34f4787ae31327a2c72b27bd3d0e2a3941926ed0626301851f03113d06230851508ca508c9d44f3f825e04f4017490b81e2242a4c7c475131d3cf606b96168d3f1cc434f4f3b83d24a2a796c5ed2281316e0148c5a98a7314c3f74c4b8196312a792c4fb282d20460798810893b17dc24e4893832e224a5fac2c917e9001e07980069e4707948e94f0f8bf65392306c5ed0c193c2e1dd9658943f0eac50f4ed5866e57f275ac6c12abd1fc62f787f08a03072c2804503838e140a704c0e72c8931a61ad954c98cf1b04a8844f989f25352630c733267d316e00b94ec87eb07641fa4c53a7ba535a625c3fd2935310e3fb913a986f1b149244c2b8a121f1a602d145251a13aa5f7cf5f05552bb607192b2818b038c0624ac580aa460a0afc1d702bd293e02a802f02924c3c13a84412bb5255e18a92ca811f035c97f808e835306a4b39847b08e611b478b41a98352255c243847f1e41255e85c848d1e2906a60d490ba92a74eac34387ee919710ec2d3963e912316c49fe8845108e21444488fff2735226e79687509077150c41d4887863a146c37844a389463c3a404c80921d121fe3608a8a8f1f0fac550461f8bfe2442251c89b18a6310c4658c2b0c3e180c62584a318d21804761887f1399187e44d8c53158a319c2918953094631a4621861f108a20843c78a4f25ea0d3461b478f958a319c2518c690f1e226c6298ac518ce148c4a9861f10921dec423882d094631a439e8c43067e1b2c473876b17de45cc602854707b6312c4438aec92a7128c634873d1886226c629858f0b3a4b6c5274887894631a444d8c53158a319c39e895312ae318243fc4a318d217cc92d889b18a62b1463388cb18561cf4621895312ae16643c788870d8a316c43f8c61867e1b2c3b486151d6921fe21b889b18a6148c43b887f10164e544258853186e187c24c854d2bd1232e2518c690e4e232c57685ff18c124ee1d587ac8eff056c0be44a398861ccc44d8c530b362b14633877f1856148c2518ac528ad1dfe49d8ac518ce226c6298c430b361ccca2b85270efe45b43008c4b1c121da249dcc430e66226c629859b158a319c36594570a4e24ea704c7111c113ad610495929c1317c463047fdab7e1ff41884d898daa239a29fc53f13ad2b1644d8c53110e1b046218ac51b1206bc4e6820903f208145278e090c42211c448882d13ae31a41d795e517de51946254e0992a6255c3008a0b0edd36264e688870d820cdc4a989571b12312c2f987630e2a1c4470486012a4e3c94b1087691e165434717c2332c51382644d88870d825794634857d186e310c5b98c529b5318549494d8998862b1444d888718a6180c6c4861f0a360c426c4cc430a8e226c6298603108e20b41fd8bef22e608145274c61a256221a5b9c73327ed2b1644d859918a52a861a5917e952f16ec4c84a0d8d8e2a2a4edd3250e99270e8a2922e911311ac4444969885e) (ReplayFast.packedGroup 6 0x460c3b452aba55657e2971d43d080909b62bc89ff0aa2153c136825b2b194b6e193833101a14b3e05d831900ee0a9a1c5c76f03ce0e2a48ec91d212d4b0e05e80cd042d4ae62fe92bf0aea154494d50c7881a431a959c3fb2cd64872956c6e10edd06f6ab381bd2543184c3b6529baaca074a055c5fd257e15d42bd85510a9e559405552938eda514c3b5528b8b92474a81fc5fd028a2dfc8e988af00b24e92443c88712490c7e15986cd28c640fc18f52898e7a460c97840ab8156113a940d3eb0fe149de2f581e70ed949c61549277054949be34682a6a4cf0aa4152804d24ed495eab49446a34f597c34742e5a3360b9415340e5842a0342054c0e50151000600091a69037000440d4ee180023b82928c0012b2d468600091a09ebf00047af51838002460a562c001158942e600090b8a18f000486342638002098a79fc0011e7d242e000890a8f5b00043d6489d800222723fec0010ff9293e0008a4ea41b000490646f980021be21b9c00106e51416000850482d300040b4430b80020c2a28ec0010a39078600081e08cdb0004336456b800215aa927c001260100260008008801f00040075249800259da91cc001259d48ae0009556915300044545225800256ba557c001155d48760009592a4330004ad251b7800246da909c0012bd5282e0008a0aa4230004aca5001800240027bcc0011ef1483e0009454a4170004a9f5207800254ea902c0012a6d0d660008358a4070004a644971800225c2900c001273147fe0009342a3fb00049834937800224da8fac00123e927be00089eea29300048a4513d800244f28fdc00124250cb6000832ca21b000488640d180020342878c00121e147e63608c5290bb219442e51ed8c1e57e4a8585e6922f18fc39b8916a3bb00040508925255e46dc0e951db855e0c749b449158e8a24ea41fc6cb2c9d1b4e2f6860f107d1aa635486d2907f3e2c41f871b1e59232e39683530d1d1c1621d88cb0e0a1c1c48a86589db74ecc76d51b5885e406431251918b5e1b4a8c0d1090e220ccc8b6c91f26d208cc189c2c72c520c4c3b541a581424abc0e98499034944e610685c2927700041fd893a84a31d1412848558d8e028417746ef8ef6215437750798d8259b21e8c6410936151421d91b5232224bc41283d120f144b624d92d6a23300043a293b924261da2867c3b926b10e8e000874507453f16130832f076a0ddc8a582ac9eff00043a193a90dae1db418d89ee8aaf00a42ab46d3a7663dfa19dc0012b2e0cec3694ec19d824d627c7c73d0bde16e47c5c0010c1e241c8c18f7d8c1e1da27a4c00129e9319e35f912c8673078c0e38216865300040a0954280630004050891f06520ce42ff81d31dc214ac01884a718ce00a4ab24f279f8a1abca2e4ef98c8a3be2675c26f0d8a551a5ddc86b067e1804a714b9b8a861e724ffc9ff06e927960a289e50e4658b25bfc14513ca1c8c2ba4ad58d7e26da563c3750e4622ba54ac5ef23012826366831e92c71b843b446a38d46258a4ffc7230af1276e3628a8a933709844f2477f8b461dfa4c7c14523a5258e398896292f31b3425149638d9a276a29fc59b0a7d247e050827e8b13151c2c448a3828a58b43f2c72306e11a4636089b6882b150c50441f78bea18ea057c6cd0dd902ae02b9488811b4a049a58b6e80cb2b541f28b74805f4b8c4ff806506ae00bc00094de805f0f049ad8205005e16f404680ab07824d6c1029189015e0426399873516fe0f9c57d40af93fe0f049ad92e30e463c3c102802f0b1e023412180af07b20f6c5638437159d02be1ec83db082a2b3a033c8a31e6657248694065827e0edc8c4938a805f04fc1db918900ca4e2c017406580ca019c0d1402f827e27fc97187230aee016403585750bf61d841db899106ae567c046871d123e46248ed802f088202bc0fb869126b61c743d687210e3a04240d182930d2e118c85283d90b3e2eea348c3b713fe1c743b0805900d607dc390935b0fca1a444b147e58e421c743f28979051e1a5c8ce962a92f3446436e896388c616c485247e5819e0c3c88c420f86261c5a0fbc33d041e5502057c3b726b602ae1ed90ce811b084c971871d123e1c8c09f89ff076e3df40fb85792c5a031c2f7935b04d2099c05580af1a4233d458e8d0b1a1e2e6c21b851f0c0602347c591391f1d02be09f89ff04d20edc9ad92e30e4607dcb168f7d23121f9405786ad102d02be1218723027e031c2bb858f0af217bc13480af06ae258c4bc8ce9131e537a4b1c51f12c502be6868ceb0a3e1ab4057498f8e661d2c44788330e421c8c7a490eb08ae12642164963815e34348b68d04815f258c6398ce90e6a02ba4b1c73322da02bc67548a39146263c79348918a3e149c67941f7876e04fc9ad813f13fe01641db91890fca4b8c1ab91db03ee56342208205102f2e4c1f38b1483ef04fc4ff8059085e3df41db91890fca4b8c38e891f04860d5c39191db03ee2e6c4cd802f1e1e081467a8b1d0a3e02342618817102a4cb469541f7876e04fc4ff91db23124b8c39183570fca016421782430b621ab44b195d3005e3c3c8fc851f1122477454a86010bfa553c04581f692c747b44b151f998de47b639a8414a3bb16c420a873516f20f9c5794f7d876e04fc8c487e525c61c7448f89ff04860d5c39191db000231dc68c8f7d0e6a)) (q (ReplayFast.packedGroup 6 0x43c43a28729284e0d6479f94e502c5059600e80730e92059491583a723a905963a287290f8a1af4abe8165071a56049f28359299a43c479f816382c61c94ac281110cc6100c54a9401037101ce00e929100e5059e38f860f13d23df2069c7450eda1dac981830f050a4b3c00b941923e20e42039d4bd00e600741c691d480e752f48ea801d0f8a1af488c86d900e6100c90694e280e71f1400e874500e6111ca5e939904ca4ee496586bd22321b640b38fe101a60a6c22a91490ed9034e3a2876d0e9217140db905d003a1af488c86d90e520de43e2835b08ce086c0df905721063ec484e909305fe0fd427d900303d607bc1cb8fe714160a4c07b81dd01a606cc274435ba61e040c07f957a82cf1af488c86d92772096413587450a565324201835b02ce5612223c01d088e1004a9587bf0d8a0904362866f2afe014c177552b888e10041fd8073003a1b0c12087bf10aa086aa6fc09b2afd473e7bd8384888f111c03994bd0e8a1f14981893b1df53ae68e782a68f7f111ca5e94ec888f00743e286bd22321b6422384031416483422a80ed0709111e00e87450eda51fc039844722c647c400e86bd2b421efc390911927721d143e283a1052a1154a5092188f7f1d143b691190f8a59d4abd81f31415111e3a2876d003a1af488c86d92b421c8438f93e52772111ca6487bf1d7214ae3e2920d0a551efe00e80730c3e0532039c01d29be01cc1c68265297a54343df94bd003a0e341d88745260654ac1428185072d4f269e480d0871b4a843a287c527724d84a9b80d080e700740b294df297a1d141c6950d00e60a1498183fb040e277aa95c74526061dac142830f0555537ea5e801d0e921704a6f91d4aa3710fcb2e5393809a1d4a039c3b10f8a4e4c154807311510e361d887450e521f14b1e86690cd61b0c49d838d05520a9403a8343061e10043b5438d8e8a0a14981838d2356546aa6fc3b10e8a1f1435e911902ca09aca6f88a902c64e4cabd828f29c5537e0b2826b0d7a446436c93e507621d1439494df299254fcaa184032a561db2a6fc35b29bd550e36c87c514164834aba553f851e453422a41658d7a446436c93b907621d143e295a12cea1c84068840302c952f600e92910f8a007491287451276004ca5e801d00261f1491283dd2a7d52f635794bcaa7f1abc5ba553b8512499ca4153c98c22460a933c6492792106ca1251198f8a1bec88c86fc8a5714ac22a4385855a0e1415343918cd61c841c84b2d87ba0f943578b2c87231d141d0828526050e1e1c3839124cd54de906853308a9546e1d8844d009a0aa4156828522454ee620086db277153a622094e8aa33110cb2e550d8d5e5432182c2690609391e1af83e300c92b162fe86c31c8e58bc0998ac4aa231544a134a97952e5002a86c6a718c5542e5b883d9180553d61f183d71729301ea7a8b7596ea0f646034aef87ce2bbaa7ac3e32c19475635786a723a953b635786a72986318aa13c26b04b256328c9c353027e464a182c7c50cd60c14325864d26a148ae32487470f8a520c2248441284e48aaa74c649089248aa282d3510a09539679f959e958b560439487c50cce1c7c38c8ac4a9c7242c22a529184d24a42a6fc163073a0a4c08181a2967b16ac59e54d78a1a453292ad25505d953563e2866f0cd2112445454c98f8a5322a66c7290f8a22a49279408a9935634454843f281114c6381852b8a6214ac06854b1867a1152a4dc4d712214a863a2840325414fc656793f0a9231a9c6b753a5a7764e92a44c3dd276d2b3e1f083df159d51e61ed8b26969f0f845a74b1587ca2c52a08c3d919b950361f08b42a66f2414368401d8d4e0072555caab0b4e2a6200ec6ad28220074a068c5905024cda620c3dd188151d62f68762803b0fec00e547383221d4aa32c5850a22040200ec3ab26420072a2eca952c221612080c54d0bde3d3c08085e8a8af0f8458754558e561534392522b8e5643c49155447a88e1c02a29c42f22c936d6a748db48da31b441f083e707b62e1aa23d57928831d7438142218d7e08829a8c14726a150f62fd854f21e23cfc222857aa87758c42ba4ac5958a15e2a0cc05928e95046a08801ca82f16aca8d541185121d1c9fbc6d5275649a634986950c9e49a29f8cb2707ce2e929f6c3d719ad0076356801ca7d70f945ac53dfa73a146447353dda7ba0f741ea8c06a7bb338c1eb8c1aa78f0f7462253c38422003a9a8c1352b1900763578d1f003a4d425abc3e116ad3e2e2f68f8aa7374e6c57483d716294f0660a8b26a77f0f7476b539386b651ca00ec74908c61abc9c98747120a0d4c3e2801d074a0a24aad5393a72631729dec6df0dba03421fcc3f902d50eb61fd83aca7770f741ea8c0096df30041ec8b6ea74b4e9466e5309a6122c9a9dac3e7179530561f083e518294e961eb8c14a7370f6c1f28c00a7331f1448a539387ae347a9c8cc5926f70f945a9535187b62d5a8b9d17316ad4d2e1f08b52a68b1b244db51dd8bfe47724fac33d13ea1c0435f914c9eb71afc7ad5343933242e29a0c145133242e445753278d7e50ca992c13f13254c6e85c8574815702ac05092b8a62f17dc59f53118bfe0692986c6171d8607b42c24ef585663bd21b9c5bb06e50eb63a283ad0f594c1e8fa82e8a60758ac3b5402f827e00ba980d0f10ae94bfe3b082f0a307) (q (ReplayFast.packedGroup 6 0x353e3a4821328d53366133805706ed29ee787910c935b1cd46a78cd914f626b48a4c34b0f3a44ee2a58548a233153430795f91eae1db25fac99917e944361aa935105b6482a866c5b10b6e231267cc5432199260667b8cf914c626042a390cd82b6528c7bf4b9f973e2e2c5da878f14611c360ad870d22fd4246307927695870eec9058ac2a1070ed439185510a9e3d2283fd07f21993f863b087250206475a7eacfd516ce0f645fc4fd587c6471a5d3d489174e4eda58dc42f2621205e40b83d92329191e3238b1a9fa30bd44504fb79aa626bc6a24f3f8d8e3cfa7cdc3e11691191e1ea94788a931f9c0ad917f07020894181827d0f921dcc32385490eed06c636b87430c1e47b40d885ea9eb31d0c8d04ac3a42600a47a44273828a2794b16827315853d3e3078f7e9e870ed419d4f3f876a1cb4130832f25ce3d441754f15805612aa19dc7430dae0cea55fc50b0a1a4ea2145c2672691070e0e184c0812f025c1458abe9e0b18249954ef58c063d0a75cc1131529391e5f485a717c5381e285959096533f441f28b289bd34f1c6ac4cdf87ae0f7466f4ddb8e6a1cc46614dc19a1a180c682432581360c926dac3330d823f5c87682611d71305660a93089b4747341534d9f80320954ade4d419a8235226bcc5ab1b692eae3988baa955759bc5554ceb867a0ab4155839f062e1042666d13b03da054c1b84bf5828a4c6a5ead1d326aa4ae25b7c3d919b50e1e1c383d907ae2d7a5b1c2950e010ca656d826704ae0ca22d2c3df0b492b6e1b783770282482a194c32924160dc2069c0d316dd2ae655c83df07aa2de255ccc6d07b22dea479d5d917ea49645b1474f973e0f6466a428b87b22b6a04bc3e707b62d82035c06b0e9e1d242318097003a1f1435786a7199a0a2c36292dd19d658f488d83bb0e42192c2178ab9140a16dc87a811326a2223c4798dc085171d3c03586af0d4e2f541ec828a9a4b0d2c77a474f80d6025c69287c50e9e35e435e82692a8a5684390948e9af31ab403586a7012e34945e583d91a35349600e8ce38d823f5c130833321da0bc415382a50776466a5d5c7330e6a32c23a7c06b0e9e025c13495a10e424664368474f8d4e1ab43a74ac5876a1b423a7d3b516a5025e04b806b0d5a1a9c3a7950d18b22b14596c5fd12212b1635686a718b231fc353934c8e9f1a9c35786ad012e01ac00e8b2d1bfa3334703873517562b146d18d2519c61b1413295810cde53542178c5b1bd2126c3a783dd111e35e440594dd126534962cf8dda99c71abc353806b29852b162218ac4975701ac35386af27d62cb604b806b165a1a9c35685fd1222338a596cbab00d62cb20b3c5ed02cd18f692a82ea812f2eac03586ad0d5e1a9c04b8dfd18c6370436282652c7a16ac337863d085e007466683470e6a370449785431bb5025e35386ad175601ac04b8d250bf2244462c86ad00d60f7410694909a4b2cb436086a70d5a3f5462c4b2d8d823f5435386ad26f5025e5d586c10d4e1ab40358b2d012e31641998265123e537c17840978d82349439491090666099404b95409a4b1a9c356806b19c70f5c68d4b2d80d62cb45d58c7f8d823f525e7c4351b09059e38c8166975701ac3538b99a9ea542a596c6a70d5a4e42577c6672a812b0e12f90f093d317f40a2901116fe15d42a8910c92e7126c95d43978d8e4a721adc60f22761db2088c6492a3101ae088801300d60d6a182c269073501ae088806b072e1f1418289539212466449dc44106aa4d4245bcbf107ae31fa3dfc2692bed199e07382ec8cc722dc4b98f1509023c82295cf051e0e11f484844e9a3360ab2223c6c10df9100e8ef8fb680d70444009806a837b06f40d8860f0bd501ae035835b86b61abc0a5c14b07aa0f7c5cc414b97560f64671406b8296083403544018d86500a035c397022209a40a5839706b604443a49483286a1b0c29a83b50f8a54c41b783770b9605040359582829704441cb840104d245741da835729060ddc02b8213029510061cb835b02220ed413494350d8614d4a4191630e921f141b7837700ae052c03585c128e50fd613491bc874f0534001439786b61abc603406580ca391c57743918bda3d3a1c6c38d07b20f6c1eb8abe871b0e345b083e515850e361f383e315b50e1e5ee83e316f1044635686af06b63d6435786ad06b6347c0888fc507ae31721adc743003a1b543f793ab24d20c5c4a987c5067a0d668a4870082231abc3568bcf0d5a1abc08842858f8a47e2120c4351b3d05968c383df2821058e1ef8b8082230f6468f40d387ae0f8c5c94073a9b2322a00ec16300e61d1400e87c502ca1b1400982652c7a19bca6a871f0e42110c14283590bea4a84069816713b606e42008387048204448e7856f06624f221acc01d00e64a440b28013050a543413286c50cde1124ac092dd143e058c3a487c50b9254cc596428584ca1b1443f8f9a82cb059400e8285252253b20b2c073003a0d6412c87c504d643c494881630e8a1d24324942d01c20594a7491690dbe1b743b080010b9227bc0f84359850a0074039929124564752145c6a71a490a1600e80732522058c3a487c50d7a55f41c6958127ca17249cc953315b9059632487c52b02199ca12828b29d1058e00e83a700e61d143a487c502ca0994135825921e2058c2208a9712762b720b1c26b04b2) (ReplayFast.packedGroup 6 0x128c0358751111a1f9c4478851030219c41ee944b2a0e35c45418c8f07f20d1c1c0817d02260d9408e865d045a01ac3a8888d0fce512ca838a83191e26f44dd823d070204540088303114d0fe621886430cb10e76836891e830304240c082898e920f240359186830304240c08adc845f14848774181821219c4035801313ba08bc3a8888f10a2004c39585f5182a540c8958f5282130e6c1da839902121d1c1a98289231206041ce428b967a169c2cd8b3a821304241cd8399005e353a084c399073608141cc839b05164e2c561864f005e01ac1fc8109130226943a58549111e205c410949312d224221fcc8c3073500be1da87bf005d0e6648283530e8e0e6c1da80ff85120e748c480ff07f20e62482c39b1322163c48283b5136226b4106944e93230e6c1da899100d61d248c3499193220e6c3a48145133217f48418575136708342e44991920a0e6c4c889b3102e26944c0806b0a9126ce1da864904d2524c484805724e9269686f8b0d07b22b224c8c90507360ed43a48991134a17244d689b1a46a569c0b649ad935a0f9c1ec8a1715e623b458749ad935a0f6c5168b8d11da2de24d6cac1159623b450949a5873626449c58f4293230ed43a38353051246241cc839d026a0fe24c0c98107ce0f6458c4981972e0f6c56949059f8a0e6a461c32f076a4b9c130872d1e7e3d42274c3b526b6051c19791f123be13a21cdc1170736163c46186d125ca1c8c4c885ab0941230e1dd82611e1657dc3d9c5ab118d1d3e461945713010e6e08b806b0e9e1b444d38305120a0e6c0b28ab904861cd4a67474f822e0eec035801304c23c2cafb92cf118e191c2a4d6330e0e4f4a250c74f07be578a08bc06b0942045c36889a7173e2e1c2c7927f2ae2051485c94ea82ff2bd41f38b7a823f2e841f38b22822f1284a27828118e6098400984a10ce201ac3a4874b111e22344108829135a171450c817f0f6635946a98a7f191626cc4d88fb71ae2351466e815b290e044c08f81170696357c2a485f324ae3f623d9c17f094219c40098281135a01ac639874b111e2194428888d0f662c949d0937f258a19045d4804519aa321453b89a522912c960358c730e96223c9ca8cac8f6701ac1408c730e96223c9ca8d3e82ff286433884a100260a044d6806b18e61d2c44b884b111a20a4447882107aa05fc6888cfd14d631e468291650a86056c2c5846b0c4905fe1ea806b18e61d2c44b884b0f6622344478851164a33c49d08ba919f6298c638815b0c4a120c0bf4ba98c822ea2678c3d500d634546568705257a46d46784b2587aa21446838cf71a064e849d9842f0c4a40646744a198ce212840098281135a01ac639874b111e191c9ca88c6935b1d2411781450b9202aa117c06b18e61d2c4468829111e21944288647259e4e849bf92c50c8210bc022822f13022c9450c8ce1290e1dfc75c89ac99c331b41ed8af4943328641ed8a5e964b2c941ed8cda9303230c66b422f87c20f545898af3161e285ca43822f1d721dfa250c06b09421b444d38b9f13022e1a5cfc74706a60a241d2918907320e7409892a4970f1b4455c8c730e96223c44688210fce2e1c0b2864904d2524c2178b9b19c22e7c1ec8cd522ca335a5cfcb9f22ca2e82670c3df07aa2e7c8b28b8c973726649034b8798e61d2c44687e7111e2ae43689657299e1904217824313ca33845c383d919aa2ea466b4b87973e2e845cd8b8699c31b446399657085e533c12189e50c821d2c44687e7111e2ae41ef83d5173e2e345d4c5432b863b7a4d3c9a717520f6467049a787be0f545cb43958b6e0e52250c72d130243f425049818e92163c95d934122860f544c085950b5e29924c0ca630b4633da4beca170b462c3a250c28118e6004c03584a121e61d2c447888d106620a44d386470bf226040d88cf912fa0f5469a4cf998e61d2c4478821086a0d3400f8dc8934f31cc32089a698e71ccc39a944b07aa31ca4d3c06b0e96223c4468833105244642fc81b113023b6c4be83d5190653cc3ce497d92fa31bc5308cf919d126062fc81b113020f544d38d410c023dfa4c0c98118e1446658f8edb118d43ce03595990e6a1d2c4478cad10424e549658d9c995b33fc1ea8d48894309848e687430502004c0359119261232b42508646995b1b5c3a18261133626644f289ef0e42498c14386df0d3512868798b1f0a4210dc2509657093632b258fd25919a60f6c58f5309a59e4d044cc862f1efd4b3e9488b2b99c20f6c59552cb869a374a95dc5b70b3e230c532529187c20f5458c4aa58b6e167c552525987c20f5458552558d824b824fec6c7013227f264ac439086e3254544815b1b054946363826126b64b9c1aa922b24ea027c909c2f124260bba915c855123e484e19382c694f71c8c1b48a7aa3e34b9c13082a3233601dc9c080bb0e2d040608084ab019a054ca32424d89660b240df80a11f3200f41268094a3af06dc852435b8e460d6cafc51d5ac521a52229d1ab00ae114a8e7c5fb254613948a28066a39b1b04199965b1b45471e066945c89d309842749380a37b1cb405694ae9ea30ab47a886092701468636e9250a32b310c8c3c5c7214945a69c5833d07760d649904a79843203a4078944705550d6636a93ab07fa0d6232dc439086e339a1cac59f14f10b56396865b05aa0e528aed56d0549)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56c322845b0cfa4cfa136c26d02c223ca136c26d0ada19140b0817d00222eac035874b111e21444469343028a11acb16842f27422ef422d8c610d9652b441487e702b61c3437c858c8adb09b40b0817d00222eac035874b174e223c428806b26860514235962d085e4e8499a426d82c205f40088bab00d61d2c44687e718324d0c0a2962d085e230c136846b84d215b2136c157179905860be887f0e9201ac0088bab0e9605f4235870904da0f244468829112a217c4538347101e02dc2a08161023a116c2a38a851ac2056c2c686012a4e5564a91914502d63f8a0b0cd5904ee0582407c011175601ac3a5889510be05f423587090e9209b466f88a684db17f444a885f111e21444cc814504c224e4136856d085e4e8440b4709975601ac3a5888d10521f9c54195071aae35dc22d870d0b1616341f487090c023e0499f446b82fa21fc235478f987e540c610446b8e9201ac0088bab0e96223c428889510be1dec44687e7105205f448289550f1e11ac1ee880e88d71e3c3a4806b00222eac3a5888f10a2225442f877b111a1f9c414817d120a25541e489691bd209dc23549698c8a223441487e708b631840ad867d8e1a163436586f888d705846f442779552476c35141618c8a1d2c44a877b10be1b340b082770cfa3c9c121826508d64cc46c6478f8e9201ac0088bab0e96223c428889510be1dec44687e7105205f448289550f1e0f74526478f92d200443a4806b17561d2c4478851112a217c3bd888d0fce20a40be890512aa1e3c1ee8c0292d31d24035801117561d2c4478851112a217c3bd888d0fce20a40be8905188225564cc9343028a266c13089392c5a4d6c2b6842f14f64e844aa8969023a116c68f8ab507d61c324b4cdd51b1a1b349be4955956637443c78d1a920b05f43a489051272479a49fc2eb05e243b4aff49398bfa4d0c0a2925529c124160be8011175601ac3a591e7111a1f9c44a8807002201ac4cc9343028a266c130962d26b615b42178a7b1186055c6ce8dd321c63802461cdd9156e1e3c69148a7981e305c08e8c1a901f294408e8a468f7f2c1457d811d160105f60be86d08df30fa4a73417d843649540be469f951a3634a438d9282fb1d240be83c90d3e00445d589dd1e6a0994035874b112a217c59482778c8a2aa436686a3055e19fc18e82e904ee57fa0bec69f04ca1412056d38f02fa042c39080ac8a0b4e14362958125ba19bc22485048d3f00445d5806b0e96225442f86f90d3e1efc5aa83e509451a7e3a480110df20f245d5806b0e96225442f888f10a227749bf8243101e2ca46f4845b0d3e425c13b8465003649c2407c06b0e96223c42893a1112a1dec42f870516511be60088bab00d61d2c44a885f0df22224407821a9113331c6618cc5023a32ba407c5f504c22eac035874b112a1dec42f888f10a256649d09503085e27fc0a3877113fa203c03b92df113e153c2324771993a1c1464c46f9843609849c7816d00222eac035874b111e21442fa87710df242947fd88890c824e8421785730a82153c441846506f6227c14c904a911301ac9c7816d1ff617d4a8386bb02b62adc22d815721ae10bc23284250ae51dc65d5806b0e96225442f87710f7f1efc40bcd6f1ae604746a947bf97561d2c44a885f281a2d5c08e934a8ee335c41ea8d1c8df317d41308011175601ac3a5889510be223c42886f92742540c21789ff0226203c3b88d311a76047469b47718e96223c42895030ee21efc7cd480f8bea09844ff81470e5627f43638077239d1efe3bf8a928ee31d2c44788512742540c2fa88950ef6217c38287710efe2cfc5474771967e363a382c6cd1112058237cc5f5271e05b45d5806b0e96223c42892911aae35dca83845b02ae41ac7fa842f1a72119c2879625245d1aee1ea8d068cdb1c8c886465d920e3d3a321c5a70e0906c601281b08b1308f44b8456d973609ca1adc71d06b509ce4cc82728acf26644f4451d8a5e319a218c5fd16fd0e76186919c860703c479d424b8056316a11ec64b2a3508be2a78f0e845b06540e6856d029908a62b386f880c30bdc407400d80c200320d8c0190cd900160ed80048303123c7274169a70a05a20bed3850a39047639b8ef88223483c56d41098c824e849bf95032caa10bc1218129183d03ee1ea8a3e80231cac00881810e9204241e4806b214a172426688f2802304240358011002603ec088811587ba0f8c5bd41118e920f24088801328b60f741f18a2f17422e740ad85211fd2428cb09816e81f70044088801300d604243a888950ef603ec5ef8bf117c208bc5af40fb821251843a483c900d6004485285c90222004c0c085fd022a516c2908f2721461b2c8b393a88023004403581090ea2060433880fb274a0f74a25888f10ca2144446806b0c824e849bf9503258a092c479842f04860d840948883190629d469889a1227503ee035875128c2047407d93a4823b01ac08e8beb14961dfc61f411d80d61d44447886510a219049d0937f2a0610bc12188f3023a04a40358c210efe290a094c8550d764aba07dc113111a20a4447886510a215640df864127424dfc96283f9085e0114b1685410eee08a407d81290f421dc402f80630b1624fa08ecbf1073a2f8208ac06b0ea222344148a4328c224e461081b11efe056c61186010b11004608489550212) (ReplayFast.packedGroup 6 0x51c42ec84af0e96223c08bc821022e35146a9834d1a69045e4288549022d1766035873528e21d2c4478d431aa235942a186410f3a336a257c06b28e21d2c446888f095e23cc0b284a11752335c1ec8ba0895f1d2c4478865114e02843638d451aa6150c8594273a1ce09ca1fcc66d06e10dee121842f13c909ce2fe8011027201ac13991d306f6159c48884430d02423c609437b80221cd4035813904e6474c217965707f23592139c01102721cd41fc8d5106f612bc2fe9011088609cc54a88050bb112be035874b112a217c2fe89111ad604746b3874302724044ab88d330a6a148479386cb0d763574257849b033e426a35dc5fd02724044395854d04962a542248f412b1a08ec7f9437b86f635921fcc0110bfa04e403583f920222444340844304e62a5440288f28d031cd43a58897109654e44528d3a87f31cd4035874b112e212c1bd816510fe22946b9437b8e6a01ac3a5888f10a217f409c87490c82533c9979503048610bc54b89e5152a15042a788f31236201460540118d020dec1fc801107c219f2340c395002119f62cf8a1c8cd30f8491943f98e9200442c783f91886162e2fe8bf48a9729142d38a4887f34ca41bdc5b700210c7645189990882044215bc143026622a2144cc331db6309213dd503184909e600982650d8a24fa124c887123d05fe13c817e848b09b47948bde82c736fc8358d8682c3148426141558a4e02ba0a5c7352ca9047e366833e822f540c697411588e23c32008c011022a0a2408b8ca714ba32cc3be8b03023e2ae4134824c823f045c08a8cb30022329c52e877d160643dc447854300d633149d98c9b157201ac05086c72166566465e4117822a045c35d8d56822f004408a87490b8e045c54183d514dd045e035867c822b047c55c811500d60a2408b8bab0e96225442f888f10ca208408f80110d8a338c0a58161196a0554658416184d2058452d8977049a1efa0b0c34d0a861b14396811d016e32741a28a0521f6044c9768cbe82ab1a8ca31831d055e594208ac11500d60a2408b8bab0e96225442f888f10a2047c008816119c6055497c816282ab2eac3a5888d1052225442f888f10a2295c4b3896b1942328c6528b7d299e19041fc8c6108b6092412286cf0d0209ec3e487730a9605542c5416197562224b2a814b99423294a368ca8823f045408f8289022e05840a5424f8a861cd41bd414ba1ea225442f83d507be1dc40a5811d172905860b086c5051209a43848735223619a42178721056e3c7a126d3850d8a19a4390824e82c30a2408b811f0e12045487a889510be1cd400887490b8e01acb2a870d02ca1d247b3835f21ea22540358261049a058433e880e8e1b112c386824121910936811891f049a0a54112904a8e1b112c86484351b0a04746c6411f8e12045487a888f1042004414488bb0e1a09a408f95a1085e1c8446183e107be459456548c38d7a2444a4785ff2afd1c3645d87090e6a59540b24709822a43d444a877b111e219442880110e92171c0358289022e230c386867d0e11241634191f4918722ec00884a091770a2408b8ce28513004414448a7a99e1904b2b8817848610bc094480f8d8e0f845a48b4516861b34377477187be0f545c6470d9b5e36b43228a0915521a8c5da82af063a09848dd96511b061b1487493a11b55058687a88950ef6223c39a806b07c2289c5118a2114122aa435194cf2766284c157831d04860582384ca9b153a19145048aa90d4628c4157831d04c246ecb288a890d8a43a49d08a988df30f841ef8ac8823f1af488d4115a896004403587490e96223c42888210b8e04546428a55190e25dc97c834d15ea322c64185ff023e321ca25874b112a217c646811d1222324208ac0110e9201ac2e38115023f0e6c384411580221d24a25806b0e96223c2e388950ef6217c42886f91a7e355497c8d530e1a0d7c134811f1ab20454811411f84d226ac35e95a119c61c84127811e8e1b1d24384c3c921491be6008944b00d61d2c4468829112a217c37c8a771502150c1bdc645016e116c340837b11751be6008806b0e92171c33ec15b064348c47fd424fa91e551208ac645022a2aa436686a3015e089c8bd80df06425074127458d80d622344478d4b175235ca2b6c88d111e351c6b78ba91aa90d461f083d515e509e61f083df158109b61ee83e115b105f6322873882c346ec50d41158c8a1b3c13c401182c205f40088bab00d61d2c44a885f0e9209b41e4856d0b1a045433e8c87023a116c1a88c908cfb0584035856d0b1a00445d5874b112a217c3a4817d04da0f2408a83dd17ca047422d8bf106a31af4ac08465212d04565d5806b0e9619f408a8645112a217c447885100d62f94496892917d62d7c22d8c6126fe0fe412282490d021b3c5ee827b0f921dcc2a58351110519f63228bab00d61d2c44a877b10be223c43288510cfa1be41ee8c8b2a06460464146f990ca21445f5937f2742540c121842f02522f8233ecbab00d622249bf93a12a06090c21781290ee116360b0826d263d15b60b0826d00222fb41ee8c8c84db05f42fe8011175601ac3a5889510be223c428874926860514235962d0aea10bc2e495992742322c444893902c505860b0817d00222eac035826d0e1223cc3a5888d10521f9c447885126860514235962d085e4e8453f8d6f1aa6)) (q (ReplayFast.packedGroup 6 0xf541cd81a507c2093a056c13f01590c7601881650b1e1cd408b806b0e9a223c4288011063a158c1bd83e107aa2c341b9c59506e62cc21bdc06b027e2b1c1bd864784864cca1b9d5dd16850c760b28031022e00442b183e10e1a0a2a0b2c31d006201ac0b286470da21cd41b9424f8e6a1d344468829112a217c587824f162d191e03586470e6a1d34446888f118e2ea43a74165806200441828164894319247ac41658022045c018831d1e161cd4035874d111a223c250816517521dc21b9c74d111e208413788c70e9e0dcc8b2466999de34146868dc126ed083e38e9629041e1daa2ddc207159d0dee09f959f0e461c6c2fa85bb0af60dec8de8ace86f716ec81f431d802200c41bd8169063a067c2b3437b86f600c4008813f0e121b42055c999027e08bc33692e9033e02aa2b1c0111e1600c21bdc0110e6a00c4035837b1e1605921bdd65706f6533a018c6690062045c00882fd040e0f842cf8ae285fb16c42cf8c3c834b167c67b412581f2016a018c03105fa04942fb81a504060bf2092c1250e6a045c035874d111e20842b186690d9e3d4c1f0834d15c51b3e1f08ae08ac7049439a806b0e9a223c41086690ac6517c958834d269d158e01882fd086717e4b2942fd822e01ac21982fd0cd2158a17ec2fd08660494018806b0cd223cc13bc6c30d9e09dc009853f18a11b3e62a8c451872150c85e42fd91e610cc092803100d619a400987350f1e1d34447882105fa0d3436742fd987a308417e8c448f1f30cc60f82fd187110ce479843318fe00c2219c0310c3e0494018843311e51b3e39a874d111a20a444a885f183e30841278c2888670994192c6bd064a55fa0d2c72927fe2b72092c117024a1b3c00841258cd200c408b806b002204942b181a50886268c3a4813928022504117951085fb148c30241a580d60f545ff88910c09049601881250bf62442092c0310d7a19a408b806b024a0f8439a874d111e20cc5738ae315be504c4878ae4824b2cb4018410991525682018c117002201ac018810907ba049461f85951869049639a874d111e219442881730c824cbc88192c5085e011412181a50b2a0bf461081250252517a0d2c59f18610426018811700d600440b981090cd23b5c39a874d111e21943209657299e4b1402281258e6a1d344478821111a0f8459088d5024a2b8a084c109274904962a18433135e04943bb410980621cd408b806b0e9a223c1ee886510a2042447940318022045c01881a50d9f081c4e841a5834a163c39a806b027217f42bd827b885e4cbc0e1403184f600c40088117040e4efa13dc0310bea00442dd8735022e01acb2b842f0af604e44e8403191e600c408b806b002209ec3348c4f0a7e3172334c3dd022d09ee1ee827b0ac73bbc334853f8a4e181213dc735299e090c3a6888f2cae0f74217864110ca214409c8129152a09eca81878f185a434461141c38b3e16c46e640318062274408b41a587ba0f84334859b15c500c608b801100d623cc0d2858f0e6a00c412194cf2775069609c80aa80631cd43a6888f07aa04e4018885107ba4eeca818bf6822f069429f81170d9e070c008873500d61d3444790510da20eec2b14681816a03041a1461d8e8616361ad872486e726bc21781130c3a042a0e1c0110b764c942fa813f015a15ec22188e106e5045e0d286d10e6a01ac3a6888f03861634396853f21fa045a0e1c58d0a7e069400885bb027e17d42ba857b264a1cd4217854f0a8204fc035874d265e223c4da8b271abe070c222943d27e2176612d830a838720cc4058d350936070c87c458d8b1a069403587350e9a223c42893c10c821a042ec93a31819176639a85d90e991a0641087350d02303c4d78c0c8b1b14fc0d2858c8f7f190432c94290eed1aee3208ea28b1b01ac56e87350e9a223c42893c12a063d4c36392e08ac7208413793d106ee10bc0898563118d14fe0d286d1034a1d3c29f86cf034a1cd4035858d04de439c3a5888f10421aec5028721118e514c08546bba1ce1d2c4478821022626bc463461d8e4228122c6c01102d304fc0b4456d88862a520b4c6d1015b05a49c2826f015a28148088449241514fe03587350d9e439c30e874b111e214435d889510be14fc2c6811d073615b235dcd5325f234fa29fc1a50c3a01ac367873521ce1d2c4468829112a217c3df8d651a8a093c29f86bb1add1efe3a5888d111e2ea4463461d8e6a1b3c0d28011027e439c035877d0c3a4fc23bec0110e1b04fc384461d8e96223c4288641265e1874217824313fe17eca818b1e8e130eec9ad44af895e090c1a283748d9f06944ef89c88d7718049d54681868e0f94441924d16411766447885106ca4dfa257c64110a2220c9d08541130909ce21f920a834b0694101c2070021045e8288116834b09cca388735002201ac3a5888f104220cc25785d91a8635441a68d330bfe150c4889165135e10bc08986810bfe069449292af04063574253853c8bb312bc035873504e651c43a5889710961aec36785ff0d8624442ec80a12166150c4528d588bb3176400846cf802212bc182873504e651c4035874b112e212c25786bb11e61b3c9f68c0e8d9f1cd43a5888d1052225442f888f10420d3412780131a6d1aeea9c8d2f0bfe24444528d4a8d032dbc5d145d9860a23ca2a4c305002112be035873504e6) (q (ReplayFast.packedGroup 6 0x17d401782150a5626dc29d85490ac6443c2a786390ae5158e31c889e8a9300bc27484d90a721b2406189528a7717d401782150a5626dc274839b228a152429d84e70d92234ca494549805e13a420d8461018614540fb856f097a2424364452ba48a01dc0a38376873714ac1cd453b8bea020c841887b0af112f62b783f9887a0fe2112c02f044a12be25785b30b322a9a257cab10b42373a252c535092602d4061853c892717ec84187d10aea10f409a866d1e9108961da802f0b924294112909309263c2488a90a1090246e48454493891e1224850928d2115089623e847508de3c2485091132115018611280610f011126361929c881b41fc870907d0dd24372200c4d925390e8e2c1909887373c348518477212d0dee9a88370861749b499e92f0815b02b4185858f04ee310a07fc3530e8e03fa185c3b506150dce925960b0ed90c2e1b990cf06163d0c128938a8617171c7b38269121249d400d805700921194185908a86e70ed43ec85c306e60dec206914f01de086406581e90c0e4ab21bdd067229e1f5c85086eb21490dce8948abd1422377c1d189b129ee3342056c21306f60dcc2e0946b076e1d0c1cd90a1015a2d446db8dcf13f634646fd90e50a861eb49e58ccd1bea400c20081a71bc502b629380ac87372afc3eb40ada25e1704a3583b716ba33445088ddf1b8e34b43d685430e760d2c6669003034e37b41cd8e05015a1004850851f1b4d0e6e320901286e70edc2e0946b1ece44bc05690a1073636dc6fb8cc11b9e34646fd86a506e50e6e293839a815b0edc29a87d7015a033c283850d0586427485386b320ad0e6e5ae83db1a590dee1db9129076e065425e43738c8a1b3439b834b0a86116c904435181e214ea18ecab71996056c6ec430b9e1211c4849428b887252ac779427384e62caa13dd0a31e0e12248444277877244a2139cfc5130109b621a849284bb1a7431f9084849f1d147c542458b6e167c45f40a38892050c54a40519282268c22185fb0d86404427780510002097405180bd01ce12c48b742038b6e167c551417f805606d209ec7451ef904ee29784a520c502ae48f8855061255ba039c5c9257d00c603980312b3a0046101803100e632cc0188073197a166c03587330e9604f464d801101562ae436180a1048a093a055c03100e632f42cd806b0e661d2c09e8c9b002205fc09d86c7014202ac127c83b194d04f60188073027a333c65e8cb30a4601ac2cd860483870f5c251413d80e600c4659873300d632f42cd874b111e208409e8ca7069a326c99395b4827b01cc018887f02772e0c1ec8c7c826f0c643b5407380e600c40088207061504be4d18941138e04bc09e88a8815b093c9c2826f27a20dbc09d827280e701cc13d8031002202b455c824f026e0c2a056c07304f600c4008806b15721df405681c30b4e09b2056c0ad04db32241f08f0b15f9070e64283e11e162be2056c751111a223c05681c304da0f8457f8afb0e662ea2136cc8b28962ea464341c38d8e028485e883b0e0e070c65740ad990a328c65083e10e66070c57c407380e602b413d803100d623cc14586c304da0d44643426d863a09b41ee861f04ed0d465ef8c8507ca150c85e8af4815b0044018827b015a01ca122c4430bf60912056c4430bf602b4479824582724abc4929011152a5112039c073006216c4145407384f600c40358751111e2194428807311e619049d0937f085e090c094824484f700c4185817f0a9209ea18ec28b1c8e169c1ee8c84851732241ee8be882ff00c41458bdf07ae31b2056c17f015a0912185c35119c109ee185803100d60c7413d817e863b0c741f08afd15ee2bfc3218af8863b32246418c8b0c86321213dc77d04f50c2e0188ab900223c2c13d430598e231dc63c864318dd0bbe5f18be90c862f8213dc27b00620a2e1ee83d517b909ee018806b1906322c6448c872896166c21b9656806300c44d38031259e0044785827b0062479a13dc0310022355c13d82071ad109ee2cd803104f635f403587350e96225c42588a484f700c40088d57040e1b04018873500d635a42cd874b04f634e4050887f1076352213dc735006201ac6b4859b0e96223c410887f1a92190c8b28d71085e3b2a138d373003e044c58d425b810e020c177424f84de1b1c1ba824f0e424ec2127c26f270a0dd4185872104e1070e3a6888f10ca2144320932f102e4dfa0d2c6c1010e020c73982ec82d30f5c6694165a102304208bc6c50e524f52018c011022e00c40b2858f02d206940e1825b060a093a12dc58f03863c2c3d941a58022045c018816502d2069412d820707c20f544638595161d096e0d2858f0e6a01ac09f961f085e4cbc2dd858f115e1544391871b2c3e1cb4563825b249e167c4f041a58b1e01ac3a481a528d6070e09f84432c3d06960d285a50e6a06946bc86412206090c997842f0e9a223c432812907c20a2a0d2c58f0e6a04fc13d961e82d3045c0b281a5002205a410381c2849f0f841ef92b70df1070e1f083df0b3e2b2a0b4c1a502ca045c2d281c302ca163c01880110ace05a20e1c1a502ca163c0188735022e01ac3a6888f0022070c1bd82070df221441f08372838716942c7873500d61d34447813f03862d3c32084af2205070e2c7873500d6070c3238430834b004408b803102ca0c7478580ad00d6) (ReplayFast.packedGroup 6 0xed638d871908590ea66c083d51a590e6643694508727466cac3437b861e0d0a1bbc6a70d5a36e21b8c37727f20dc48628473217d0dde2ee8903218211d485d437188fe11b4869436f9a4e0f546bd436b86d636f421a84391b410dae21b84391b150aee15d8bb886a733440ad8dde85ab1acc83242bb87b2340213dca8707aa29ca13bd0b51e2611dc85842578e5a095c8cd80eb0176094a139c0cb01720d0a137c02f0da1099ea7e8dff0d69097e21d8dc684af491403b804906ed094eab782e884a3172c7b34241848236ea122c43708722eba0d1cbd10d562f6a0a3c44b00cd04d609a8f96827715bcadd412d8ea6497c03ac075028e1244242848b1e2d044644f86291f96158a07fc0ff1db9042625d8fc91f7101d60a38075090e11fc79940759e3a1234862402f82120ed4017807506ee0814b264109a29600be03a820d00ea00bc10283b90212170c09688a2805f042403a820d0b8200bc2e4410984ee042403a81a3027617fc1da820d048a10fc7728110848b068c128805900ea04ec1da8245133205141fc425180ea04ec2ff8109076a08341bb813104a23b942c4425183460ed466c8075086204ec122c45108361d4c26c94328277068c03a813b0ace04241da820d19b21a3a09dc13b17ea112a11bceff20f611dc83b4231807a0b5c911879304a5068e03a820d00ea263c1028c43028e01d44c78205188604243eb8509113d051e1db81470902120c79b41479e5e122486e4109828e01d41028109034644e41dc812c827717f42ff844a8213051c03a8109122208c40a28431027615d2118c911028e2b542254109828e01d42fe85f30bfe17e4a3b844b021209bc112ced518960b1a084c0750bfa051c2ff844b04d2051c03a85fd0bfe112c12888b1076a458c66c8108828f051c03a820503460ee44519138834726cc03a41478346051c03a83b5136e083413d85090de627d20d1c075076a081413b88a30b75051e03a85f90bfe1d84abb4075876a01d209dc54f00b23d1422740ff9ff2120c7f7407580ea00bc07f80e90a5504d624684771f2104b68c291290e3a15bc1b840ff80ea13a409685f501fe57041b7837711620d540a389b706f604d421e893b14061b2209ac075025a03fc1b785f5136e0ddc0a3872109d204d4156833d0cd60e6209ac075025a03fc1b787230c724b7a07fc12d09d2068c07f88b1067a04d415540ad815a3bb209aca7d04ae0cec3de40ff834601d409685f509d21cb4aea82bb06a621ec07f85690ade04d4488844f14fa0cf4210872507260aaa09ac6bf282604ea07fc12d2baa01d409a8353057600bc39680ff25be0ea438d871f146a08c4112908281ff068c0968075005e0cf407f86390e024cf403341a389d201d40d1805904a222c412f84e904a222c403a812d0346016411b85f509264d1211bc5f50ade57541b888b1241612f44db84410d91068e03a812d09d2068c96f82371162420a11bd2df0e361d6438f85f50aee0dac09a8147005e1cb451a823121e2089611b889f048a15220d1c075025a17d42bb84e910f6068c13485f500ce45142739344834718e4096c4e900ea00bc0d195c106de0ddc1aa88b1028e0dec1128f45025a15bc20d84a50ea504b60d1836f00ea08947a28723005e1cb413385730ec223eca50812c84cf01d401782d50b91089603a81a306de0d541bb814709d25704458837b044a24ec2b8843d268908960d186790f7601d401784af06de1c8c3e885351085068e03a802f044a068c2e48f4504ce095c53e914f03ce453410c80b506f619b403a8225005e29f40f38219016a420c0d185c91e8a453c8a6833d04e60dac53c84670351068e0d18224894b453c8a6422580ea00bc1128679219e12bc13484a508c6191c79b94ff0d310e6633a853a844b01d401786790eb612bc1cc822484bf097c220837a89d301d401784e88cf301d401790cf0b9119d68a280668c8f12bc367437ba4160dea2bbc7e50af112bea2784ae84e71f942bb4225880e08941394179a06e05e47ed45bb9886227a2d9c5b30cee19e484c45b3a06219d481e43bfa1ca369c6e395211bf502b68188477206901d603a80ad076a452c1bb40ad80ea02b41da8a02876f4324860848f1e310b561dc95ec83fb3ba480f8477203501d603a964d076a09840fe8075015a29f419e82ab05aa1c04af9875285ab079c07882190a5a4aca0fec075015a171c1dc81a39fa646346754191842a282a096d11f237d01d605683b7025a191c1db829d0322084c208807523120dc40fe938b0e3a068c50587008347242c4fa850b0ed104b61db80ad140602b40d1812d076e01541b59199042657ec19e8257032a0aac894946b077e16cc1c985bb05aa227a1dfc3b7067a248c8b441a3876e0dc438e83bf03fa084c2e081a28df34d5c3fe41a3a312068a30fc3fd249102b67e280ad1301068ead481a2815b02b43a4861f1886171c03583b521491b3e8648f37113e120cb1290dc8d1f113429a866d88361d4a331c0bb01960862323c19106ed187e1db80ad00d61d2410991c88c0b14245db44278c8a1b349044237884e08dc34745bb86a61cb44658427046d16ce15585a58f7a1042033c66300cd158e31493e88a9323442d089ec844b02b486783b5044914ee364940b09cd09ee13d853b091e1204781453b9e1a120c8464225844a)))) (q (q (ReplayFast.packedGroup 6 0x274a1e8cce722ca33a21ddc5ab003d0ede2f685e4875310d48bc43a58aae08ea1ccc5f124f50e060c1904c86eb0444920807486df1434285876e86d334f46bf849b1ac50d5e68c8d010b22342a0e8c73b03a10d561ec8bd286a716d4aae426198ea31bc2c4826118f909ee322827a868b4d4c189432987fa56ca16dc5af14d109ee366849b0a463ce2137c54d02ce1872134c7211ebd098624d88ce849b180c5b941d1905e521a0dec57f070101462b68050836b162c7c54183a90a16d42cd8a32828b03cc29b41418bda183c0cf863a827f0ffc0da4131881644dc3b640ab8bfe2012049c09326e20744049874302820514098826f005e1cb409f853b0be60e64194864f0aa60b6c335826100263c2c055824c827f060c09f802f04de04c49ad842082830504137802f0a763c2c210414184de00bc2168183028a04c4049826f005e108400992510282158a0c1c145092614ea0a2c1d1028a4c5c3354145805e024c098826f0cd609849738013068a14ec0a28f0b2a6a158c1aa827b0ace0f543208d0b1a0233d464085430b2e53420a2c6d70e860512098c09304de00bc39683bb0e8614ec09883f50bfe060c2b18399092606dc25e866b04c21b1c050891f10aa02ac9098295055e159c2a0871f003200b42ec86930c82044c3658ed30d6d060e017826f026214ec396951d0d8e1082098c53b074a0eec049826f005e060c09883450a0a06dc25e83f90cd6004c2b18567087619040de83d5192652946ad41bd9a1652946404141897a0fe421d81b725aa15748bb81bc8263060c29d8093074a0eec137802f0cd60984009899b06ea050409886990ad60b6c1df41bd84f60d541ea8d0b1a1e3464a438c80830714ec04983a50e8600bc36b85f903061c841b4944d13de49dc36f8352830709bc0c182610a760e942fc9653005e024c36b874307760dd44cd8131037a47b42b1826906ab324c69e8d5b19ca358c6bf91431a9a1cec1e84269805e09bc1dd827b005e09bc1dd8093074a14ec39685f90306594c130899b06ea1d0c09884530bf21b5c3a181bd23da17e4b2985630dae12b43a183730ace0f546858d011a1e33d4640849b08763fb20c1c02f01260e940c1853b0e5a54742fc87430d9209a4a41835506ae0da40de948a86ab14ec0178093074a060c396951d0d9211ac13494830c921d0c1dd8375291e3f842a4857685b71d0c9d587ef0daa0b6a1a9c743292e0b6e343869283071d0c9d587ef0daa1a1c93441458c1e17b48f68f570c0d024e9c181450a76060c259826f005e1cb41af93270cd60b2413083b71e161b1c7b780a1123e006492890fb05420a542e283a9036e55141b7904b20463cdc7cc8949007a03543c98092828b09bc0c1853b133205149a182db045e4814130868e864f4b542b04281887a0a9a12bd2970edd0746140866a830707440c18431050209849738f0b06a61c8c38e835504ae04dc151832726764c0a336d5b90dc110c6335818326b10efe2258535036e172c1df442d850210821a9c35325cd0936a46824c877b36c422d8dc2872310b4b04839084bf097c6d3436d8862380a172c5130ed10936225946b0b8214d41df41d183064d6429d418383060b940a2836d02260eec1de826f005e19b412686750cf20ccc0e846798ac606dc1d486d10cf119d6172836d030619b4126814507760ef4137872d099a1b4a2a4c167028a568435842e58cda09841ba82e506a71b047eb83230e2d0b9613783a5077a0eec3368261030609341ba835702da0d4c0c1866d04c20dd41ab83550e3a0e941dd802f0e5a17e4a8e8549026e0b9494d45498c1e548c391871d0d4d14161dd83bd0925060e13783a5077a0eec56286f30a92060c33a835304c21b1428295bb22350d4e23185c9095e1bd41a98ffa8ceb00bc1d283bb158a0984379854904de0ef433a868325861404370838b0c2647fc06882e901d24caa37ac5350b9212bc87290dc8da7171c3694549958a1524379c3a51b6915265628261074a0eec1ba83550e3a00bc10d83130a9204dc153832726061014066861312c504de14687bd026d1b4e231844b18860dac86446919e2a573a33cc6791b010dbe2b1869d06dd074634886c103a20bc2368c3d51a4e33d412e8d008d9f441c8d1876a8d6b101498146b18b8e1b4a29dc26f005e14ea353c1bd2bf11a66137935c8d1f00bc210466b805e19aa33ccd75228635ec69e825d1a9919d64e088f48cdb00bc1de866b84de10820f7c1b903da07bc3b6426f805e09bc14080308c8f3e7c7ce4577a3561bd225dc513100509be2bb826f097516ee2e291d68aef16ec25d801d0aee1d248ca4629851e1bf22eec02708a2562a137c57704dd16ee25d802f266d09beaf3826e8b171c6c9554589aa5e31da2bbc02f074a00c22bac7351db515c628c863a8ad300c421045679afe0f5469545639a420f546ba454fa3be47522a4c2a11ef514ee29d83d507b62cba29dcb1d07c23392295c5092c2913a696d82a689b31ac40ba8eb6897b35341ea8d00897700bc01844a58b8e01d21a9c35315790efe1df836b2181124e2e4858a884310845d64135826a3afa21fd33d2c4a1bea1bbc36b06ee1a9c5e7443d809a444c9918076886334841598bd0885b507cb0091c712010fe61fc8cf488430f641ef8ce484831de412043f987aa34f21dbc2612455) (ReplayFast.packedGroup 6 0x45fc1f480a2864b024c4ea40a38dae0ca4051426f8aea0f941eb822b064a1cac13789e304f62c444be8b0f0c8254122bac09328c21d3444788510946540c095432584260c92292d201260d0c96049801127360c941eb83e504f6181c4f5857516150c96049812b02c246444f3422b8456084c04980110a4a176404b8bab0e9a223c432864907ca0c945aa8b531666216c5a6432587ca2eac3a6888f10a222342fa858f064a18749bf46498a4a17645d5874d111e219400880930426025c251864918b2309c42d8c488c9314945d5874d112a1dec42f888f10a219222ecc22b0426024c2ec860793d616bc22045d982c216bc4f345258126162c00888e30e9a223c2ec91728457098416480930b16101c00886071bb61d2c44a885f0ef645cc29283d707ca2d4c5998b55015e1b3411545258e9622543bd885f18b2309c57484a3015e1b341ed822b8c8a3f1c35185250cfe08ac3ea46078b16024c3a8888f112a214442f877b0bb22eac32483e5139a181c99746499756024c251932f0e0a540c614461d86c21efa303c7052a062cd22ecc8510bb20f945ac906b166d1766631906b1859165e07685388b23544c1f194168b170cf413086c11d6a084c8cd8da28147598c05145899b3e58a211fc7010a6614b495986310edd02c6ab180b0841f08fc1074577878e4bca114c95b113904ce09982288ae3024c345456d8e8646821acc3590fdd159ea2690008083024c923400d808200322b1c6d924051586a608a968a931c9c7c1417f82fe46ca29dc5ed0b8e18ea282d36d2a29130e9428768867f37bc6fe833f1b35124e3bd8d111a3e0cfc67742a3854630b220acb5f16c22dc45b48b67069618fc2ca841487230f5c67641f187ae33ea04bc5f50a9a025c1c881f088830f9472643d187ae2c52192ca250b462d1a151cc550c8630e20b0ca1507b628fa095cadf07b62fda085d65f0f85039603381a11239026e04280890bcd004600882a30882124c4ed874901ca0f4404995730882124c362832507a200443a48161021651a438f87210c96096c909809b0b8214d4232812b233606a2095c12b0392486a0b0c4930d8a0c94072809300d651dc909808b085e1d44447882110160582192c441092621fc19243d1888217e4b29849282c34f740b083d081371b14085864d1152026c909449381ca12f21e8c3d107ae11ae1ea8c0a88a70f94585444181ca0fd221ec3b121490ade38f82b72c59039600880e507f61d14473830f067a0a8cb1542d988d6128a151c7472a750986049838c83e3025c54a411fa3be0a8a072c01107563aea051c20101c901961fd87450f5900460328729002217f49ff811e8023028c032809300d6114c008811f022e22dc00981f107ae098463d4225855e2aa2008c45300ca004439486bd200e4f54112811e84630f5c63b411f8146024c1c340a380ca1ca405186c52532047c032801101461b14229884118960b1ca3b9468823f124c051c4530e6a0194049806b014608c45968c070e9a223c44a889710161dec425811f0ce2520c21782d907ae0f8cab1828d171216c421e42d9812602c414085b12a7108c6229806500221cd4049806b0e9a225444b877b109608c42208c0707ae0f8cab1811f171619c42d382d8888301940088231012601ac3a480b105022dd408f874328de2eea118c6bd200e0c8c102833d08aa3b64889947e8147114c03280111162101c39a81bf012601ac32a85f30496244428280a3180e1d34447889510161dec08f9483085e110429a958d04460a0c11883d707c6558c4488b890b622334261902122c24122118c0b10502149c0b0900504624082282c0650be624442298735012601ac28294830a17301c3a688950ef6047e28583d707c6558ca7a8b97023e2e22285c4a301620a0408f950a8a0b01ac049845300ca17cc008891104961d2429a946b0b82437481190a50782554c7e78c0706ca149c05844bd812623ca24bc3e32a2d124e08b806488d70f8c146445380ca0834008443d8a462eec9478743178110c61eb8b8e85b357c4ab194f50e862eea146c3d7172d0a065b283d917ed02c60588b6c837b1fa40de427b87ca0f5c57941f197d22fc45f08bed094609ec5f340eb81d60bc20c8c7310e6a32ea080c2010321025e0f8810080cb0fd403286c51de22104009832f1e0901961fa806528fe1af4a40833d06464f94146828107820a92032c06507ea024c2108097042616dc33e409787ce084ca8b40658126019404b80930861025e0358751012e024c0358895112e1dec42582d90e862eec56683e707ca2db216cc8950ef6025c049806b05b210f41f194f526fa1b34569443d89462b9c0aa8aea85b30fd4049806b080e0f9c1f282d90e622dc216cc8950ef6223c432845305b1025e049806507ea024c0358729087a1d0ca4186d70d9e581c93389651162118419d886f052a1b2c3a8800b112a1dec37680970a4257c221ec3f5012601ac5d5874b111e2254432885f0ef610f4218845308d60f8c5658ad1023a2b4a235c4a314b22baa229c3e707ca128c52c8b70887b2eac20382d9086310c49f38ade88630f9cafa42d98e9622543bd8807111e202c7938521092e1bc4261803305f60b6445083e5094602bc5b8442d8a1a15c2210c5b113e1089eaa59057202a419c11387d287f321c494143f58126)) (q (ReplayFast.packedGroup 6 0xc86169904e863b3de4275430591724b2217bc0031f3e0b5c7d242ef87aa0f5c60e42e585ee228216dcad7023228f216cc1a718990b369ef861927390b162d693fa85671a8413b42a3886e2024835428d98d61a7463242898b26529a13dcf5b028d09de2a1859327a509a68ba8c0907ca2c72128c25116ee0f64604425187c61e7a11bd1f505d907f60fe81548463451460284ec844f36041ee8c6a83fb1dd408e418b8b46303a0c1c0150bb9052e2fb95890c1a034209cc0871f11047e08f82ea826b169c8568f01029504c6018809d81260036356800c80e71854acd400d825604d42ff800d0e5644ac095820d013a04ac0068135116201cc3a1800d026a04ac458809d00e61c6c10281830ea2223c4288749280210bca0393a10b920c741904073840a060c3a8888f10ca1d243b6876b0f5a1b2c28c813100e615340e382d92c9e4ad204ec12b041200343958135116248748d185ff24f60e7420583fd040a07e454584070e9205bc0c18751111e214409c87430ada381c05987690a2a02747ba84e7085e197c9d085c90486089a04ec743025617fc04e81cb0392138c134800105061a6a09cc00d0e5604ac09a85ff24f608140c1840b0e9219542e48f6681670784172400d825604d400685ff0d8e02cc9b290c722d9003609581350bfe0814a8a820903f2003435f833d141602cc30f876a801b04ac09a85ff040a00343b1827b03fa1d2409c400d825609ec102813504ee16443a8888f112e2194425800d046208dc16c80b104a212640c58f8129f90946217881d09cd08de42893a105b108c6006812b03f2082409a85ff040a545413d82770caa094420787490b8a16443a8888f10a20a8c0688329112a1dec60382d90462146c26486ed0d96114c3b5871b256908c64328231107e1032118c85109ce10bca0393a1046d003609581f9041204d42ff82052a2a09ec13b865504a2103c3a485c50b2205bc3a8888f10a20a8c0688329175622543bd8865080e072c0e484df09aa08c4234802d08261024212905d256a526414486cb12262a7c00682b3180e1054376828d07ae037c3ea94be856721941f182cb297e128a006cfdf20de3ea4006902a854704ac067836f05860a8c0e482c5019e129c15942a38546033c161836f296e08c415982c589ce10bc32f93a10486128c7b8828c856707848fb876e8547145428b876e84a31d243d687430b22094213bc12b04f6081420381bf08160e748d18277038e07243a485c50b223ec48058f8520ae419c01d8fd084ef04ac10492b309e204d413d839d08160814203827685131d44447885122024bbc11b4277a3461d242e2859124963f9c82b900320ce017c0eb807f05ea0b348cf80d701be3e1426f90a0848b185436e93a8846f0d5469142318e920e4a0fec7492bc20f8c0c8c54b0b5e16d461941398b963ac209ac135027204ac102820d03fa16c40c8874d111e163c11890ca832343340c84231aa4a04ac2fe885104621cd43a687bf1119058e1a9816283fb04ac102820d2ce1058e16d8cfa827304ac09a820d05f904d609c81350256058c106839107ae14fc6794163827204d43a8888f04f6225c42581631ec20f5c0d4c88f10a2540c68a416390a20f5ca818d2882731d4444788510256058c2518641274206a45f08735085e17f44478bf70f3a15042bc81391486044c3bf8c2083531d4444788512a06128a0b1c12b026a1d44447820d05de1cd414482a3112e212c7b09397183d04d632a8163025621fc13d9649040a1d2409a81fd046e513c0d44237867a4eac36a870122a654f20fec5fd0e561534a0085c924ba4a04a1d95330eca581a0d4c3870e6a1d2c447885103520f8c19295032be106a62519503050104d60fc887f067a081420381bf0e921fbc1048563289e17243b781a917aa54f4936925d26aa58248a58237149e0b1409a8f6504ee0be40fe803d1141058e1228575025609ecb2482050e92195422581b70b9606a41f483050e6a1d2c447888d10a21f9c159834706fe058c64a93a082c71d240db874b111e2084428816308723b6c9fd8a90860b195418283d705dd091632a8749025609ecb248205089606dc2e581a923460912159c8510946540c9ca8c1e848b195422590c920c2091421b865b08720acc6c341a98fde4c8410481f90ac61dbca9e926d11de06a2229c36f29310c965e9906b176109ee106812a82972ffc2d38bf88257024c095814b0bf61cac895838c82970c944e6827b029627aa192c9cd064a052c4f3432584f60c92095c09302550eee21c83ba825704ac2c58452825704ac2c5c6ad0b1a0f94051824328c2162a2c6c6ad0146090c2c6827b0e6a162a2c6c06b15b21cd405182430b171d341edc88f10a210dc32f40a38126028c4e941678e5615340b3858c8147004405183d0864b2f741ed8ad88147028c19282608147024c051858b13e216d40b0c44102c1162e03580930ea22734447864110a2577c095845387ae114a0c1c18307c651622bad35723f10f46049939a864b0f0419782ad054a18247aa426f911e2254432877b1389028e10980a304de028cae0838c84df0eac19792c1042a0ab4197860900ee0ba400c923e84570cf4b1140a3812608ac2c5801101460f443578c5c84571ab4051c2130456004413794db0e9a22343f3832507ca288457f8b43068e) (q (ReplayFast.packedGroup 6 0x17403d9035039a065427a84f30c9e40c20e6d0351dda03543c59313206606ae8a280ac832b075c00287a70f6a1e548d781ab05e60fb41bc8405205900fe01f80d522963bb201fc03f206e05ae019865911263bb42418639206900fe0bc816b0b0240c40e38ffd0066083401f81bf000a0654048878b0f6a06ac1038093119105ae01f81bf02d61e4423680912062065625984b9231e40ca0b5c005228e057c0e38ffc806700cc0b581950b8505ae019903728d64fd43ec4033806640d40b581c1a06e05ee245903a82f31f847ed416b8ade40bc01990350cb2224c2418eec80671964019816b205e49940bb83f711bd05de818816f88da40da0b5c0330cb249942b785370a1a40ec89486950b66036e03581f6806700cc06d9031080239a43e8871b0e465a7a0a7c4792075036e0198401206e11b4817403387ee15bc46f8509006500160b58eed000a19d2019cf450fad001632c8173000a40d431c8033043239a410d816b1dda07947ed81751f4600bc116912724f65282019c1bf000a40d431c816b02e639a40b781c7039a3ff40a7902f0f12036c7b4816b1dda00cc06a8005206a1964892853d2072141c233414f812618e42b786b9029e44c4361925a82df001481a863902d63bb47348fa302ea3f6c791817702de45343eb84d724f505be0b58eed1f4605d47ed81e502e6030c48a816e82ef001481a81730c7205da0b5c005206a05cc32c911302d60fdc31c816da48a05b40bbc1772516172a0bbc6390b86461438d962c82db18e410c821b224e4f842e4416ba06e001481a81730cb226a403b8fa3002e05dc9b38fda81eb01dc00b816a81b7001481a80f509be036c0e780fd9cd21d8a07ac0db03963e8c0029035245a3bb40bd90371856192206dc005206a05cc32c922d1dda036c10c8639206e05e40bd80f51f45036e9168eed00ba001481a8e09205e05cc0ea81e303d2079c0f28ffd207240b47ed807d02ea3e8c94f8501205212cc26580db05f240cc20b84fd0f2e1782002c00502e6466c02f40f5809e072c267802f22b5017e776848f20750016336902f000a033493181c10cda40bc0b9865902b900160028fdb01ea19b48178679000a05b47ed805f1ed203640b986591cd2057477681751f464cec81681e1042e1f0419c81bf039a18bc7fe8763207203f40f541e18cb205cc336902f000a3f6c0ae8eed02ea3e8c2b781e1041a19aa0f0c679000a3f6c734865902e619b4817816d02ba3bb40ba8fa3267640b40ee805f1ed2036410c81bf038e4bdc7fe80fd03c240e40f5c4f70f9a409418482df0585078606c807b0cb249ac81884f50f9a4094184881b03c240f4819830723964c4a0b6cfdb02e6196473495c701261d1463481eb02ba05b432d8eec83d705cc32c817902ba3bb207ad03702f205dc776914b1f45001607a80050383146c05640f582e607940b5802302de07ac3f08659122a44fa002c7e11f463da40b981eb1ffa07040f2816b01ea19b4817926b228a40e400290328cf319b481781730cb205741554675a06e05e40bd87e11f4519b6240903a8cd7024c0a6446788ce40ca32fc4b30145196e0ba8fa28cb303a407782aa8c9f4514819464d9dda1926818864788fa40ea30fc4892075187639e92f124fa1daa306ce490ec5182e1328010843f13b410f460783d21f022eec91f1c5e4da22ecc7290d8a0994b1792dd0ec6138490945b58b2650122d8c32f13a5168e8fe881b0ed50e8e2d18ece874305cc1fc42ed81421b1496e82652425083e0cf821a83ef349c1eb81f683e7477c9dc820f27be4e7418986cf074207cc11991f51d6907de0498c64825b42a41d18fea821318ec3b085f920c6042405185b103ee0bb402c812c85db418c31d87610bf2042405185b100e9042608482ed0c761d84381829b225116c614e87028b432c1c0918caa85db18ec2fc8f9306220c12084c63b0ec207dc831810928fe55fca1a9117272504260fb906308960bb40849129054201d2084c63b0bf2418c17683330c1607dc22585ed06d60dc428b9121021248340ff814d14523efc7de848b1f750bb6ae5863a8213005401188f5139625844ec8151024604220f6c5a12315052e30786c70bee1c5438885e51efa1db40f6831b0296026476280ef05d9119e20b84b90bc21fe4048416d8ade554a07fc15b02e616c423394ff08ca5894015816d01fd16c60b992311fe9159662a869d189d0a361468c5e89b31594228437f8a8e0dfa17bc4d905ee191a006ccd1001a331a0a1c14321e10c1618293f28a531ca429445af98fe10261978265081116b61e186f88b47235c7e1459b8dae4a8482980d08b23018c04084fb0f3116362cd90da8b170f9458345758c8243e43dc8835106e205440c86590dca4a3a2b6d1452c4a53fc272454ba34e118229fc06b0e9913c605d80b9080908d62ab8234898f131ca8744ed83ce07a476143b78c5e573c1db440daa5245320e9c40d03a5139ea9487d6861b0c348be446788ce119405e966489c709cc3e044c9a4da4cf43b444a78a1a4bc2229d56b22b910963758bda882b0bd48af440f8cda4bc2206c1e30f81098e13182e88813247c008439d855e518a177c2ef1e3630221c9c60327890e46393910886ff180ca5a435588b60ea21a9d26d25b2119421285e2864b1914904412f825e00420fec6a503f9) (ReplayFast.packedGroup 6 0x57e49788093079200c40fb92fd25b204242f681cf0c7246dc0d983172ca628f45438a7315762af42d9831e8393072448241cf8c1e052c04b81d5039e50e454a41d5819e0e2a0e7c60f02964bc429d414b8212144c0a586e0839b241c3078ee1001e4d1cafc414b8bda594c30795b90ad2025e04b813f841a098204bc60f0bda594c0e6820d027e052c2f181cf1e5a519c0498213012e171a0e7c20d039e052e2f6814b2255073e2f6860f039a04fc34885e2827f1c6c2aa813f0ed9073630785ed2bf2179c261855321fe455a0e5c6150a261fc20e2c97918d50706a0a9486835b0f5c0d641b981ae0f8c51641ad8126035a0d5c51526310656b03910481af035452580c50a520652062c0c501aa292a062c0c514a6004413280d6832b28541f385d9145506167798fe520d505fe495932881ab035452980c5a32e031206ad3290262035450f8a2a82f705fc954417988b637720bbd113248a19ba0b8d39d13a5013e3a0804e82df05347e7416d868e0a22084c6bd0e52447c35e809327b60424503416ba8fe115488982ac821318d4315810882bf0b04a218ed082b3085410083290dae03420a7c33d06b103f6a8c844313460ada07dca29074d03d6176860a81b303d406c801104ca301a07ac17101b20bb45ba40d998ba311406c8c390b2a275c44788211de503660b880fb28b603d462e80d90c1503ee07a8c5d0812301a07acc4501b230b421b873301bb128c035932e81b305c4395910916e9035e51580d587b228fa062c0fb148102b602c844e814b15141384095805a006c13a4091aa020a32031c3370d820fec9ef939d0e8a4ee40f481f3046d017e0f3963a80af024c0f88c32809f0e7c18c8628808f05cc3ec403f93de00ee3078f7d06361db2019c73100d6142a002c005205e00cc30f8eec800b0014946903500be00ce019903503820654019c0330cb200ec91d80a4807700149469037029e40ba002c00501ea1932002d0310cb23f6c32680050b06160481c9037033a489c0df919b247600cc32c8f69014a00fa002c04700663e8c7ed80f7009e40cc818841909f6018c04080050f5220343c68f25093e173402b90390b9e3ff405681bf03923da401d809101ae02543b990290592088c1589443204902b60f181b880af40c402790331fb6011c00287a9101a3c942e687af0f9e1e343db865903d202b440d9025018a015c3b3902d01aa40347fe40d585fe101c0eb83cf07e103160df80d5018a3ff206ac1bf00663e8c04281c924223da4814803b01ae0242062c1e90cb2206c81280331f4603dc93c8767205902b6818804f2066106427d8fdb008e02b406c845c80af07a432c821d121a18bc02b9034800b013c81990311fb6011c056841909f611740198fa301ee001432c815902be490c81c8ffd205a021489e80d8815b00cc7d180f7009e40cc20c84fb000a196473487fb0ffe20348a3849f02b2057c92190391ffa40b4042913d10f2177c3b28344808f3f6c0279033206202b481a80c5205e12e47b488df008e44cc0b740c5a062191c776923b01a902b6259804f206640c432c84b7096a3da4817805315da4d5406281bf1ffa02b406e8eed2476015a056c1d700663e8c07b9031009e40cc05687a90f561edc2c881ad05e6173c81c81e923ea146481e82fb060240a416e9024815b075c28d80331f4640c400295610b0202b481b40d98b6640ea052c639033a05b2027c04f205e4514818846f2075013e0279145014a02b691d80ac814b05e4027c03302ee3da4027804701b2029481784d10355029607e81bf01b2108c287817b1ffa029481c81db00663e8c07c81771ed240dc00292530f421ed40d685cd0952132c23f903481fb05dc0e28f6881b340dc818804f006611b4817816b01b240d2027c499009d029605281771ed2135426980fc814b029400d834e814b580481784290a2200cc7d1817b1ffa03e40bb8f69206e001432c8e69014a06fc92987a10f6a073c256824b085617340d681d703b2121c7ed902d1dda0e3c90a417b82ee3da40e481771ed212640c29035009e40dc30484d102f5071624c804f0c12134c8e286c701f9061632c81771ed2132c2838185014a006c255418582ee07247b44177a06e05dc776914508f640c20bbd145006605dc817816b038903d632c81e5030a03d20e2c0331f46071401f404fa06e40cc776804f091a40d2027d037286e40bc236804e811f0b5c17d86e7011d06ae20e89f7224103662399145206100fe01f903501b200cc7d1803b000a065477681ab20661e1498941ab8356065691d90350cda40ba0bdc47f205d00fe01f903682f3141c26287c682d710740268ebc809f5a748184033809e40bc0199037029f121481d404f809e40c401980d5829e40da02bc473206d013e0199037251a00fe0bd9034806700cc06a803f02d640bc02b856f08364704ad585f70d8608c201fc659006600fc734940f09fe1b1c02792a32069013e0198659007e13fc2fb940f01aa146c027856f1385013e28d80330cb200fc27f85f7281e03544e18179009e035420d91c329fd05e60198659007e13fc2fb940f1cd20b9a06ac659112602b431c8032807f00fc0e58f68807f452c01f902f037e00cc0e381fb041a3ff40bc800503ae03543188639207240dc8a087a90f6e58642e685cf222240ca06aceed01aa))))) (q (q (q (ReplayFast.packedGroup 6 0x440c447888d048621443df80a306c208340c580d483af125c04981d58b6e03520e8c6a117a1073ea1081c10ba207420e5c30f0619072634e888a837313b4b0141a98d8246920bfc4a300d64dfa0b0c919013a249a07ec09301fa011c994820d02c103f60d48a6f02fe03f4536417f94ca06d445a817f14d648947e98a7103721b144ed964305da23c45318a61085e07220bfc1b502fe072c53881cf14c20e4451681d710a221dc0ea41d7a6fe024c12380d683ab05fc0da94491256297a0e7c1cb14e219040da817f0b322164aef86cb10ae4bc4425860127f9072e0da88b51fa6314c36081b881fb29940ea81cf14ce299432281cb14ca186c0da88b5155e03f4365837f14c1073e53281cf03ab29ac0ab8a61036a0e4451682d107c629c499380d6839f17cc48881cb83fa29c20e3d467095506e651681b503720f7c1dc8a5e81fb03f49d6417f812605fc0e38a6a839329bc06b83e5142e51ec0dc849b022e299a0e3c1b50372041c994417f82fe1a84536417f812605fc0daca73012606d453588b52652245404e41b594e6024c06b83e3265211042048a2c8353024c0b0417ba08600420b8c41f09b1059e399858c82af1a8415141558d4a0552039c5f100e5054e06c8c6a81cb03941b8414b8e5212820a0c2650bb2004209ed2dd20f258a461b412d8bb256fca6b8310823b0f5c02340cf8c8a4de2031c0dd18ae42bc0678c55016216bc62780630139037685780cf18aa16b405840cf8946252c85780cf01ba315c1d7806481bb047462780cf016242bc4a5874900d6037436383ad11ce035c2db86cb0ea21bbc44a411d8162004c62880cf215e02c4420918d055e2aa462b40cfa15e02c40678c4f023a315c0098841044a314208ec0b1019e313c8578107865e210413295d6819f2fa437190af013a315c3938c3d023a041c0678c250e7a4bd406b837302b6148429a8ff8819f033c0584107820e30f208ec6550dc642bc2b2892b18a1041e02b86ab04ed04160ba8ff8814b208441980a481bb03746128d8918a210dc08240dd98ae30f43998c250946315400e80dd0d96239a082c15718ad0376320874d04de037207fc63909cd011e09e8d19008e02ce0498bff07ca2c4c0968cdb081202c204bc46929fe192ca04404781262ffc0238a6913e20f740834047812e34642db80931a221ab40238bff0ea20f8c4478b9110420e5c05940cf8bf644aa059c05708720b1204bcd110e820472023c0b31a321d040598d1919da024c5ff8d11279e29a40678d13012e18fc3508057008e048484240b39a22024c0a08ced17fe3444356843702ae344c05990cd03521d42059c98b075a041204bd3cf14d2025c0a580fe812f02cc04b8d111a261a8407fcd031a2631dc22d80fe8297344c3528d1682832ffc04e8104823b047409ed19719b604b604983dd17fd04760988d18820b0f7466d40cf81262ffc1ee892b19b502ce2bb8a68812f024c5ff83e5165a2c4a034c33715de0c4201dc03b0126183c04b806902e200c2034c069012600ec04b8f928077197401d40698e8200ec04b874321210146715803f9d4a11c474d403b920e183c2f6805100d2082c0e395f90bce1c6c01d80b3007d01a62f6860f00a2041404b806924ee06d438d83b680d3183c02892a1025a054c2c2866a80a3241c034824f0e8a033c096811d007e0d6c2e3854d02ce51541db80510ca50476034812d019e04f408e824e825b416c09e860f2542241c2f6820709764f0a08ec1cb0b8d03c651e8b7702422ee2067c74100d3241c30785ed028201a406792891f1e1e0c43a8ec3061618e4007893701d209ea067c09700d200c430785ed012607dc07881e7023a3df4096871b0bc657e496c8405019e0c5c0a583c92ba2001208ec11d01e104b60f38093012e00c430785ed1efa1c6c38885e32bf24b6497e92fb09e24cec20280cf02960f24096414b8452081c348412d842e0724266812d107a2efa08ec1e7012e05ea078c069120e183c2f6876d0ede1c6c38886d90db6178cafc89ef2b9e00ac93d84aa80d3050404b860f0bda052c761876d0ede1c6c36585e32bf2126497e81e301e201a408e81cf08c6146c01881f7155a00c4acc8cd1263a3ce20e7d4370c723b0c96c80930792066c08841cd87ca311a08ec60f1d86025c3b7876d0e3657e40f180310bda178c03492fd09321b2c049863b08c60474556819f079104760fb959919a232dc08e885d04cd03c60a5860f0eda1c6c2f685e325b23b0c0498097042203c407483c9073506ce514812b1165052e04b84f103ce025c0a5817b863610120a5c1e70296025c30785ed25e23df438d85e32bf24bec0bd80cf0366085c0e6863b039e4da448085c6839f025c25e41cd9efa1c6c388860f0bda178c26387f483673df438d95f90bda183c2f192d90e2205044c982072b9e06cc0ce863b098e165a0d9c02b036618e41ba84c5244106ce90f806682f7183c04b838a82974cec077860f0bda1db43b7871b061e178c28981cc8283025c30785ed02120504077965306f6095a0a0c0970c1e17b40a085e70bc6078c38d85ea8283183c2f6814b1efa1dbc38d95f9036605ec0e791b702822fba0e7c207019e573c0158021095505ee10381e7033a18ec010817a8367183c0a5809703aa06cc07480212cca12aa0d9c0970c1e052c3b78f7d0e36) (ReplayFast.packedGroup 6 0xf8c218411d859e0b5c804411b82360b4c16b8e74823739641678e5a822f063ca11802b07061cac39385c681bb21345d940d78e7a024c12840818be248da03fc093010201fc06b820d0292007c412881910a61c2a06bc0d7010302046f640d79e62035c1f290d881af062c578408181022064a544081904a4b542ae407f80fe024c823407f803e209440c80932952089a03ec10b095501ee0d681b480f301ec049811d00f101ee1ee807980f6035c06e8079013a25bc39a81170a7d01e606b8117003a01e408d80dc80f301f406b80dd00f6280404e8079122901ee049807d00f6256406b814111b501ee06b806b01ba52c406b814103820fcc03d807f01024b1c4ab8f72810303741f994b10a1a1af49f280d7028205ac040807f047a12c40af905e8383035c040807b00d60044a3f84c523b23e5203ec0d7022e4dac06b816b01ba01f4040807f0e0e1cd40e881d7003a024c4a288e7273a1b2c30081c10945075e049892c83a3035c399873512da0f5c06e80d7003a1c1c0b5807d010201fc4c3899511ce4e743658601038352742ed416b81ae03740b5809d012607044a684bf0e5205049ea838c8383035c06e816b013a070406b81410fe505ae06b81170277007409d411b9b1201549d383d2822f045c447809302d6046a08bc117111d04b6084812c822f024c08b81d1012623f41f18930822f024c8b886c5012620cc03e80811516045c0eb83d712fe20044c341d780fa020449e8801128905ae43292c502d507061eb898c827701543a840d781ae04ea0b5c1c3132904ee0498813126a04761ea8930823726341eb894c81bb25d41eb80931269035e06e820d01ba05ac975802f0b7e163c08e813b097e035c46c925b023617b44a8894482774bac01785bf0b1e1c9c2eb9475027622b48aa88c0827704844a883e511d5047606e816b25d616e401788e51279037606e813b02d6024c975858f00fa04740f181c1117a151c30185d5106a20b48c581d6838307042eb808103c243ac97585c315160f9447441e1906a20b41eb892b07a6260c2a3860303d9070603e808101ae250c2a386030baa070441a892d105a0ebc0f681e0823b04740f1c94507ae261a08ed2eb0b7a0f1408e83d703c9047608e8835105a250c0f1893c83cb047441a882d12fe260c0f1c6030b6a07867e983d2823b01f4040880121d6273a06ec9f90126047406e41d792560f4a0e8c3d707b223da0b5c09302d504ee049813b02d7257c1eb899c8277024c393813b097e4f548ac413b8126175c39393d511b9020e0498efc80cb07e491c403d82e61be401e80650276020c01280152c9209d4115413ba962444c4a34083829e00f2032c03d067a248cb24814e807b00f467586f9067a0fec0418064807b1be40eb9197067a101c0b9919b03c659340b9919b0df2075c8cb833d080e05ac152803d027601ac0e88f6b0d420db209dc17320d23e1c82c93891e7a1f743c6901703c22f444bd922316ee12cc0df8119086e3ecc09d908c83c707dc03590691f0e41649c482f51e7a2e545e987df0fba0ad43e5878d04fa001414981e1a02e25ec91181bf0cbd075e2ad845283ab17c489541558c8a49cc0aa418b85b23022095cf9302563052075c09d273502168cd80eb00ed020e3e28083010e021415c938911fd05862ff89d281f71f140448087010a0ae44c4909e811f0f5c1b38fd5024206d202fc3fb07563bda01ec03d2cd2245201ed2eb0532078401e829700be0a4ca4086f9014e156c1ac87c502c1017e074815d05320a5c01e80e9110a1afc20881e7062e562c298403d83c2452c14b829901260a4c975803d050e2184a41961f00be08340d98fb11f5612147d9405f80be587c97591dd0586466c0db8f7103aa075a01ec1e122960a5c14c809305264bac141803d014e03ec0df820d0316104410482bf03c6023c1df41e3880e02740088aab20ce40547c2841520ad062e2fe944d03c903ee14981e10316028c14b82990126452c141803d014e03ec02fc05f082103ee14981e1286a0a0c8a582970532024c9758407042a078c43e8637036603ec7d78fb31f4e3e8416b842483c70a5c149855b03d606cc0f187c503b107ae721876283170a4c14b82990126452c0f08283007a03a4364808f82ba520a01ec1eb007a04e40f2820d03d609e4975806b077d00f613c813925d6474430480a30ec2104417481d901d2079c90081b301f658ec7d38fa1007a10b47da86e70316023a0f5c27902724bac7d981eb23a206cc3b081d883d74294975820d036e07962fe81d883c7002c7c3906920b24ce451e8b7705ea046445041e183c200643cd41e1852e0a642d241d781e2075a0edc2db16ed07662bd804d2601075eaf08fb083ab01ac2dd4161801605820bdc0bb23e503f6225845100a609fa06ac0d707ae03f202ac0d500aa084c0bd80d500aa00c48c9859f040e3d320bdc59f02f616ac59d81d5005e27ac61841d587c241420c5c3e502a505ee06a820700a9052608e806281ab024c02a80d5040a108206ac09305fa0f74873405581aa1fdc2c7818b04064b842fa809302f6594c33292df2362154402a8149041a23ca0c5c0930b1e1d2486a945902f60f8c132838081ab2a9404980d507ba075206ac7f703ae513c049806b01aa1ccc7a6944f041a0e5206ac397012617d4320858f0e9a)) (q (ReplayFast.packedGroup 6 0xed40558250816718fc3228e02816301cc1a380a50e7a4a9c3a181f72996209c8138db31de6379a052c6c3013b1cf42e092a700e61d0c0fb805f0e8a1cbc38c80a5013a5684a048323087e0794217839f0aba207c4138829016202cc65b817d1bb902ce22d918b21ae41143018673299632e2058cdcf1982378ca8f8df8814b4a9c35280a51b9e33046fc845b068e109a052d2a7014a32dc6ee834702a9029629381fd1b8a0e4c6f5409d9c1637ec6688ddf1bda191404dc347204d023e31f83472996245c413836525d9023638c8089ac7a035a039c0930e7a094439e80931876017c03940818566128a039c73d0e8607dc04987192c7a317c31f8c470a861d145f9872f18120d2c809405f8e7a51aa019c3a5026d00460828f32801b00340a0800d01260044294838c802304fc049838d040a00cc0398769001a004412c826b00be0fecb35808907fe090c2b1808081131ca40498a8b0bfa43c433286610af2040ca96407380e6454c044408180d6024c0408751111e225444b877b109602340f680d8811b1f8c3a4808f068e0e1a044c00d00be1d9c10283fb00660ff400892b3035621bc1cf840b267653ea02fc00d0022096401980730e921db43b58601040a07e4104949500be4ef40448a8b0cca198494585fd011a050c2b9408da4da04ca044c06b01260204a0d806307ae02ca040c19107ae058a02fcee301f500ce09f826100d6003401981f30e8a1d0c03980930a520e1c5cc80b11faa017c251828101020f645fd824d17f902065b58b690936059a02fc06b02be0f5c1a383e30a8a02dc5cb40338e86024c5cc800d071a14a4019400d80be07e4040809d01a60034044808100be01cc049808d013602941fe8e0704124cec1a8921d26be1492052c36f0c321db204dc0810112026c02a809300d61cbc046800d0a360274039874b111a20a40a4916b1b820f5c5f58c49187e521c062409b840a017a046c00d0a36020404e808900be2834035807300aa1d444478897109618946f080a500ad00360448073011a4a4c0398089011a02fca4c86cb00be0204102805501260824035809d0e921c443978743065e44243a58411111e22544468897113221943bd88291096026c19f800d1bc2365c0678df0817f017c0408089011a081402a8093041201ac04e80730e92030c04b809b0e221d0c3a89109111e223444b88651052212c0068de11be6365c6f8885b1bdd003605f800d156a3794a438dd4817f3d8434f8c96812f50fc3b6408d8816020499d805f041208141fe83e90126025c900921d23ea4e1cb24808d2a29025e02f80810112081402a8093081608241f4809d00e6030c04d808d012e1d2491885c51d1a44241eb8beb187e23b4062408d8126017c102806b0102022402a8751112e212c44687e7013a01cc3a48a0d011a172495c85030292035480186211b820f5c1e68beb22fe30fa046c06b0126017c10280890102027403987490116023444784af0ea102364058833011a0f5c02386691a39026e50592cc811b0234031409798f230046868cfd14d61cd482a408d989203642518973184d0226106805e8103024c50f88f9122901f679580fc80bf01f4049805f013a023202fc91500be01cc05f82cc80bf0fec3a2805f0126245401280150112030413a80a304424c0a02fc081012e1b5c04d802708c2017a04dc9150101025e0408073273a0fec4ae915100bd020604e83d080fb024c04b407380e60204049807d012f287c075407d81260e34039c093040a01f4039805500d6020448a809d29b61d2c44b884b0c0200ec310814880fb17cc282407380fa04bc040939d013a01ac04980730e361c44397874300aa1d2c447939b10ca17cca93909509320f5c04b407380fa04bc039939d013a0204049876d0ed24e6c09e9363013504f6365806b0076091436c8ddb00aa1d2c44a83d70925026e104921c80e717c4895809b00e501f6097939d013a0204049894f00fa17c489580738e2a1c4403985e50eda1da490e833523d21774762407da73a0274049808117d61cd401d806300d601f461a85a70e9630fc4478821012630d41a68c2680fb024c251812f273a0274040872b0afa1fc406c849900aa233c62c8743048a01f2097c081273a0274069c09301a50206097803b0e92170404083c100d601548524081825e024c09e85f32a2a24540408729027a4f54332812f0e9217cc01d85290b8a092c0499515122209ac12c835d02960d4c29a8370827b024c1c6826501031ca40408010825f04bc2248010825f17bc394812f24c22482097c749027a17bcb29812f04c2153439493d50cca158209ec03b0b91025e68f8d1b271a3472027c04f067a04f2027c1090d7a1c0c02780ed02ee55049e6871929365022027c04f0d7a1c0c37e850d251a251c04b404f8d7a50c402783c30279013e155804f055904f609e84bc8407162431e41fb9b8a07dc3228d8b1b8a4dbc6d941f38d7a2a2c13041f188d62fda0f6c06317760a020f3c311243256fa0f2c093187609949ec407980f213e20f1c0790fb504568468115212d078630885a2839b024c0e641d19fa60a540e841d786fa4eaa0e8c73d27ed0706ab78557058d06d629b953d0f0506b639e8755230a4eac36a862d16c649a20c7c0932185062e68780931e8d05ae0498164817b02ec05e89ee82bf) (q (ReplayFast.packedGroup 6 0x3a3a06ac08b0ebe1ca4395875d08de11d406a8e971c4a035e225921f0362013418e40d588f211bc393872b018a3a64069c6390b81031639581b128850306045875f0e521c4c38887270e561d74060844b243e08c406280d508fa06c40698297009a1a5c7bc846300d613ac0fb86f71cd9034e70b82d31c250306045875f0eba030406b823101a6031206bc7290e4e1cac1b5806b01ab399c1698e7e81a711b423887270e56034c1698e65019e384a069c7270e5639f470b80cf833a171a062ce6105a639ea05fc0bf0e5a23e2060ce5f05a639e205fc0c3004e118439587290eba1d7c0c187c5016a0ccc12d8539053a47aa018c03100d656c205ec47d1d1102de2408e86801309cc34087130e2203cc0049555068502ce394872708c502967568e2b23d6445c04ec4831d35026e2478e96811f3854710867b1c5902360098841073a07da02fc07f00ae03d402f8131001a022604993a480bf017c040c0f500ad017e02b805f001a024c0448efd27ba04d4040408980ae017c0068093230205249d2801d1dfa190c0414081827622543bd801d1dfa4e94354889b085e02041218249010707c41ee8168810304ec4478851003a05fc9bf91e280bf01fc02b805f00aa0074040808900fe024c02b85f92ca600ec041921f0896554c050929a810701fc0498083017a166c03f85f90e92024c041800d0042171c264918306060dc2044c3b10126020c2fc965300423a3c852910908963a3c88492a1007602f42cd84c9022a03942cb83ef2b21020e2fc82072a29020603f805f00ae4ee401093610212024c0d289ee80ff00341fa40738bee060a02bc00d09790086044808100fe1cf43a2805f0e8607dc010805700764a9c039872f08c6020c24e808d2c4a026c773808e813732dc6ee8dd7298e2efa047c593293d023602b807f010617dc3a1874500be008439e808908c6024c775820d042618bc62181b302dd022603f8057010614bc35f895b02024c12041c74500be0084040873d0e8607dc059805700764a9c039872f06d6020c04486a11d460d1c1b1828b196d020e664816d1bad020639e874500be1d0c0fb802100e6024c040407f8e8a017c010805700761cf4953874303ee01cc049872f0e2201fc371808318be31342518c1d038a02441ef8b77011a57348968c2e8107017c838805f03ee02cc01d80930d3a020c1a38ea308764ebc047809b1b49023e049808da21204aa041c05f285d01fe02b871100fe43f404140898076017c21c86a1064e52cc40f87392b3101fe39e874500be1d0c0fb802100e6024c03f8081988e020462f407f80ae1d1402f873d00761d0c0fb802101664a9c039872f010602247058e0519a2377c6f68da704be0d1c24d884d00fe1aec44192950cee06f2044c73d0e8a017c02b80210e8607dc03980892b3232dc1598cc88113015c38884cd0e7a1d1402f874303ee00840598073068e0dac14481cd1695020e39e80930e8a017c9d7402180ae0424039803b01261cf43a2874303ee4a9c0418e0b02a633446ef86450e72207c010834d1b4d020e04180218042015a041c08d00ae1cf4049808309462f642198b5a81071cf402b803b011a4a9c3a181f701261d14397808f010602245bb4083811e1b34322803b013a0d1c440886928c64e3415794f910820374041409d970a10cc2c5408f8076023ca17809b8c8a0d1c4408869017e4e32047c09316ee10cc7c9408d80ae00ec39e92a70e8607dc04987450e5e0f8c5f98c4d094619140108c2f0936349460440839bd61a9422d832480e71cf404180730575020e0398093001a4ac2039c0730282020a044c057004210cc38c960515da24ca041c73d012630ec02b807308664792039c0570076024c39e87450e861cbc03981f7254e30ec6d88cab1b7a18fc1a388830e1e22043f4883910d2020c9eb8dc518760d1c6d98213093a01ec6c581fb22fe589c87c40838e7a0aec039c00d0105015e3a2805700bf003401840578136015c38881d501ad015e39e87450e32015c6558c9f00be0224664405f8e7a1d1465b8743030a07da02bc73d0e8607dc02f807300ae373c6cc808f1bf602340e48df4811f023c04d4073813601cc047c73d0e22024c06b86c127aa09a2039c09d00e61cf43a181f701260234052854307ae1c2c0478d20814b1cf403983d71a010276039873d1d99026e39e80a50136373c6d88dcb1b2251f46ee409b814a1cf43a181f700be1d14397809b1956330465c8c9f0c060d5204dc0a50e7a1d0c0fb80b7013a026c0ab8d9481371cf43a181f7013a18fc05b809b00e502fe1ee8368813b02dc052873d00be02746d98d8b0e7a1d0c39783bd1dea371204ec0b7014a1cf43a181f7017e379c6ca851f08b609b43528ded0d7a027205fc73d00e602dc3018347014a1d0c0fb805f0e5e409c3228da502f20ea205bc073014a1cf4953874303ee017c39780571b3202dc3228df8816f0d1c21a892e81631b3442640a58e7a01cc3a181f700be1d1439780a5016602dc05880571bea0acc6fc40b7a54e36c465b8dcb068e1ce4387892f103e20e4217855f0226048c5a5931129a502c639e874303ee029405980730e8a02c405b8349190102de39e874303ee029405980b10e8a32ac65c8603254e01cc02f80930e5e220c387892f252a20ac413842f0932161c97684570b42) (ReplayFast.packedGroup 6 0x6c04e80a30d1a3ab475980a91cce0a4474740a98dd20bec394872b09063a6c22589bf09663ffc71e40a3803601448f5409d80a238aa04dc051000e3a12028c00700a2386400d848f1d05014600d809b00a21b9c3758eaf0d1a006c23e8e9e80a3026c00d87290e5603ac23e848f1d3e3a5c8e0868d089626fc02c8eaf096638ec0288e628137006c394872b1c4a1bac07584751c3e388422589bf23821a342598e0d00b238b4709805185f63ffa00dc07500a2006c00382a7013a029c05184db0135029e24284891c4d028e70f84911d310276028801b000e1ca415380750e56112c08885090a72039c04dc75d000e0bc4394872700d6156c04581a2811f384c32b8e1e8117001c08d8e351c620b2c7194051803601d47158e671d6200c402840758e4e1cac0694051800e1ca4393872b0eba121c23d8e931d02112c26d84b305e238e416b83f902e65422018c50924c603d200dc03100b258d400d82910e4e1c4438986970e52118c00d803105221c4438980592c6a1a5c393803f03ee011428686e106361db405d8ea51c5614f423d862d1d61011673692d0807f1cac02f4031803600c471580f5006e036a018c031003612242428e27006f067c064403180361c9c3958e1f01ea3a6401883c10c72172a018c0f51d3203fc07a819f1d31006e00d8e1b1d0e016474796350179006e70d800989123a3a003c75f0e521d7439680bf00620024187803f006e014428b942324c6001c70f80eb10e61bdcb09823100360aa4171809480371c9c3958031000e00fc02880090a2e498c70f84851c4e171c3af875d01d61bdc18780bf10e6584c11880f3006e3854a118413267a19c414d81990782045c7098e0f06f6384402282dd01ee016c70b400780120144a118413003600ac28b9263267a19c48a280370ebe1c44395875d0e5a0a741508075000e1bdc4088597255e08c40a882dd007607bc74380051cee397472981eb008a049203ac2a11d16002402882a10a2e498c05b803e80a300dc01f800900621ca438987110e4e1a5c23183330dee01447108e9f053a029c06b405180121ca4393803f08c61bdc01884750146389201bc031006d00fe01880dc801300c40048037852e0a5470d4009806e1ca4393875d007e0a84004843f08c63a3a004c03700121ca4393805108c639b419981f70d5a2f2a028c0d9007f00fc018806b1c5500fe01b80310ebe1c9c3ae81f7007e15b404740378e261c443498037273d00fe01887290e4e1cac01f40378eba00c43af87290e4e1cac14b828f1c5a38ac709806b006e08c401fc44b06d6387a01bc06b0062451471187290e4e26fc6848e1f1c2e195c3598e0280631d7c38987110eba00fc018856d006e014414a869280a301d4243803f0ebe1d740188231137e451404580bf09ca142496d83330c0a07fc028403780ea122401f875d228a1d7c0188231137e1394887802b0e2a022c95782dd03760b8c01b872b00361cb40a884130ada19c43468e710c1a395c0928e7e80eb00fc3ae91450ebe00c411889bf09ca443c015871501164abc16e81bb05c600dc395801b0e5a0544209856d0ce201d473c8e451caa1a3407c805b1cd5022e01f875d228a1d7c0188231137e139404580fa80eb00fc3af875d006208c44df91451d2a139404587290e4e3a7403a8d091d3603ec73c833305a901d601f875f0eba00c42b687130e221a4a018c7290e56112c01f806d006214ac03a848f01d63a5a018c7290e56112c07287270e5a0ccc19e8031275d01d604e8eac80a31c9cadb403f80da002439487270e5600fc22584b300a23a948f5847b09b63ac471e83a10b8d0146394872b089612cc0048727091e124423e8ea11d3e171c26d817307f238e201fc06d01aa00fa004c7290e261c44395872d0592002404a829d1e560a3ca12846500a10026164809b00ea02a4062910f251a589400d80fb1c1a387c393872b1c56121471385c10b8e47bc00483c11c3503ee062928d0e4e1cac07a80d301b503d62488d6c81cb1c9c3958c430b8e036e74c803989123ac201bc039006e397a062c0a9018a4764028c05101ab035426e8e2081ab11bc23e8e1e818b38f471c847d1c1902a614b82a1000e1c4438986970e521c9c74784630dee39b406d400785420a5c05f87130e22589434980070676204203ac0a900ea028e1508e8a80eb02a404d80a3059201d471280c19d3e11f475640a98136028c16480a7137201d63af87270e561d748a289bf09ca02a425287270e56081c2e08074814f1d7c3ae80a7018245144df84e481830a8474482a108ea3a3a051c75f0e521cac3ae8e3b014638dc225823109d638e420e847708a2013470640a3890238f204dc0c101160b243af87290e561d7406a80e5018a035c118844b014603ac04d8e1e81d712242408e2481471ca4395875f0eba022c16480c101aa039406280d70462112c18487130e221c9c14b82a11d0e1214240837706d63aaca1280a30b8e065c22f856681af1d7c394872b0eba3a7c240848f1d26035c71040c58e521c4c38887270e5603ac0628e93091212147108ea1052e170434b84630a3a0dda072c0d501ca3a94075c309221e00b416040e581aa022c3af87290e4e1cac3ae8ead1d4a08c42258e9b090611fc71580cf1d61035606a847d08e2031474d40d581aa037671580d98542)))) (q (q (ReplayFast.packedGroup 6 0x12e098801d0276223c02c88512742208400283bb07ae265c67f822f2b190006098813b111e208400283bb00b2214400e80570d8e0264121804b04aa4dfc1eb800119fd026602b80590d8e028c04f80a101320294053840305d5029e02b805906be02844e940a586be16c2051c05700b20d7c3638ef102c2015c36384ef005a484a000c5fb2b160002047c32f023d01e621791a880e7090c48f832f23c101660068093026204ec447885102fe090c43284a300ae190400e93a1085e04a44e940378126583a013c5e30009005669083d70126317a001d3ef0c5e465c001400fa8320a9c0b8804080071cf493b873d0eda000c04983fb11e5000e9f78003001e0a7c9ac400f8c72003c18586d700ed003e001803b0e7a16e403c8635006e019c132844b00b2487c2fb86c70639000e001833127de000c31a80150186184400740158b7216fc0478015004e59a42308073089a019c31685390dee4bc2039c6c70bb201ca047c1cb01a2184c007d2f10e7a1db401886c72ca6003c978850d0a2e023c1509358811f16e40a3400380761cf409c800305d24bfc05180a5230656e42dc808e814b184c0f040a3a7de16e401d800301760ba439e808e8007000c9f7409b81a247f4a5d40038006189c97886330bf217dc30485f5014a112c033926f0615000e9f785bf0b72466c04d803b0e7a06b43a0800281374fbc03085b90b7e466c052844b0136028c03386d70615029601d873d0e82004c001c003054d028e8cd844b00ce01de39e80930e8201da04dc62d01ce129c29c403380760012001c00300650256001810a8123000c1cc408f80060702045c003032901e6001823480ef000c2a5407580060d12038c00304a50106001804080d7000c2664061800644aa02ec0031eb9016e0018ec880a3000c2b840458006581a021c003221100fe00192868073000c11d403780060b9a018c0030ec5006e00187248033311c08c8b4a801317c4002400780064f8c0204005800a001c0b54005a32e0012003c3dd031d0016049800721860014843400781260594002c00d0315000e002800300121ca4393872b0062006c003804d23824e7c14c8055008a07da003c0310006002439487130e221c9c003803708c5001e0188009000e001400187130e223a6c2368ea5006e5892003c031000600243898711000e006401bc2990d25001e00180070eba1bfc00287290e4e4e7c2318ea508e63ab2018c00500623a2423c8e8e8063001402e8e87090a3a3a002c00300121ca438987110e4e001400d8eb108c61a4c14c8e8c8037000c00396468033017400180070eba1bfc3af87290e4e1cac23192d91d663a147568e9b09ca1ba4120400580121c9c39580ce800700fc0028009000e1c9c395875d0e5a03a40cd829f229601dc8cd8019009a0bc400180f101160c5416040038eba001c178875f0e521c9c3068e3f1c823914001865705ae2f42002ce8f000a1c9c395801b1d1211e4038401b800a1c9c395805d1d0e1214038400580121ca439580051d163a3c24084751d0e58dc744400580123a3c0028e87009a58d4744847900ea3a32002c72700361ca474784630ce20024076850d0a72001c3af875d0e5a11bc2428e891d1a1a341fb8005054a53ec0f5818d0086443c1188e4b0826025417080f700b639da00dc7290e4e1cac03c852f1d1e112c743806b06d500260188039001200dc23d8487091a006c030852f1d3d00c60048037003600c403c4039ac82002201bc0090b1e00dc70f80a71c5500de047800900361ca4393872b089614bca354009801201447134009801200dc01c805124d63a6201cc08f0036024429787b10071024639587290e4e0272030c7290e56112c4f980090e4e018431685c0806f00dc75080518e561c9c2e0862f001100de004847d1d6218bc395847d0f463ac2004c01b0e521c9c395808f00a2002401b89f3089614bca358ea108fa152201bc00900a200dc07a80da806f4a340474009811e00dc028808f00361c9c395800928d6006c047805100121c9c39580718b823a32004c7290e5614bc22580091d0d014671480911c22028c713857f013601c40288e0e8147023c395801b0e4e170429787290896387c04ec05f06d50246393872b0122026c2e38e2681371c9c3958c428123061c70d408f803601e6003944080c33a4c74b84771c3d01460c98e1a8037014400382a70e521cac03080791c3e006c7128f2b0836388423a8e2a80f3006c0308e25090238aa030c01b011e018474b80eb1d59018600d808f01821ca4395844b0036014473780790ebe1d7420d89bf1e56598471d8e630ce20182047c18100a2001c153405d8e561ca4225875f0eba017203cc01b000e3a0c70c848f1d0901764df823080a3006c02887290e4e01742318eac80bb0144048805d0592156c05980071d0a399c1658e7e80bb026c0488007011e014404e90ed070a0e242478007003601747428e911ca2077403c80a51d65027604880070036023c96980510eba0bac04e8e851cce39fc8f580a525b23acc98a8ea8813b1ca4393806b17ad026e0488007055902460c0808f811e0a4470d408f80a238ac03587270e52001c70c801b1c4a1bac7028a0f0e5a024406f875d055a384c04794ef048e0bc41758ea721da388c1c2838909e6387470882f903ba078a028c09b00a2) (ReplayFast.packedGroup 6 0x763a18769004e1b7400e406f80e6069c041800702a6594c25180010112151c21b8574800b17a4002406b8c2e0012034c5f30009017e2f7800480bb041c046405b800e4c0a02cc0030371015e001821e809f001c207403f8a46020a015c02b007e3db41658f76807f0474190402387ae020a00fc04701320dfc02a4007800e1d040114015912615e42e085c303424612003c015000e008c39e801f252613b497185ea802b465c011400780461cf43aa80230e7a024401f8da9003e0164003917d2cd6005438081b50eae13c200ac32d2615001e00a80230e7a016c2a680390122015c02c86db1b524db402785ef0bd2017491c85bd007e001c00f920d00bd00e601c813680bf580c153405b8046007c76040598046007c9868ec080af1cf40498095038d00fe04881a9003e1b0401f80230e7a36a40da81450ccd00fe011873d1b52477c3678313046600fc76186170352021c04d80ed09d100fe04880230e7a01d43678313057a021c119803f0c3a1d9c97d84f10d82154c0e385e70be60ccc101403f8e7a36a490e8eb501ce0c42011c093004500ee1a483470095008e0638023018100563f780152c96053a00ac6d5002a111c25e402ba0123d8c167900e802b075c9d5803f002a18549064015807e075c906803b27560164a4a86c10ec21fbc01f91fb244a18043a1801f01261454885833d03a2001400b8015000210dc24d805728fa062428f809f011200ac00382472039015e031805700fe091c418405998a600fe01d86d5003e02d406185370df6030c05a87ef01261b0495988f2807700ec1998093067a23ca01dc6bf0daa1bf200fc05b0006024c00f808300760f8c042403b8006024c011806b0145007e01f802100060424000803b000a12cc00b8641093602cc02f87690c02174c41a8837102a208c40c886926de027483595df09824a3c99680c909160b4c142801f00b1017e001803b000a005c24d810900021b2c36a94fd00be032201fc03b000a000c0848001007e1b2c36a80c9002e126ca7e805f90ce2054835403f8006024c97086c1014a4b84360803f26c21dac9598341047d00fe47392e10d820424001874301921cbc01d8005002e0004320809320d6213c431936f018a00fca7885472b8a012a01fc08907ae026201ec3d7009900be04980c680471b04011820d26ae0cdc18895bf1eb648a42968533062a0804068402380d204b4360808100f6172c0db8023037e010c04e844b007e0cdc839802f007a101c1648eb51f1a0a7c1488f19208201bc1724023805e020403d803d00d206dc2e58337025a1b04054814d0062008c7de844b09c201f420d84d71d6a0a7c1d14023805e000421c805f07ca008a034d25500d202061e086f880d30204034808f1d6a466c19b82a7047248fa047c081235a01a6360839700d1020643f9357035e02041e0866303cd02060f480b910fe0cdc360876f072e080a03fc08f26ee01fa00ac08307ba0202000c001002900660008018811b000404640cf8002076a064c00103ed031e00082ee818b0004aa440c18002094205fc001060902f60008268816f00041ab40b380024a9a055c00122e902a60008a28814f00040ef40a580024eba051c0011f25028600088f4813f00046d840998002342a047c0011b9d02260008c46810b00045d94083800230ba040c0011a7901fe0008d9880f3000459c407380023022036c00117e5017e0008c3a80b300045dc405780022f2202ac00119e901360008d2c80970004640404980023402016c001133d00ae0008bbe80530004578402580022c1a011c0011681005e0008016803b025425540179a56024c0e14001800201fa006c54d00090006040800d0112015c00e8131002e04ec447885101260004a81911c803b04c40008243003a0f6c09d4017865e04e448a4001802e0004049800d02d2302a00bc0930002101c041400180b200047a5805907ca04c409d888f10ca190402b801d10a24dfc12193a1085e04a40008b0f07ae0162000c059026204ec447886510a2007402b8017000219049d0937f07ba10bc121812907ae00345844001802e0164098813b111e007402b800106560f5c0114001802e04c409d888f10423bcc0008059003a015c08983d719fe008c03c8a94804701cc58c401787ca0162000c05907ae0164098813b111e007401181130656090c02b80010d8e0f7400b8cd70756023a00bc0170046044c0988059003a04ec44786410656001444687330a8e00a200bc059026204ec447801d00ae017c00b89e28047015c098801d0276223c02c805f002e0d7c428802300b2009402f80570262007409d888f002e0d7c06389cd0c8201641af8f4d0a820164098813b111a1ccc014c3610eed009602b8131003a04ec447805900be005c1af885126fe273200bc5fb0d8e028400b822f253613bc014842f2426090c8d44017814217ec42886c702260cac1219213005a13bc21793a100e5000609880570276223c02c80010226015400e832b0486005a011c42f2742273200bc049004a065c21e4001804604c409d888f104200141dd8059000200ac02b8655002e114405589ea804b1b1c04240238002005c01180290bf644d40ec400180da04c409d8895100e223c428801d000210bc02693a10096015424a802d004a016409883d71a0e116c691856b01c1)) (q (ReplayFast.packedGroup 5 0xc000407780ee000203fc1cb000101f600c820e80f700641fa407980321032039c0191df5016600c8059000101c600c80fe80af000400c805680df006430e800080db0064278404f809e0002034c4ed0001019600c86b480c7006413940618616000202ec01911e5015600c9122809b00642f5404b8e820002024c0192a51011ea158000807f4fbc000403da47a000201dc73f000100ce39e8000805f006410d402d80322e92014c5bd0001009e00c8606804b0f1c0004023a16e11bc23e90ab24763c42010c01903a63bec038401f8766000200ec0010e7a381a00cd197000100269ac8000800b002400240178bd601f490b86888003024c0608093000201842ff80bc8003006400f8093018200641eb802f040a01ec00b8001003a186c2e281b70042287c1b98007012600fc036815b0a6a3fda00bc09300520062000c019012600a40178001040a005a00fc0930155005e04980ab0031000600c8093015600640498023000201ec00c83d7003a167400380931ec2054a000ca8b00f6211c3f5884510ca00bc00c809307ae03043628001002e190400f86b70796287c012401f8126001c0a9802f00321b2c00f88e707d20096550806c803f1b2c36680790ed5007604980c7012600740378062803b0f5c00cc025005e0064049807300aa001c0268017008e148c019801d0192017432286cd104a2124102807b005a01244ed8099003e00f42ce800d1e7221ac24c8601004d00b609085a926ea097403496530001007600b805500660264003804d008e148c03f802d1096020402485fd000219040498073143e081401d804b00f6073c2ce800d10d6180400e402d86521d0c0498073005a1fb450f82050076012c03d917f07d2025c0324081800219040498073298a150c41394cb143e012a03fc099008e594c4ed8069016e188a02ec77b10d2032405786ab00ba000203ec0970d11004635c8fcd2476004203cc743019100fe031803f02a500f600086ab00790066109801880df083405e4019841a0064019c093017900a61eb808880330834455892b0786024c00c814d1f6600a47d594ff1f5a11f423a8ec722263eba014c48108de3ebcb128fac8033083404980190426000c05440258126030200cc213041a024c00c88ab0052009401988ab0bea01840374025915600a41f380ce803322ac04985f500320004b2980be803322ac03d8119014224540128093000e029c00c80bf1156028401985f500c201e400b81590c8202c406440359f823c847f8803501ee05d409387a50f0e1164271907480b73b0ca5c805b01961a2203aca3b0d5628da015ceb708fa00aa013c05f004d) (q (ReplayFast.packedGroup 4 0x2c2fe804b007e00a404980330116011402380ad089e00e4a0c805300fe008402a400b807e00a402580070066002c0218047088a00340208039054e01fc0318064801b00fc014804b000e00cc0ae80bb01720192005c06100160164033400180c2002c033803f0096001c0018033009e000402f800d00d6020400a40018066012c0278003002e07d4000400b8096001c001801d02f61b84037400980fa0022002c009007a067c0028003005d00160018009007a067c0028079001600240cf804900b201dc033400b8012001c01e819f000a170c2fe804900e6007c0498013007649747ee960924c6002c0f4802723ea00c4022854f04c61b22005c009003e00ec034804c800b001c004803d033e007c91885c3009201cc0df8093002600ec038805900ae01a402186cf00de01dc07180ef00da005c365801900ce003c00695ef085e15bc34280510036001424c805b0022008c015800a804728e451b807525ad0046004819f0b8615bc00f923105ee00dc004819f0b8615bc0388559003e48c40498527002200d43558023005a2e4c1f58b8080b7231417b8bc5178e2f0c35592d68027004c02d4025804a0022040c0bb00c9013e02680cd009d006e087810d0035016e049805c803300ec32840178032005a000c05b000100d600c80348007) (ReplayFast.packedGroup 1 0x4a000401f80030b8500060018001001200fa000c0010126276c02e4001800a01ec00080070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33617 : (runProg 6 (evenMask 217) (s33617,get4 s33617 0) p33617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h80 h84 h93 h100 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33617 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R Z7357 u28 28),(R u1 Z5 1)⟩,⟨(R u80 Z794 80),Z4683,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u127 Z1597 127),(R Z5334 u93 93),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2401,(R Z5857 u117 117),Z2401,Z2401⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,(R Z7734 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,Z4833,Z943,Z943⟩,⟨(R u36 Z1830 36),(R Z5429 u93 93),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2637,Z6506,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z418 65),Z4203,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),Z4961,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R Z5549 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z6837 u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4384 u93 93),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1365 u28 28),Z5216,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2198,Z5650,Z2198,Z2198⟩,⟨Z3351,(R Z6995 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,(R Z7559 u116 116),(R u65 Z27 65)⟩,⟨(R u80 Z810 80),Z4745,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u65 Z1695 65),(R Z5364 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6002,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z293,Z3881,(R Z7759 u28 28),Z293⟩,⟨(R u84 Z1013 84),(R Z4869 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1895,(R Z5464 u107 107),Z1895,Z1895⟩,⟨(R u36 Z2669 36),Z6638,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨Z456,Z4243,Z456,Z456⟩,⟨(R Z1203 u20 20),Z4981,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u36 Z2042 36),(R Z5575 u93 93),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2962 121),Z6864,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z592,Z4425,Z592,Z592⟩,⟨Z1393,(R Z5238 u107 107),Z1393,Z1393⟩,⟨(R u36 Z2251 36),Z5741,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3412,(R Z7085 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,Z7608,(R u1 Z43 1)⟩,⟨(R u65 Z856 65),Z4786,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,(R Z5385 u107 107),Z1746,Z1746⟩,⟨(R u57 Z2512 57),Z6126,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4019,Z7808,(R u71 Z325 71)⟩,⟨(R Z1072 u117 117),Z4922,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5492,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2813 126),(R Z6729 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z483,(R Z4278 u107 107),Z483,Z483⟩,⟨Z1228,Z5019,Z1228,Z1228⟩,⟨Z2083,Z5609,Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z6888,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z657,Z4464,Z657,Z657⟩,⟨(R u84 Z1437 84),Z5287,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5780,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3489,Z7153,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3800,(R Z7683 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),(R Z4815 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5408 u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2593,Z6374,Z2593,Z2593⟩⟩,⟨⟨(R u71 Z361 71),Z4072,(R Z7851 u116 116),(R u71 Z361 71)⟩,⟨Z1108,Z4942,Z1108,Z1108⟩,⟨Z1968,(R (R Z5517 u93 93) u117 117),Z1968,Z1968⟩,⟨(R Z2874 u117 117),Z6775,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z519,Z4308,Z519,Z519⟩,⟨(R u30 Z1293 30),(R Z5194 u93 93),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5629,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z6920,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4600 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5316,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2336,Z5817,Z2336,Z2336⟩,⟨Z3550,(R Z7249 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3658,Z7505,(R u1 Z13 1)⟩,⟨(R u80 Z798 80),Z4702,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1637,(R Z5338 u93 93),Z1637,Z1637⟩,⟨(R Z2426 u63 63),Z5866,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3840,(R Z7743 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z952 84),Z4849,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u36 Z1834 36),Z5436,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2656,(R Z6542 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z427 65),Z4215,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),(R Z4966 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),(R (R Z5556 u93 93) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),(R Z6844 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 Z579 80),(R Z4392 u93 93),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1375,(R Z5224 u93 93),Z1375,Z1375⟩,⟨Z2212,Z5714,Z2212,Z2212⟩,⟨Z3357,(R Z7000 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R Z7578 u28 28),(R u65 Z31 65)⟩,⟨(R u1 Z819 1),Z4749,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1703 65),Z5368,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2482,Z6018,Z2482,Z2482⟩⟩,⟨⟨Z297,Z3955,(R Z7767 u28 28),Z297⟩,⟨(R (R u84 Z1020 84) u116 116),Z4876,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1919,Z5470,Z1919,Z1919⟩,⟨Z2677,(R Z6666 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z465,Z4253,Z465,Z465⟩,⟨Z1212,Z4986,Z1212,Z1212⟩,⟨(R u36 Z2048 36),(R (R Z5581 u93 93) u117 117),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6868,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z615,(R Z4434 u107 107),Z615,Z615⟩,⟨Z1424,(R Z5243 u117 117),Z1424,Z1424⟩,⟨Z2255,(R Z5754 u107 107),Z2255,Z2255⟩,⟨Z3424,Z7124,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R Z7625 u116 116),(R u65 Z63 65)⟩,⟨Z883,Z4792,Z883,Z883⟩,⟨Z1758,Z5391,Z1758,Z1758⟩,⟨(R u121 Z2535 121),(R Z6162 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4030,(R Z7813 u116 116),(R u71 Z329 71)⟩,⟨Z1076,Z4927,Z1076,Z1076⟩,⟨Z1953,Z5497,Z1953,Z1953⟩,⟨(R Z2821 u117 117),Z6740,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z487,Z4287,Z487,Z487⟩,⟨(R u57 Z1242 57),(R Z5026 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2097 57),(R Z5613 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,Z6892,Z3071,Z3071⟩⟩,⟨⟨(R u80 Z680 80),Z4543,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1443,Z5296,Z1443,Z1443⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5790 u107 107),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3500,Z7158,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,(R (R Z7695 u28 28) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z905 84),(R Z4819 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1817 u107 107),(R Z5413 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2608 u116 116),(R Z6410 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4087 u107 107),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1123 u94 94),Z4946,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1973,(R (R Z5533 u93 93) u107 107),Z1973,Z1973⟩,⟨Z2888,Z6802,Z2888,Z2888⟩⟩,⟨⟨Z540,Z4330,Z540,Z540⟩,⟨Z1317,(R Z5199 u107 107),Z1317,Z1317⟩,⟨Z2171,(R Z5634 u117 117),Z2171,Z2171⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z6961 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4612 u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1553,Z5320,Z1553,Z1553⟩,⟨(R Z2346 u125 125),Z5829,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3574,(R (R Z7255 u28 28) u116 116),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,Z7518,(R u1 Z18 1)⟩,⟨(R u80 Z802 80),Z4724,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5344,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u127 Z2435 127),Z5962,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z269,Z3860,(R Z7749 u28 28),Z269⟩,⟨(R u84 Z998 84),(R Z4855 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u36 Z1838 36),Z5440,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2660 u116 116),(R Z6594 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z436,Z4224,Z436,Z436⟩,⟨(R u71 Z1167 71),(R Z4971 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R Z5566 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),Z6851,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4403 u93 93),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1384,(R Z5228 u93 93),Z1384,Z1384⟩,⟨Z2243,(R Z5723 u107 107),Z2243,Z2243⟩,⟨Z3376,Z7018,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R Z7590 u28 28),Z35⟩,⟨(R u65 Z840 65),Z4774,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1715 36),(R Z5373 u107 107),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u80 Z2489 80),Z6046,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨(R u7 Z315 7),Z3984,Z7778,(R u7 Z315 7)⟩,⟨Z1030,Z4887,Z1030,Z1030⟩,⟨(R Z1923 u117 117),(R Z5476 u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2688 u20 20),(R Z6694 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨Z472,(R Z4259 u93 93),Z472,Z472⟩,⟨(R u84 Z1220 84),(R Z5003 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2072,(R Z5599 u107 107),Z2072,Z2072⟩,⟨(R u57 Z3020 57),Z6875,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z629,Z4445,Z629,Z629⟩,⟨(R u84 Z1428 84),(R Z5264 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u36 Z2259 36),(R Z5759 u107 107),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3430,(R Z7133 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,Z7639,(R u65 Z67 65)⟩,⟨(R Z887 u20 20),Z4796,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1762 u100 100),Z5398,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2548 121),(R Z6226 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4044,Z7824,(R u71 Z333 71)⟩,⟨(R u30 Z1081 30),Z4932,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1957,Z5506,Z1957,Z1957⟩,⟨Z2848,Z6745,Z2848,Z2848⟩⟩,⟨⟨Z491,Z4295,Z491,Z491⟩,⟨(R u57 Z1254 57),Z5040,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2119 121),(R Z5618 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6896,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z696,Z4562,Z696,Z696⟩,⟨Z1464,Z5301,Z1464,Z1464⟩,⟨Z2313,(R Z5802 u107 107),Z2313,Z2313⟩,⟨Z3506,(R Z7170 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3824,Z7707,(R Z162 u20 20)⟩,⟨Z909,(R Z4823 u93 93),Z909,Z909⟩,⟨(R u36 Z1822 36),(R Z5421 u93 93),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2613,(R Z6442 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4103,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1128 u94 94),Z4950,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1977,(R (R Z5538 u93 93) u117 117),Z1977,Z1977⟩,⟨(R (R Z2904 u54 54) u64 64),Z6813,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),Z4351,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1337 u94 94),Z5203,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2180,(R Z5639 u117 117),Z2180,Z2180⟩,⟨Z3317,Z6978,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z748 71),Z4650,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1577 u63 63),Z5324,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2382 126),(R Z5839 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3595,Z7273,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,Z7541,(R u65 Z22 65)⟩,⟨(R u80 Z806 80),Z4738,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u1 Z1672 1),(R Z5348 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2449 u107 107),Z5986,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z289,Z3864,(R Z7753 u28 28),Z289⟩,⟨(R u84 Z1004 84),Z4862,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,Z5459,Z1871,Z1871⟩,⟨(R Z2664 u116 116),Z6614,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z452,Z4232,Z452,Z452⟩,⟨(R u71 Z1174 71),(R (R Z4975 u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R Z5570 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z6859,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z588,(R Z4412 u93 93),Z588,Z588⟩,⟨Z1389,(R Z5232 u93 93),Z1389,Z1389⟩,⟨(R u36 Z2247 36),Z5736,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3385,(R Z7032 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R Z7594 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R Z4780 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1726 36),Z5379,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u80 Z2498 80),Z6074,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨(R u71 Z320 71),Z4010,Z7798,(R u71 Z320 71)⟩,⟨Z1046,Z4895,Z1046,Z1046⟩,⟨Z1931,Z5486,Z1931,Z1931⟩,⟨(R (R Z2743 u54 54) u61 61),Z6719,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z479,Z4272,Z479,Z479⟩,⟨Z1224,Z5010,Z1224,Z1224⟩,⟨(R Z2079 u100 100),(R Z5604 u117 117),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3033 57),(R Z6881 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z649 u93 93),Z4452,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1433,Z5275,Z1433,Z1433⟩,⟨Z2280,Z5774,Z2280,Z2280⟩,⟨Z3445,Z7146,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R (R Z7650 u28 28) u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z894 84),Z4806,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1771 36),Z5403,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6354,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z338 7),Z4059,(R Z7830 u116 116),(R u7 Z338 7)⟩,⟨(R u30 Z1090 30),Z4937,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1962,(R Z5513 u93 93),Z1962,Z1962⟩,⟨(R u127 Z2859 127),Z6759,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z500,Z4303,Z500,Z500⟩,⟨(R u121 Z1276 121),Z5048,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R Z5622 u107 107),Z2136,Z2136⟩,⟨(R Z3120 u128 128),Z6900,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4584,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5308 u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5807 u107 107) u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3524,Z7211,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z194,Z3828,(R Z7716 u116 116),Z194⟩,⟨Z935,(R Z4829 u107 107),Z935,Z935⟩,⟨(R u36 Z1826 36),(R Z5425 u93 93),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2623,Z6462,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z392 1),Z4192,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),Z4956,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),(R Z5543 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2920,Z6822,Z2920,Z2920⟩⟩,⟨⟨Z555,(R Z4378 u93 93),Z555,Z555⟩,⟨Z1341,(R Z5208 u93 93),Z1341,Z1341⟩,⟨Z2187,Z5644,Z2187,Z2187⟩,⟨Z3326,Z6988,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z787 80),Z4667,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1585,(R Z5330 u93 93),Z1585,Z1585⟩,⟨(R u126 Z2390 126),(R Z5848 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3620,(R Z7285 u116 116),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R Z7358 u28 28),(R u1 Z6 1)⟩,⟨(R u80 Z795 80),Z4684,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u127 Z1598 127),(R Z5335 u93 93),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2402,(R Z5858 u117 117),Z2402,Z2402⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3835,(R Z7737 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z947 84),(R Z4834 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u36 Z1831 36),Z5432,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2651,Z6514,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z421 65),Z4204,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),(R Z4962 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R (R Z5552 u93 93) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z6840 u28 28),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z575,(R (R Z4387 u93 93) u107 107),Z575,Z575⟩,⟨Z1370,(R Z5218 u117 117),Z1370,Z1370⟩,⟨Z2207,(R Z5708 u107 107),Z2207,Z2207⟩,⟨Z3352,(R Z6996 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,(R Z7562 u116 116),(R u65 Z28 65)⟩,⟨Z811,Z4746,Z811,Z811⟩,⟨(R u65 Z1698 65),Z5365,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6006,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩⟩,⟨⟨Z294,Z3895,(R (R Z7761 u28 28) u116 116),Z294⟩,⟨(R u84 Z1017 84),(R Z4870 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1897,Z5467,Z1897,Z1897⟩,⟨Z2671,Z6642,Z2671,Z2671⟩⟩,⟨⟨Z459,Z4244,Z459,Z459⟩,⟨(R Z1205 u20 20),(R Z4982 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2044,(R (R Z5577 u93 93) u117 117),Z2044,Z2044⟩,⟨(R u121 Z2963 121),Z6865,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z596,Z4428,Z596,Z596⟩,⟨Z1421,Z5240,Z1421,Z1421⟩,⟨Z2252,Z5744,Z2252,Z2252⟩,⟨Z3413,(R Z7097 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,Z7613,(R u1 Z44 1)⟩,⟨Z864,Z4788,Z864,Z864⟩,⟨Z1755,(R (R Z5386 u107 107) u117 117),Z1755,Z1755⟩,⟨(R u57 Z2515 57),(R Z6130 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4022,Z7809,(R u71 Z326 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4923 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5494,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z6731,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z484,(R Z4279 u107 107),Z484,Z484⟩,⟨Z1232,(R Z5023 u107 107),Z1232,Z1232⟩,⟨(R u57 Z2086 57),Z5610,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6889,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u30 Z660 30),(R Z4518 u107 107),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u84 Z1438 84),Z5292,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2290 u100 100) u107 107),Z5781,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3491,Z7154,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,(R Z7690 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),(R Z4816 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1814 u100 100),Z5409,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2596,Z6382,Z2596,Z2596⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4082,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1114,(R Z4943 u107 107),Z1114,Z1114⟩,⟨Z1969,(R Z5518 u93 93),Z1969,Z1969⟩,⟨Z2878,Z6794,Z2878,Z2878⟩⟩,⟨⟨Z522,(R Z4314 u93 93),Z522,Z522⟩,⟨Z1296,Z5195,Z1296,Z1296⟩,⟨(R (R Z2162 u46 46) u58 58),Z5630,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6952,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4602 u107 107),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5317,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2342 u125 125),Z5821,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3564,(R Z7250 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,Z7508,(R u1 Z14 1)⟩,⟨(R u80 Z799 80),Z4703,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u80 Z1638 80),Z5341,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2427 u63 63),(R Z5869 u117 117),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z247,Z3854,(R Z7744 u28 28),Z247⟩,⟨Z958,Z4852,Z958,Z958⟩,⟨(R u36 Z1835 36),Z5437,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2657,(R Z6550 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z428 65),Z4216,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),(R Z4968 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),(R (R Z5557 u93 93) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),(R Z6845 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z580,(R Z4396 u93 93),Z580,Z580⟩,⟨Z1377,(R Z5225 u93 93),Z1377,Z1377⟩,⟨Z2213,Z5715,Z2213,Z2213⟩,⟨Z3372,Z7011,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,Z7584,(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z4768,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),(R Z5369 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2484 80),(R Z6022 u116 116),(R u80 Z2484 80),(R u80 Z2484 80)⟩⟩,⟨⟨Z298,Z3974,Z7771,Z298⟩,⟨(R (R u84 Z1021 84) u116 116),Z4883,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1920 u117 117),Z5471,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u36 Z2678 36),Z6674,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨Z467,Z4254,Z467,Z467⟩,⟨(R u84 Z1215 84),(R Z4987 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2059,(R (R Z5582 u93 93) u117 117),Z2059,Z2059⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6870,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z620,(R Z4436 u107 107),Z620,Z620⟩,⟨(R u84 Z1425 84),Z5244,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u36 Z2256 36),(R Z5755 u107 107),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3425,(R Z7129 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R Z7628 u116 116),(R u65 Z64 65)⟩,⟨Z884,Z4793,Z884,Z884⟩,⟨(R Z1759 u100 100),(R Z5393 u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2541 121),(R Z6194 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4034 u117 117),Z7819,(R u71 Z330 71)⟩,⟨Z1077,(R Z4928 u107 107),Z1077,Z1077⟩,⟨Z1954,(R Z5499 u117 117),Z1954,Z1954⟩,⟨Z2825,Z6741,Z2825,Z2825⟩⟩,⟨⟨Z488,Z4288,Z488,Z488⟩,⟨(R u57 Z1248 57),(R Z5027 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2099 57),Z5614,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6893,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z689 80),Z4548,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u30 Z1449 30),Z5298,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2294 u100 100),(R Z5794 u107 107),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3501,Z7163,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3808,(R Z7696 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z906 84),(R Z4820 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1819 36),Z5415,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2610 u116 116),Z6418,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4091,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1124 u94 94),Z4947,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1974,(R Z5534 u93 93),Z1974,Z1974⟩,⟨Z2897,(R Z6804 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R Z541 u107 107),Z4331,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1322,Z5200,Z1322,Z1322⟩,⟨Z2173,Z5635,Z2173,Z2173⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z6972 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4614 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1554,Z5321,Z1554,Z1554⟩,⟨(R Z2347 u125 125),(R Z5833 u117 117),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3575,(R Z7256 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R Z7520 u116 116),(R u65 Z19 65)⟩,⟨(R u80 Z803 80),Z4734,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1659,Z5345,Z1659,Z1659⟩,⟨(R u127 Z2437 127),Z5974,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z270,Z3861,(R Z7750 u28 28),Z270⟩,⟨(R u84 Z999 84),Z4856,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z1839 36),Z5441,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R Z2661 u116 116),Z6602,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z440,Z4227,Z440,Z440⟩,⟨(R u71 Z1169 71),(R Z4972 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),(R Z5567 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),Z6852,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u80 Z584 80),(R Z4404 u93 93),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1385,(R Z5229 u93 93),Z1385,Z1385⟩,⟨(R u36 Z2244 36),Z5726,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3378,(R Z7020 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R Z7591 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R Z4775 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1720,Z5375,Z1720,Z1720⟩,⟨Z2491,Z6054,Z2491,Z2491⟩⟩,⟨⟨(R u7 Z317 7),Z3986,(R Z7780 u116 116),(R u7 Z317 7)⟩,⟨Z1032,Z4889,Z1032,Z1032⟩,⟨Z1924,(R (R Z5477 u107 107) u117 117),Z1924,Z1924⟩,⟨Z2735,(R Z6710 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z473,(R Z4260 u93 93),Z473,Z473⟩,⟨(R u84 Z1221 84),Z5006,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2076,Z5601,Z2076,Z2076⟩,⟨(R u57 Z3021 57),(R Z6876 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z632,Z4447,Z632,Z632⟩,⟨(R u84 Z1429 84),Z5266,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u36 Z2260 36),Z5766,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3437,(R (R Z7135 u28 28) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R Z7641 u116 116),(R u65 Z68 65)⟩,⟨Z889,Z4797,Z889,Z889⟩,⟨Z1763,(R Z5399 u117 117),Z1763,Z1763⟩,⟨(R Z2556 u117 117),(R Z6254 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z334,Z4056,(R Z7825 u116 116),Z334⟩,⟨Z1082,(R Z4933 u117 117),Z1082,Z1082⟩,⟨Z1959,(R Z5510 u93 93),Z1959,Z1959⟩,⟨(R Z2850 u63 63),(R Z6746 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z492,(R Z4298 u117 117),Z492,Z492⟩,⟨(R u121 Z1265 121),Z5042,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),(R Z5619 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3107,Z6897,Z3107,Z3107⟩⟩,⟨⟨(R Z703 u94 94),Z4570,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1473 u61 61),(R Z5303 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5803 u107 107) u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,(R Z7178 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3825,Z7708,(R u84 Z181 84)⟩,⟨Z910,(R Z4824 u93 93),Z910,Z910⟩,⟨(R u36 Z1823 36),(R (R Z5422 u93 93) u107 107),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2617,Z6446,Z2617,Z2617⟩⟩,⟨⟨(R u71 Z370 71),Z4114,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1129,(R Z4952 u93 93),Z1129,Z1129⟩,⟨(R u7 Z1981 7),(R Z5539 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2907,Z6814,Z2907,Z2907⟩⟩,⟨⟨Z546,Z4362,Z546,Z546⟩,⟨Z1338,(R Z5204 u117 117),Z1338,Z1338⟩,⟨Z2183,Z5640,Z2183,Z2183⟩,⟨Z3319,(R Z6980 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z749 71),Z4654,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1578 u63 63),Z5325,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2384 126),Z5840,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3596,Z7274,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,Z7548,(R u65 Z23 65)⟩,⟨(R u80 Z807 80),Z4740,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u65 Z1689 65),Z5349,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,(R Z5990 u28 28),Z2454,Z2454⟩⟩,⟨⟨Z290,Z3866,(R Z7754 u28 28),Z290⟩,⟨(R u84 Z1007 84),Z4863,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1879,(R Z5460 u117 117),Z1879,Z1879⟩,⟨Z2665,(R Z6622 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z453,Z4235,Z453,Z453⟩,⟨(R u71 Z1175 71),(R Z4976 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,(R Z5572 u93 93),Z2030,Z2030⟩,⟨(R u121 Z2956 121),Z6860,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 Z589 80),(R Z4414 u93 93),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1390,(R Z5233 u93 93),Z1390,Z1390⟩,⟨Z2248,Z5738,Z2248,Z2248⟩,⟨Z3386,(R Z7043 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R (R Z7595 u28 28) u116 116),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),Z4781,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,Z5380,Z1729,Z1729⟩,⟨(R Z2501 u128 128),Z6082,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4014 u107 107),Z7799,(R u71 Z321 71)⟩,⟨Z1049,(R Z4899 u117 117),Z1049,Z1049⟩,⟨Z1937,Z5489,Z1937,Z1937⟩,⟨(R (R Z2744 u54 54) u61 61),Z6720,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z480,Z4274,Z480,Z480⟩,⟨(R u84 Z1225 84),(R Z5012 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2080,Z5605,Z2080,Z2080⟩,⟨(R u57 Z3034 57),Z6884,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4453 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u84 Z1434 84),(R Z5278 u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2281,Z5776,Z2281,Z2281⟩,⟨Z3446,Z7147,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z88,Z3784,(R Z7651 u28 28),Z88⟩,⟨Z895,Z4808,Z895,Z895⟩,⟨(R u36 Z1773 36),(R Z5404 u117 117),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6358,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),Z4062,(R Z7838 u116 116),(R u7 Z340 7)⟩,⟨Z1103,(R Z4938 u93 93),Z1103,Z1103⟩,⟨Z1963,(R Z5514 u93 93),Z1963,Z1963⟩,⟨(R u127 Z2860 127),Z6760,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z503,Z4304,Z503,Z503⟩,⟨(R u121 Z1277 121),(R Z5052 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,(R Z5623 u107 107),Z2151,Z2151⟩,⟨(R Z3121 u116 116),Z6903,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4590 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5310,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2321 u61 61),(R Z5808 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3545,(R Z7217 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3829,Z7723,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z938 u20 20),Z4830,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z1827 36),(R Z5426 u93 93),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2632,Z6466,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z395 1),Z4196,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1139 7),(R Z4957 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R Z5544 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z6827 u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z561,(R Z4379 u93 93),Z561,Z561⟩,⟨Z1355,Z5209,Z1355,Z1355⟩,⟨Z2188,Z5645,Z2188,Z2188⟩,⟨Z3335,(R Z6990 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u80 Z788 80),Z4668,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u127 Z1586 127),(R (R Z5331 u93 93) u107 107),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2391 126),Z5850,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3644,(R Z7288 u116 116),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3653,(R (R Z7360 u28 28) u116 116),(R u1 Z7 1)⟩,⟨(R u80 Z796 80),(R Z4695 u117 117),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1600 u93 93),(R (R Z5336 u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2423,Z5860,Z2423,Z2423⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3837,(R (R Z7739 u28 28) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z948 84),Z4835,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z1832 36),Z5433,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2652,(R Z6526 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z422 65),Z4211,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),Z4963,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R (R Z5553 u93 93) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),(R Z6841 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u80 Z577 80),(R (R Z4388 u93 93) u107 107),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1372,Z5220,Z1372,Z1372⟩,⟨Z2209,Z5712,Z2209,Z2209⟩,⟨Z3353,(R Z6997 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R Z7568 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z4747 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z5366,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6010,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z295,Z3911,(R (R Z7764 u28 28) u116 116),Z295⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4872 u107 107) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1898,Z5468,Z1898,Z1898⟩,⟨(R u36 Z2672 36),(R Z6646 u116 116),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z461,Z4247,Z461,Z461⟩,⟨(R Z1207 u20 20),Z4984,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2046,(R Z5578 u93 93),Z2046,Z2046⟩,⟨(R (R u121 Z2964 121) u125 125),Z6866,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z599,Z4429,Z599,Z599⟩,⟨(R u84 Z1422 84),Z5241,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u36 Z2253 36),(R Z5748 u117 117),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3417,Z7107,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,Z7614,(R u1 Z45 1)⟩,⟨Z871,Z4789,Z871,Z871⟩,⟨Z1756,(R Z5387 u107 107),Z1756,Z1756⟩,⟨(R u57 Z2518 57),Z6138,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4024,(R Z7810 u116 116),(R u71 Z327 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4924,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1951,(R Z5495 u117 117),Z1951,Z1951⟩,⟨(R u126 Z2816 126),Z6735,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z485,Z4283,Z485,Z485⟩,⟨Z1235,(R Z5024 u107 107),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z5611,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6890,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u30 Z669 30),Z4531,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1439,(R Z5294 u117 117),Z1439,Z1439⟩,⟨(R Z2291 u107 107),(R Z5784 u117 117),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3495,Z7155,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,(R Z7692 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z903 84),(R (R Z4817 u93 93) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5410,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2605,Z6386,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z363 71),Z4083,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1118,Z4944,Z1118,Z1118⟩,⟨Z1971,(R Z5519 u93 93),Z1971,Z1971⟩,⟨Z2884,Z6795,Z2884,Z2884⟩⟩,⟨⟨Z525,(R Z4316 u93 93),Z525,Z525⟩,⟨(R u30 Z1305 30),Z5197,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2164,Z5632,Z2164,Z2164⟩,⟨(R u127 Z3256 127),Z6955,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4603 u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5318 u107 107),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2344 u125 125),Z5825,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3570,(R Z7252 u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R Z7510 u116 116),(R u1 Z15 1)⟩,⟨(R u80 Z800 80),(R Z4711 u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u80 Z1640 80),Z5342,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2429,Z5954,Z2429,Z2429⟩⟩,⟨⟨Z267,Z3858,(R (R Z7746 u28 28) u116 116),Z267⟩,⟨Z969,Z4853,Z969,Z969⟩,⟨(R u36 Z1836 36),Z5438,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2658,(R Z6554 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z430 65),(R Z4219 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),(R Z4969 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),(R Z5560 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z581,(R Z4399 u93 93),Z581,Z581⟩,⟨Z1378,(R (R Z5226 u93 93) u107 107),Z1378,Z1378⟩,⟨Z2214,(R Z5719 u107 107),Z2214,Z2214⟩,⟨Z3373,Z7012,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R Z7588 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z825 1),(R Z4770 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,Z5370,Z1706,Z1706⟩,⟨Z2485,Z6026,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z304 7),Z3975,Z7772,(R u7 Z304 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4885 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1921 u117 117),(R Z5473 u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u36 Z2680 36),(R Z6682 u116 116),(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨Z469,Z4255,Z469,Z469⟩,⟨Z1217,Z4988,Z1217,Z1217⟩,⟨Z2064,(R Z5584 u93 93),Z2064,Z2064⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6872 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z621,Z4437,Z621,Z621⟩,⟨Z1426,Z5245,Z1426,Z1426⟩,⟨(R u36 Z2257 36),(R Z5756 u107 107),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3427,(R Z7130 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R Z7633 u28 28),(R u65 Z65 65)⟩,⟨(R Z885 u20 20),Z4794,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1760 u100 100),Z5395,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2542 121),Z6202,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4038,(R Z7821 u116 116),(R u71 Z331 71)⟩,⟨(R u30 Z1078 30),Z4930,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1955,Z5500,Z1955,Z1955⟩,⟨Z2826,Z6743,Z2826,Z2826⟩⟩,⟨⟨Z489,Z4291,Z489,Z489⟩,⟨(R u57 Z1250 57),Z5030,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2115 121),Z5615,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6894,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z691 80),(R Z4554 u107 107),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u30 Z1453 30),(R Z5299 u117 117),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2295,(R Z5796 u107 107),Z2295,Z2295⟩,⟨Z3503,(R Z7165 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3809,Z7698,Z141⟩,⟨Z907,(R Z4821 u93 93),Z907,Z907⟩,⟨(R u36 Z1820 36),(R Z5418 u93 93),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2611,Z6422,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z367 71),Z4094,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1126 u94 94),(R Z4948 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1975,(R Z5535 u93 93),Z1975,Z1975⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6808 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4335 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1328,Z5201,Z1328,Z1328⟩,⟨Z2175,Z5636,Z2175,Z2175⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6975,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4616 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1564,Z5322,Z1564,Z1564⟩,⟨(R u126 Z2377 126),Z5835,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3578,Z7266,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R Z7527 u28 28),(R u65 Z20 65)⟩,⟨(R u80 Z804 80),Z4735,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u1 Z1663 1),Z5346,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2441 127),Z5978,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z272,Z3862,(R Z7751 u28 28),Z272⟩,⟨(R u84 Z1001 84),(R Z4859 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u36 Z1842 36),Z5454,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R Z2662 u116 116),Z6606,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z443,Z4228,Z443,Z443⟩,⟨(R u71 Z1171 71),(R Z4973 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),(R (R Z5568 u93 93) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),Z6856,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 Z585 80),(R (R Z4407 u93 93) u117 117),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1386,(R Z5230 u93 93),Z1386,Z1386⟩,⟨Z2245,Z5730,Z2245,Z2245⟩,⟨Z3382,(R Z7025 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R Z7592 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),Z4777,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1723 36),Z5376,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u80 Z2493 80),Z6058,(R u80 Z2493 80),(R u80 Z2493 80)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3996 u93 93),Z7787,(R u71 Z318 71)⟩,⟨Z1041,Z4891,Z1041,Z1041⟩,⟨Z1925,(R Z5478 u107 107),Z1925,Z1925⟩,⟨(R (R Z2740 u54 54) u61 61),Z6713,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z476,Z4263,Z476,Z476⟩,⟨Z1222,Z5007,Z1222,Z1222⟩,⟨(R Z2077 u100 100),Z5602,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3022 57),Z6878,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z646 u93 93),Z4448,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u84 Z1431 84),(R Z5268 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2261,Z5768,Z2261,Z2261⟩,⟨Z3441,(R Z7136 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R Z7645 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),Z4800,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1764 u100 100),Z5400,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2560,Z6262,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z335 7),Z4057,Z7827,(R u7 Z335 7)⟩,⟨(R u30 Z1087 30),Z4934,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1960,(R Z5511 u93 93),Z1960,Z1960⟩,⟨(R u127 Z2856 127),(R Z6754 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z497,(R Z4299 u117 117),Z497,Z497⟩,⟨(R u121 Z1270 121),(R Z5043 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R Z5620 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6898,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z705,Z4571,Z705,Z705⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5304,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5804 u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,Z7203,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3826,Z7713,(R u84 Z184 84)⟩,⟨Z915,Z4827,Z915,Z915⟩,⟨(R u36 Z1824 36),(R Z5423 u93 93),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2619,Z6450,Z2619,Z2619⟩⟩,⟨⟨Z387,Z4116,Z387,Z387⟩,⟨(R u7 Z1132 7),Z4953,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),(R Z5540 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2908,(R Z6816 u116 116),Z2908,Z2908⟩⟩,⟨⟨Z548,(R Z4371 u93 93),Z548,Z548⟩,⟨(R Z1339 u94 94),Z5205,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2185,Z5641,Z2185,Z2185⟩,⟨Z3323,(R Z6982 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z751 71),Z4655,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1579 u63 63),(R Z5327 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2386 126),Z5841,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3611,(R Z7276 u116 116),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3679,Z7552,(R u65 Z25 65)⟩,⟨(R u80 Z808 80),(R Z4742 u107 107),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u65 Z1692 65),Z5350,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z5994,Z2459,Z2459⟩⟩,⟨⟨Z291,Z3868,(R Z7755 u28 28),Z291⟩,⟨(R u84 Z1008 84),Z4865,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1893,Z5461,Z1893,Z1893⟩,⟨Z2667,Z6626,Z2667,Z2667⟩⟩,⟨⟨Z454,Z4236,Z454,Z454⟩,⟨Z1182,(R Z4977 u93 93),Z1182,Z1182⟩,⟨(R u36 Z2035 36),(R (R Z5573 u93 93) u117 117),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2957 121),(R Z6861 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 Z590 80),(R Z4415 u93 93),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1391,Z5236,Z1391,Z1391⟩,⟨Z2249,(R Z5739 u117 117),Z2249,Z2249⟩,⟨Z3388,Z7083,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,(R Z7596 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),Z4782,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,(R Z5383 u107 107),Z1743,Z1743⟩,⟨Z2507,(R Z6094 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z322 71),(R Z4015 u107 107),Z7800,(R u71 Z322 71)⟩,⟨Z1050,Z4901,Z1050,Z1050⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5490 u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),Z6724,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z481,Z4275,Z481,Z481⟩,⟨(R u84 Z1226 84),Z5014,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2081 u100 100),Z5606,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6885,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4455 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u84 Z1435 84),(R Z5279 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2284,Z5777,Z2284,Z2284⟩,⟨Z3447,Z7148,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3786,Z7674,(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,(R Z4809 u117 117),Z897,Z897⟩,⟨Z1791,Z5405,Z1791,Z1791⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6362 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4067 u93 93),(R Z7844 u116 116),(R u7 Z341 7)⟩,⟨Z1105,Z4939,Z1105,Z1105⟩,⟨Z1965,(R Z5515 u93 93),Z1965,Z1965⟩,⟨(R u127 Z2868 127),(R Z6762 u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z514,Z4306,Z514,Z514⟩,⟨(R Z1282 u93 93),Z5054,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5625,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z6905,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4594 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5313 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2332,(R (R Z5812 u107 107) u117 117),Z2332,Z2332⟩,⟨Z3546,Z7227,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3830,(R Z7728 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z940 u20 20),Z4831,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1828 36),(R (R Z5427 u93 93) u117 117),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2634,Z6478,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z398 1),(R Z4199 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),Z4959,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R Z5545 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6832,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4380 u93 93),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1358,Z5212,Z1358,Z1358⟩,⟨Z2194,(R Z5647 u117 117),Z2194,Z2194⟩,⟨Z3337,(R Z6993 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z790 80),Z4674,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u127 Z1588 127),(R Z5332 u93 93),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2393 126),Z5854,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3645,(R Z7322 u28 28),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R Z7502 u28 28),(R u1 Z12 1)⟩,⟨(R u80 Z797 80),Z4699,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1606,(R Z5337 u93 93),Z1606,Z1606⟩,⟨(R Z2425 u63 63),(R Z5863 u117 117),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3839,(R Z7741 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z950 84),Z4836,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u36 Z1833 36),(R Z5434 u107 107),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2655,(R Z6538 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z424 65),Z4212,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),Z4964,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),(R Z6843 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u80 Z578 80),(R Z4391 u93 93),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1373,(R Z5222 u93 93),Z1373,Z1373⟩,⟨Z2210,(R Z5713 u117 117),Z2210,Z2210⟩,⟨Z3355,(R (R Z6999 u28 28) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,Z7574,(R u65 Z30 65)⟩,⟨(R u1 Z817 1),Z4748,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),Z5367,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2481,Z6014,Z2481,Z2481⟩⟩,⟨⟨Z296,(R Z3939 u107 107),(R Z7765 u28 28),Z296⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4874 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1899,(R Z5469 u117 117),Z1899,Z1899⟩,⟨(R u36 Z2674 36),Z6650,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z462,Z4248,Z462,Z462⟩,⟨(R u84 Z1209 84),Z4985,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u36 Z2047 36),(R Z5579 u93 93),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6867 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z609,Z4432,Z609,Z609⟩,⟨Z1423,Z5242,Z1423,Z1423⟩,⟨Z2254,Z5750,Z2254,Z2254⟩,⟨Z3422,(R Z7118 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R Z7616 u116 116),(R u65 Z62 65)⟩,⟨Z882,(R Z4790 u107 107),Z882,Z882⟩,⟨Z1757,(R Z5388 u107 107),Z1757,Z1757⟩,⟨(R u57 Z2524 57),Z6142,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4026,Z7812,(R u71 Z328 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4926,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1952,Z5496,Z1952,Z1952⟩,⟨(R u126 Z2818 126),(R Z6738 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z486,Z4286,Z486,Z486⟩,⟨(R u57 Z1239 57),(R (R Z5025 u107 107) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z5612,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),(R Z6891 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 Z679 80),Z4535,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u84 Z1440 84),Z5295,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2292 u100 100) u107 107),Z5786,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3498,(R Z7156 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,(R Z7693 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z904 84),(R Z4818 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5412 u117 117),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2607 u116 116),(R Z6394 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4086 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1121,Z4945,Z1121,Z1121⟩,⟨Z1972,(R Z5532 u93 93),Z1972,Z1972⟩,⟨Z2885,Z6799,Z2885,Z2885⟩⟩,⟨⟨Z531,Z4329,Z531,Z531⟩,⟨(R (R Z1312 u28 28) u58 58),Z5198,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2166,Z5633,Z2166,Z2166⟩,⟨(R u127 Z3257 127),(R Z6957 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4610 u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5319,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2345 u125 125),Z5826,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3572,(R Z7253 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3666,Z7515,(R u1 Z17 1)⟩,⟨(R u80 Z801 80),Z4721,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u80 Z1649 80),(R Z5343 u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u127 Z2430 127),Z5958,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z268,Z3859,(R Z7748 u28 28),Z268⟩,⟨(R u84 Z997 84),Z4854,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u36 Z1837 36),(R Z5439 u117 117),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2659,(R (R Z6562 u28 28) u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z431 65),(R Z4220 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R (R Z4970 u93 93) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),(R Z5564 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6849,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z582,(R Z4400 u93 93),Z582,Z582⟩,⟨Z1379,(R Z5227 u93 93),Z1379,Z1379⟩,⟨Z2242,(R Z5720 u107 107),Z2242,Z2242⟩,⟨Z3375,Z7013,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R Z7589 u28 28),(R u65 Z34 65)⟩,⟨(R u1 Z827 1),Z4771,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,Z5371,Z1712,Z1712⟩,⟨(R u80 Z2487 80),Z6030,(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨(R u7 Z306 7),Z3982,Z7777,(R u7 Z306 7)⟩,⟨Z1023,Z4886,Z1023,Z1023⟩,⟨(R Z1922 u117 117),(R Z5475 u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u36 Z2683 36),Z6686,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z470,Z4256,Z470,Z470⟩,⟨(R u84 Z1219 84),Z4989,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2070,Z5598,Z2070,Z2070⟩,⟨Z3018,Z6874,Z3018,Z3018⟩⟩,⟨⟨Z625,Z4440,Z625,Z625⟩,⟨Z1427,Z5258,Z1427,Z1427⟩,⟨Z2258,(R Z5758 u107 107),Z2258,Z2258⟩,⟨Z3428,(R Z7132 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,Z7636,(R u65 Z66 65)⟩,⟨(R Z886 u20 20),(R Z4795 u117 117),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1761 u100 100),Z5397,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2547 121),Z6206,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4042,Z7823,(R u71 Z332 71)⟩,⟨Z1079,Z4931,Z1079,Z1079⟩,⟨Z1956,(R Z5503 u117 117),Z1956,Z1956⟩,⟨Z2838,Z6744,Z2838,Z2838⟩⟩,⟨⟨Z490,Z4292,Z490,Z490⟩,⟨(R u57 Z1251 57),Z5036,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2117 121),(R Z5617 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6895,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4555 u107 107),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1461,Z5300,Z1461,Z1461⟩,⟨Z2310,(R Z5800 u107 107),Z2310,Z2310⟩,⟨Z3505,(R Z7168 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3823,Z7701,(R u36 Z156 36)⟩,⟨Z908,(R (R Z4822 u93 93) u117 117),Z908,Z908⟩,⟨(R u36 Z1821 36),(R Z5420 u93 93),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2612 u116 116),Z6430,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4102,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1127 u94 94),Z4949,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1976,(R Z5536 u93 93),Z1976,Z1976⟩,⟨(R (R Z2900 u54 54) u64 64),Z6811,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z544 u107 107),Z4347,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1336 u94 94),Z5202,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2177,Z5638,Z2177,Z2177⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6976,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),Z4631,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1574,(R Z5323 u117 117),Z1574,Z1574⟩,⟨(R u126 Z2380 126),Z5838,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3579,(R Z7270 u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R (R Z7529 u28 28) u116 116),(R u65 Z21 65)⟩,⟨(R u80 Z805 80),(R Z4737 u93 93),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u1 Z1666 1),Z5347,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2443 127),Z5982,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z287,Z3863,(R (R Z7752 u28 28) u116 116),Z287⟩,⟨(R u84 Z1002 84),Z4861,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u36 Z1844 36),Z5458,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R Z2663 u116 116),Z6610,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z444,Z4231,Z444,Z444⟩,⟨(R u71 Z1172 71),(R Z4974 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),(R Z5569 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),Z6858,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z587,(R (R Z4408 u93 93) u117 117),Z587,Z587⟩,⟨Z1388,(R (R Z5231 u93 93) u117 117),Z1388,Z1388⟩,⟨Z2246,Z5732,Z2246,Z2246⟩,⟨Z3384,Z7027,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R Z7593 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),Z4778,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1724 36),(R Z5378 u117 117),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u80 Z2495 80),Z6070,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨(R u71 Z319 71),Z4006,(R Z7789 u116 116),(R u71 Z319 71)⟩,⟨Z1044,(R Z4894 u117 117),Z1044,Z1044⟩,⟨Z1928,(R Z5479 u107 107),Z1928,Z1928⟩,⟨(R (R Z2741 u54 54) u61 61),Z6717,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z478,Z4271,Z478,Z478⟩,⟨Z1223,Z5009,Z1223,Z1223⟩,⟨(R Z2078 u100 100),Z5603,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3032 57),(R Z6879 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z647,Z4451,Z647,Z647⟩,⟨Z1432,Z5270,Z1432,Z1432⟩,⟨(R u36 Z2262 36),Z5772,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3443,Z7145,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R Z7648 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z892 84),Z4803,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1765,Z5401,Z1765,Z1765⟩,⟨Z2576,(R Z6286 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z337 7),Z4058,(R Z7828 u116 116),(R u7 Z337 7)⟩,⟨Z1088,Z4935,Z1088,Z1088⟩,⟨Z1961,(R (R Z5512 u93 93) u107 107),Z1961,Z1961⟩,⟨Z2858,Z6757,Z2858,Z2858⟩⟩,⟨⟨Z499,(R Z4300 u117 117),Z499,Z499⟩,⟨(R u121 Z1271 121),Z5044,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2131 u107 107),(R (R Z5621 u107 107) u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6899 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4582,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5305,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5805 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3522,Z7204,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3827,Z7714,(R Z189 u100 100)⟩,⟨Z917,Z4828,Z917,Z917⟩,⟨(R u36 Z1825 36),(R Z5424 u93 93),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2620,(R Z6454 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u1 Z389 1),Z4191,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),Z4955,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R (R Z5542 u93 93) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2914,Z6818,Z2914,Z2914⟩⟩,⟨⟨Z550,(R Z4372 u93 93),Z550,Z550⟩,⟨(R Z1340 u94 94),Z5206,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2186,(R Z5643 u117 117),Z2186,Z2186⟩,⟨Z3325,Z6985,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z785 80),Z4666,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1584,(R Z5329 u93 93),Z1584,Z1584⟩,⟨(R u126 Z2388 126),Z5845,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3613,Z7283,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,Z7557,(R u65 Z26 65)⟩,⟨(R u80 Z809 80),Z4744,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u65 Z1694 65),Z5363,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5998,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z292,Z3875,(R (R Z7757 u28 28) u116 116),Z292⟩,⟨(R u84 Z1010 84),Z4866,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1894,Z5462,Z1894,Z1894⟩,⟨Z2668,Z6634,Z2668,Z2668⟩⟩,⟨⟨Z455,(R Z4239 u117 117),Z455,Z455⟩,⟨Z1197,Z4980,Z1197,Z1197⟩,⟨(R u36 Z2041 36),(R Z5574 u93 93),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2961 121),Z6863,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 Z591 80),(R Z4416 u93 93),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1392,Z5237,Z1392,Z1392⟩,⟨(R u36 Z2250 36),Z5740,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3390,Z7084,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z7607,(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R Z4785 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,(R Z5384 u107 107),Z1744,Z1744⟩,⟨(R u57 Z2509 57),Z6114,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4016 u107 107),(R Z7801 u116 116),(R u71 Z324 71)⟩,⟨(R Z1070 u93 93),Z4921,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5491,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z6727,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z482,(R Z4277 u107 107),Z482,Z482⟩,⟨(R u84 Z1227 84),Z5015,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2082 u100 100),(R Z5608 u107 107),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z3046 121),Z6887,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,(R Z4456 u117 117),Z652,Z652⟩,⟨Z1436,(R Z5283 u107 107),Z1436,Z1436⟩,⟨Z2287,(R Z5779 u117 117),Z2287,Z2287⟩,⟨Z3449,(R Z7150 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,(R Z7676 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,(R Z4813 u93 93),Z899,Z899⟩,⟨Z1803,Z5406,Z1803,Z1803⟩,⟨(R (R Z2586 u54 54) u58 58),Z6370,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4068 u93 93),Z7845,(R u7 Z344 7)⟩,⟨Z1106,Z4941,Z1106,Z1106⟩,⟨Z1966,(R Z5516 u93 93),Z1966,Z1966⟩,⟨(R u127 Z2869 127),Z6772,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z515,Z4307,Z515,Z515⟩,⟨Z1288,Z5193,Z1288,Z1288⟩,⟨(R (R Z2159 u46 46) u58 58),Z5626,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6906,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4598 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5314,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2334,(R Z5814 u107 107),Z2334,Z2334⟩,⟨Z3547,Z7244,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3831,Z7729,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z942 u20 20),Z4832,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1829 36),(R Z5428 u93 93),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2635,(R Z6486 u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z415 65),(R Z4200 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z4960,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R (R Z5547 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2928 u128 128),Z6835,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4383 u93 93),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1364 u28 28),(R Z5213 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2196,(R Z5648 u117 117),Z2196,Z2196⟩,⟨Z3339,(R Z6994 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z791 80),Z4675,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u127 Z1589 127),(R Z5333 u93 93),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2394 126),Z5855,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3647,(R Z7355 u28 28),Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33617 ok33617)
