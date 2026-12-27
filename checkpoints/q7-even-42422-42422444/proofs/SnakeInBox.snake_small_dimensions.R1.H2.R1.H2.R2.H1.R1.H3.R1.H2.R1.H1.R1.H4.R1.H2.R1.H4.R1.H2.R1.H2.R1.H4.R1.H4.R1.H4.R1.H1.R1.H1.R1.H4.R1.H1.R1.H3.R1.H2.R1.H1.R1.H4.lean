import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s31532 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 7822230218754297856024) (lf 286739) (lf 286739)) (node (lf 130304007577741) (lf 7527136372163099492404) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287332425) (lf 1035947767908483144) (lf 53332287332425) (lf 53332287332425)) (node (lf 1148555360443547838) (lf 891820487486259268) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12013707411) (lf 7527046286976412385308) (lf 12013707411) (lf 12013707411)) (node (lf 1499317) (lf 918834384642457654) (lf 1499317) (lf 1499317)) (node (lf 6510338137) (lf 8855473103149164445786) (lf 6510338137) (lf 6510338137)) (node (lf 3359079) (lf 8560262135479863541828) (lf 3359079) (lf 3359079))) (node (node (lf 14563877001) (lf 8855355975473992138780) (lf 14563877001) (lf 14563877001)) (node (lf 15235375299) (lf 1008911876090232890) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266164902) (lf 1130507970007253012) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 954857688331354156)) (node (node (lf 12013887651) (lf 8412580083304722071596) (lf 12013887651) (lf 12013887651)) (node (lf 13893198023) (lf 1080969471201968192) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 1130534363252768862) (lf 974899) (lf 974899)) (lf 116557561364552))) (node (node (node (lf 1597603) (lf 954846689523875864) (lf 1597603) (lf 1597603)) (node (lf 16040583343) (lf 98963160629300) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930389) (lf 126450951569480) (lf 136904298930389) (lf 136904298930389)) (node (lf 3490073) (lf 882786900220870676) (lf 3490073) (lf 3490073))) (node (node (lf 99516339626131) (lf 9371756723147742019612) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228341787) (lf 8486367065097252634678) (lf 4228341787) (lf 4228341787)) (node (lf 15369789635) (lf 1080989262411546724) (lf 15369789635) (lf 15369789635)) (lf 3424627)) (node (node (lf 156132597514260) (lf 1026906484061798428) (lf 156132597514260) (lf 156132597514260)) (node (lf 1026937276964839618) (lf 139646433034298) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175145191) (lf 1130531060154433562) (lf 16175145191) (lf 16175145191)) (lf 981883684142137396)) (node (node (lf 15369412773) (lf 8265060173910305767468) (lf 15369412773) (lf 15369412773)) (node (lf 1745107) (lf 9150539929242110165056) (lf 1745107) (lf 1745107)) (node (lf 2056371) (lf 96766956470292) (lf 2056371) (lf 2056371)) (lf 1117009265149542484))) (node (node (node (lf 1122439) (lf 1008889885857742872) (lf 1122439) (lf 1122439)) (node (lf 3959873587) (lf 954862084163272756) (lf 3959873587) (lf 3959873587)) (node (lf 15101305051) (lf 8412724216084984234060) (lf 15101305051) (lf 15101305051)) (node (lf 3522871) (lf 7969876226739257507860) (lf 3522871) (lf 3522871))) (node (node (lf 7822230218758660702340) (lf 1008892084880883740) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 69823350956091) (lf 918834386655871030) (lf 69823350956091) (lf 69823350956091)) (node (lf 125909316706469) (lf 137998642511892) (lf 125909316706469) (lf 125909316706469)) (lf 3408255)) (node (node (lf 14966595743) (lf 810742495758942252) (lf 14966595743) (lf 14966595743)) (node (lf 57729259987013) (lf 1026940568519524410) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906480301) (lf 1130496976098770982) (lf 15906480301) (lf 15906480301)) (lf 1035927979182309430)) (node (node (lf 15503581351) (lf 1035922479409578028) (lf 15503581351) (lf 15503581351)) (node (lf 1531270608053633044) (lf 1026926275271098432) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114800375) (lf 91270203637798) (lf 17114800375) (lf 17114800375)) (lf 1144040758518464614))) (node (node (node (lf 918828892453707914) (lf 9150539907251877609496) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1499191) (lf 8486529193584326639668) (lf 1499191) (lf 1499191)) (node (lf 123710025195727) (lf 8855464092651374805076) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359067) (lf 8781541985277836836906) (lf 3359067) (lf 3359067))) (node (node (lf 153937533673492) (lf 9371810766343270563868) (lf 153937533673492) (lf 153937533673492)) (node (lf 12953575585) (lf 8486529194683838267446) (lf 12953575585) (lf 12953575585)) (node (lf 108203214782563847118798918) (lf 134704671031384) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 1008889888743620632)) (node (node (lf 123708011454621) (lf 864785690750566444) (lf 123708011454621) (lf 123708011454621)) (node (lf 981896882577490058) (lf 1080990361923141690) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1144046262788341934) (lf 138004279984232) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 9329000506)) (node (node (lf 1908913) (lf 8855256909476329340980) (lf 1908913) (lf 1908913)) (node (lf 14564352151) (lf 1026932871938015304) (lf 14564352151) (lf 14564352151)) (node (lf 2089211) (lf 1044926382142717990) (lf 2089211) (lf 2089211)) (lf 9150287705672744402968)))) (node (node (node (node (lf 1204357) (lf 810731502924365848) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907596) (lf 8412580087702768582708) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972287513) (lf 1144034160575987784) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195139) (lf 1044942874817134660) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 810733698726395932) (lf 12013756563) (lf 12013756563)) (node (lf 1499289) (lf 1026920777309962294) (lf 1499289) (lf 1499289)) (node (lf 123710025179297) (lf 8486529217773582450784) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359083) (lf 8781695136252470034526) (lf 3359083) (lf 3359083))) (node (node (lf 1270064574820999186) (lf 8486457122796149047324) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 46734412161093) (lf 1080969471201902650) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 137999447932950) (lf 66527500755045) (lf 66527500755045)) (lf 1035922481624170540)) (node (node (lf 55528894341157) (lf 9150449846254446313516) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040714439) (lf 8043699256020504772672) (lf 16040714439) (lf 16040714439)) (node (lf 1666396739890462770) (lf 84671791693850) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 125353654517832))) (node (node (node (lf 4630683653) (lf 1080947480969297944) (lf 4630683653) (lf 4630683653)) (node (lf 132503030849709) (lf 7822338320538517733428) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909840411) (lf 131948912394312) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178789) (lf 107762878087236) (lf 3178789) (lf 3178789))) (node (node (lf 99516339658901) (lf 7822239228152575868956) (lf 99516339658901) (lf 99516339658901)) (node (lf 532539) (lf 9371810780636921724982) (lf 532539) (lf 532539)) (node (lf 1035953273856082082) (lf 9372026978707803340900) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375481)) (node (node (lf 86322065875085) (lf 1035913683316555804) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172895966150788) (lf 1035940071326974010) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712016101) (lf 16845766816) (lf 16712016101) (lf 16712016101)) (lf 98965107064884)) (node (node (lf 125905692565637) (lf 9150503889449974857772) (lf 125905692565637) (lf 125905692565637)) (node (lf 1794259) (lf 8486484164185122619456) (lf 1794259) (lf 1794259)) (node (lf 9224480056518695862450) (lf 972858892500008980) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1026943869671735392))) (node (node (node (lf 83572078723204) (lf 1080947480969412632) (lf 83572078723204) (lf 83572078723204)) (node (lf 12282388643) (lf 8412697181293080428596) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 8855464088253328293964) (lf 15101305045) (lf 15101305045)) (node (lf 3211591) (lf 972881983854805054) (lf 3211591) (lf 3211591))) (node (node (lf 152833727062034) (lf 1080949679992553500) (lf 152833727062034) (lf 152833727062034)) (node (lf 140200686117039) (lf 954863183674900534) (lf 140200686117039) (lf 140200686117039)) (node (lf 9003074085041039229124) (lf 16845635720) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 702645114081869848)) (node (node (lf 12819095703) (lf 8264952087519248678956) (lf 12819095703) (lf 12819095703)) (node (lf 5973286981) (lf 1144034160575987770) (lf 5973286981) (lf 5973286981)) (node (lf 69826572574827) (lf 1130525563401519142) (lf 69826572574827) (lf 69826572574827)) (lf 1116992772475125814)) (node (node (lf 1368229) (lf 1116987273641803820) (lf 1368229) (lf 1368229)) (node (lf 117112149942421) (lf 1035933474525855808) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089207) (lf 108862389682246) (lf 2089207) (lf 2089207)) (lf 6346382606463792283672))) (node (node (node (lf 1302663) (lf 9150593950447406153752) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578646) (lf 9371972909123995729972) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17114603743) (lf 8855473099850629562452) (lf 17114603743) (lf 17114603743)) (node (lf 3211615) (lf 1044939578966605886) (lf 3211615) (lf 3211615))) (node (node (lf 88520954929289) (lf 1008892084880998428) (lf 88520954929289) (lf 88520954929289)) (node (lf 1597507) (lf 1035927976967716918) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 138004279656552) (lf 131407277777095) (lf 131407277777095)) (lf 864776899690758172)) (node (node (lf 1008911880453079196) (lf 981879282807029804) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 182524098199620) (lf 136347495776314) (lf 182524098199620) (lf 182524098199620)) (node (lf 1974385) (lf 1103500669115629636) (lf 1974385) (lf 1974385)) (lf 139647305891898)) (node (node (lf 1400875) (lf 98960878813236) (lf 1400875) (lf 1400875)) (node (lf 16577667271) (lf 1117004865827602504) (lf 16577667271) (lf 16577667271)) (node (lf 2007277) (lf 891806193835098154) (lf 2007277) (lf 2007277)) (lf 7084324427007554584600)))) (node (node (node (node (lf 1204359) (lf 819738698957897752) (lf 1204359) (lf 1204359)) (node (lf 11879702695) (lf 9150449850652492824628) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769369) (lf 1080987063388209224) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 1044943974328762438) (lf 3514795) (lf 3514795))) (node (node (lf 29139004497941) (lf 7822230220953321111580) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482905) (lf 1116992771199549494) (lf 1482905) (lf 1482905)) (node (lf 123709958095008) (lf 9371972933313251541088) (lf 123709958095008) (lf 123709958095008)) (lf 3244399)) (node (node (lf 120407194837147) (lf 8412697168098940895260) (lf 120407194837147) (lf 120407194837147)) (node (lf 55530505150469) (lf 116553870278714) (lf 55530505150469) (lf 55530505150469)) (node (lf 66527500755017) (lf 1130525562327777302) (lf 66527500755017) (lf 66527500755017)) (lf 1144008872681259052)) (node (node (lf 15369281699) (lf 981879282807144492) (lf 15369281699) (lf 15369281699)) (node (lf 7584096333) (lf 8855355995265201438784) (lf 7584096333) (lf 7584096333)) (node (lf 2007251) (lf 11812307080) (lf 2007251) (lf 2007251)) (lf 131950724382792))) (node (node (node (lf 13221568645) (lf 7822284261949826400280) (lf 13221568645) (lf 13221568645)) (node (lf 12953460909) (lf 8486421107193269551156) (lf 12953460909) (lf 12953460909)) (node (lf 1558295504352788506) (lf 1144046255204073544) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 127554087387240) (lf 3260711) (lf 3260711))) (node (node (lf 117110136316053) (lf 8855256896282189807644) (lf 117110136316053) (lf 117110136316053)) (node (lf 532533) (lf 1008906378532159542) (lf 532533) (lf 532533)) (node (lf 1603338648727339076) (lf 9150666050922397696102) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3473785)) (node (node (lf 720662262378037388) (lf 1080949679992946716) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1468229558448218178) (lf 1144026463994478650) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1630363545429098570) (lf 134704671227992) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 100064886734902)) (node (node (lf 161631833481250) (lf 9150539918246993887276) (lf 161631833481250) (lf 161631833481250)) (node (lf 14698569875) (lf 9371927879724791709760) (lf 14698569875) (lf 14698569875)) (node (lf 2007221) (lf 87970997665814) (lf 2007221) (lf 2007221)) (lf 1144037459715145824))) (node (node (node (lf 1663115) (lf 8265060162915189489688) (lf 1663115) (lf 1663115)) (node (lf 3557187621) (lf 9150566944242804670516) (lf 3557187621) (lf 3557187621)) (node (lf 14832803997) (lf 9371981929517390020684) (lf 14832803997) (lf 14832803997)) (node (lf 3195211) (lf 7969876235535350530084) (lf 3195211) (lf 3195211))) (node (node (lf 12282175639) (lf 7527136358968959959068) (lf 12282175639) (lf 12282175639)) (node (lf 864796144030826654) (lf 8486484158687564480566) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9003074085041038983332) (lf 138000118906922) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 819738704125280280)) (node (node (lf 88521357631641) (lf 8855247897879028072492) (lf 88521357631641) (lf 88521357631641)) (node (lf 58829979623499) (lf 1117015860944044090) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203907735783) (lf 1130507971483648042) (lf 140203907735783) (lf 140203907735783)) (lf 9060286522)) (node (node (lf 1368201) (lf 7084369478396991160372) (lf 1368201) (lf 1368201)) (node (lf 121510330671253) (lf 1080969471202246720) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023607) (lf 891802895300214820) (lf 2023607) (lf 2023607)) (lf 7084252369413516525592))) (node (node (node (lf 1695903) (lf 9371972893730832941080) (lf 1695903) (lf 1695903)) (node (lf 12819292327) (lf 9371981916323250487348) (lf 12819292327) (lf 12819292327)) (node (lf 14967070927) (lf 9150666041026793046100) (lf 14967070927) (lf 14967070927)) (node (lf 3440993) (lf 7305793463174249873470) (lf 3440993) (lf 3440993))) (node (node (lf 88520954912905) (lf 1080949679992668188) (lf 88520954912905) (lf 88520954912905)) (node (lf 13356277955) (lf 1116992771199942710) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 137999045197850) (lf 131407143526567) (lf 131407143526567)) (lf 1026906486276390940)) (node (node (lf 2885984291) (lf 94565114003500) (lf 2885984291) (lf 2885984291)) (node (lf 121509793800333) (lf 1144050653250650170) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192074417) (lf 1130531063107223622) (lf 132507192074417) (lf 132507192074417)) (lf 1026926277485690944)) (node (node (lf 95669055742090) (lf 1008905279020417076) (lf 95669055742090) (lf 95669055742090)) (node (lf 14966907031) (lf 1026937269984591944) (lf 14966907031) (lf 14966907031)) (node (lf 2089087) (lf 108863463424070) (lf 2089087) (lf 2089087)) (lf 8855211858086892765208)))) (node (node (node (node (lf 1335435) (lf 8264961083723387158552) (lf 1335435) (lf 1335435)) (node (lf 12819226795) (lf 981883680853655604) (lf 12819226795) (lf 12819226795)) (node (lf 14564368537) (lf 125351439925320) (lf 14564368537) (lf 14564368537)) (node (lf 3211543) (lf 1044953869933412440) (lf 3211543) (lf 3211543))) (node (node (lf 83418980732527781374738436) (lf 8486313007608072929308) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711688345) (lf 7822284278442500816950) (lf 16711688345) (lf 16711688345)) (node (lf 6913040483) (lf 1035953265735155812) (lf 6913040483) (lf 6913040483)) (lf 3457393)) (node (node (lf 981870491076804746) (lf 8486511165991677591580) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377247941) (lf 126450682888250) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 138000521707546) (lf 66528037642313) (lf 66528037642313)) (lf 98965106786356)) (node (node (lf 12148121765) (lf 94565114118188) (lf 12148121765) (lf 12148121765)) (node (lf 925769) (lf 8412670166292385923136) (lf 925769) (lf 925769)) (node (lf 2023635) (lf 111060070760522) (lf 2023635) (lf 2023635)) (lf 1080976069815566412))) (node (node (node (lf 11074183301) (lf 9150449835259330035736) (lf 11074183301) (lf 11074183301)) (node (lf 1080969475564880044) (lf 9371864822732938641460) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9224371956933029675162) (lf 954875278302806092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391797) (lf 1071984264059142248) (lf 3391797) (lf 3391797))) (node (node (lf 117110136283269) (lf 85766739279900) (lf 117110136283269) (lf 117110136283269)) (node (lf 434205) (lf 1080963973643829302) (lf 434205) (lf 434205)) (node (lf 130307766132963) (lf 1144050653250650218) (lf 130307766132963) (lf 130307766132963)) (lf 3219847)) (node (node (lf 990879889489035404) (lf 9372062967922403770396) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15503843527) (lf 1080980466318344250) (lf 15503843527) (lf 15503843527)) (node (lf 16175177933) (lf 1130496975964553252) (lf 16175177933) (lf 16175177933)) (lf 954863185621057590)) (node (node (lf 11745419427) (lf 8486529189186280128556) (lf 11745419427) (lf 11745419427)) (node (lf 46734814781461) (lf 8855446067257749012544) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 882790198487318554) (lf 8121147447) (lf 8121147447)) (lf 1117018061242564708))) (node (node (node (lf 112711552966797) (lf 8412670144302153367576) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170901) (lf 1008905279691817012) (lf 12148170901) (lf 12148170901)) (node (lf 192420978090074) (lf 8412724220483030745172) (lf 192420978090074) (lf 192420978090074)) (node (lf 3391829) (lf 8781559997477323096102) (lf 3391829) (lf 3391829))) (node (node (lf 6715326495144419672198) (lf 8486367050803601473564) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9371810785588483047582) (lf 8412724203990356328502) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 61029942616103) (lf 138001863737412) (lf 61029942616103) (lf 61029942616103)) (lf 83572212432920)) (node (node (lf 123705863954585) (lf 7084369473998944649260) (lf 123705863954585) (lf 123705863954585)) (node (lf 120410416439491) (lf 1080989262411497530) (lf 120410416439491) (lf 120410416439491)) (node (lf 140203907735727) (lf 1130534359763107882) (lf 140203907735727) (lf 140203907735727)) (lf 119856096297018)) (node (node (lf 1351817) (lf 8264961099116549947444) (lf 1351817) (lf 1351817)) (node (lf 9003002017000365523092) (lf 9372026958916594040896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161176) (lf 891803994811842598) (lf 206716307161176) (lf 206716307161176)) (lf 8412417942723020161048))) (node (node (node (lf 1812127763) (lf 6715389547731715719196) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 9150666023434607001652) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114587343) (lf 8486511200076538052698) (lf 17114587343) (lf 17114587343)) (node (lf 3391845) (lf 8560262132181328658494) (lf 3391845) (lf 3391845))) (node (node (lf 14563877013) (lf 8043699236229295472668) (lf 14563877013) (lf 14563877013)) (node (lf 13624729795) (lf 105557948629050) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 138001461116990) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 819749699509993516)) (node (node (lf 15235063971) (lf 864785691287486508) (lf 15235063971) (lf 15235063971)) (node (lf 1062962225558880396) (lf 1008911876090298432) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507124957360) (lf 1130534361910591562) (lf 132507124957360) (lf 132507124957360)) (lf 1080969473014235200)) (node (node (lf 3020251173) (lf 1080962874132086836) (lf 3020251173) (lf 3020251173)) (node (lf 1108004269683425430) (lf 1117009263874179144) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1720444884563509310) (lf 909831587460890686) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 810731499703140376))))) (node (node (node (node (node (lf 1161964990027153412) (lf 8264952076524132401176) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 130303739076749) (lf 7822284277342989189172) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769429) (lf 119853881704520) (lf 66526963769429) (lf 66526963769429)) (node (lf 1148555359906676926) (lf 909834885995774020) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14161191059) (lf 8855211860285916020764) (lf 14161191059) (lf 14161191059)) (node (lf 1581239) (lf 954863182198292534) (lf 1581239) (lf 1581239)) (node (lf 193520556818520) (lf 9371981937213971415130) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408231) (lf 8781623064364780814404) (lf 3408231) (lf 3408231))) (node (node (lf 7969714099905612644488) (lf 9150503880653881835548) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8338874188302428700867) (lf 1026926274868150330) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 1130522263658627092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 981879286095626284)) (node (node (lf 15235113123) (lf 8486367059599694495788) (lf 15235113123) (lf 15235113123)) (node (lf 14966972619) (lf 1116998268757803072) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 1130534363923857512) (lf 811091) (lf 811091)) (lf 119856096297032))) (node (node (node (lf 7158066364012550996100) (lf 1008889885857628184) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959783715651750) (lf 1080962874132201524) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709622493337) (lf 1080990361923141704) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195163) (lf 909808497985142804) (lf 3195163) (lf 3195163))) (node (node (lf 117108525670547) (lf 819740897981153308) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840795) (lf 864791191127326774) (lf 3959840795) (lf 3959840795)) (node (lf 15369789603) (lf 1117018059967381604) (lf 15369789603) (lf 15369789603)) (lf 3473779)) (node (node (lf 88521223397525) (lf 8855464061865049227292) (lf 88521223397525) (lf 88521223397525)) (node (lf 954875284410613892) (lf 954875276826345530) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16712016103) (lf 1130534358689366042) (lf 16712016103) (lf 16712016103)) (lf 1008905281637974068)) (node (node (lf 15369281669) (lf 8412634126500250615852) (lf 15369281669) (lf 15369281669)) (node (lf 14698586323) (lf 9371900858127027437632) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 882786899952435220) (lf 1859795) (lf 1859795)) (lf 1144030862645379156))) (node (node (node (lf 1237127) (lf 1026904284635660312) (lf 1237127) (lf 1237127)) (node (lf 12282405043) (lf 8855392017465150701620) (lf 12282405043) (lf 12282405043)) (node (lf 14832853205) (lf 8486511192379956658252) (lf 14832853205) (lf 14832853205)) (node (lf 3391803) (lf 8560172037099036901396) (lf 3391803) (lf 3391803))) (node (node (lf 7822230220957683957892) (lf 1026906483658801180) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 69823350956087) (lf 8855355989767643299894) (lf 69823350956087) (lf 69823350956087)) (node (lf 130307766132933) (lf 137998776729622) (lf 130307766132933) (lf 130307766132933)) (lf 3441023)) (node (node (lf 10671579287) (lf 7527082324569524437036) (lf 10671579287) (lf 10671579287)) (node (lf 5973286983) (lf 119853881704506) (lf 5973286983) (lf 5973286983)) (node (lf 1080994217999302828) (lf 138000521805862) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 100064887128118)) (node (node (lf 15503646887) (lf 8855473077860397006892) (lf 15503646887) (lf 15503646887)) (node (lf 1531272257522401300) (lf 8855464081656258527296) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130791) (lf 11812470920) (lf 16712130791) (lf 16712130791)) (lf 136348770959466))) (node (node (node (lf 1302667) (lf 9371900836136794882072) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 1026919678201331764) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862875) (lf 9150611997831264501844) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391835) (lf 8560262121186212380714) (lf 3391835) (lf 3391835))) (node (node (lf 88520954929301) (lf 918820090991411228) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115691323553) (lf 1026920777712959542) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214782563847118798886) (lf 138003205914712) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 774704907143184412)) (node (node (lf 123708011454617) (lf 94562832302124) (lf 123708011454617) (lf 123708011454617)) (node (lf 981897982089117834) (lf 1117019159478976570) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1080995317645164718) (lf 138004682637422) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 131950455947322)) (node (node (lf 15637815433) (lf 9150404814656219037748) (lf 15637815433) (lf 15637815433)) (node (lf 14967054535) (lf 1035940071326974024) (lf 14967054535) (lf 14967054535)) (node (lf 2056411) (lf 1071947979906990118) (lf 2056411) (lf 2056411)) (lf 9371648634557661675544)))) (node (node (node (node (lf 1335429) (lf 8855247886883911794712) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 8486367063997741006900) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426865689) (lf 1026943867054456904) (lf 66526426865689) (lf 66526426865689)) (node (lf 3252619) (lf 1071964472581406788) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 7084360458003596869660) (lf 14161240211) (lf 14161240211)) (node (lf 2039991) (lf 1035927976698921014) (lf 2039991) (lf 2039991)) (node (lf 123709890961569) (lf 1026943867457142880) (lf 123709890961569) (lf 123709890961569)) (lf 3391851)) (node (node (lf 1270064576834273307) (lf 8855392004271011168284) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 55530505183301) (lf 1116998268757737530) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 1130496975025029142) (lf 57731273498697) (lf 57731273498697)) (lf 94567328989228)) (node (node (lf 10773132750418740527108) (lf 9371810775139363586092) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16040845519) (lf 8265060184905422045248) (lf 16040845519) (lf 16040845519)) (node (lf 2023669) (lf 10738565256) (lf 2023669) (lf 2023669)) (lf 126452897726536))) (node (node (node (lf 4630814725) (lf 1116976278525132824) (lf 4630814725) (lf 4630814725)) (node (lf 12953460911) (lf 8043699249423435006004) (lf 12953460911) (lf 12953460911)) (node (lf 1558297154224275530) (lf 136347495776328) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227941) (lf 108862389715014) (lf 3227941) (lf 3227941))) (node (node (lf 117108525703317) (lf 8412535038512355262492) (lf 117108525703317) (lf 117108525703317)) (node (lf 483381) (lf 918834384642572342) (lf 483381) (lf 483381)) (node (lf 1876069) (lf 9372063007504822370404) (lf 1876069) (lf 1876069)) (lf 3408249)) (node (node (lf 88521223348365) (lf 8855473069064303984668) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276964839556) (lf 112157300195386) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16712081641) (lf 138001461280830) (lf 16712081641) (lf 16712081641)) (lf 98965375500340)) (node (node (lf 125906229436549) (lf 9371864818334892130348) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 981890278997311552) (lf 1728707) (lf 1728707)) (node (lf 2040053) (lf 999880490264281108) (lf 2040053) (lf 2040053)) (lf 1035951068658057312))) (node (node (node (lf 1155211) (lf 1116976278525247512) (lf 1155211) (lf 1155211)) (node (lf 12282388627) (lf 8486484157588052852788) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 9150611993433217990732) (lf 15101305037) (lf 15101305037)) (node (lf 3227975) (lf 1044953871544025176) (lf 3227975) (lf 3227975))) (node (node (lf 152835740327954) (lf 1116978477548388380) (lf 152835740327954) (lf 152835740327954)) (node (lf 140200686117023) (lf 8855392018564662329398) (lf 140200686117023) (lf 140200686117023)) (node (lf 9003074085041039229092) (lf 137999716253732) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 774702708119928856)) (node (node (lf 14966579351) (lf 8412526040109193527340) (lf 14966579351) (lf 14966579351)) (node (lf 7047028805) (lf 1026943867054456890) (lf 7047028805) (lf 7047028805)) (node (lf 69826572574823) (lf 1130531060959739942) (lf 69826572574823) (lf 69826572574823)) (lf 1144014369970962486)) (node (node (lf 11208532105) (lf 1144008871808679980) (lf 11208532105) (lf 11208532105)) (node (lf 121510599237829) (lf 8855473088855513284672) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783927) (lf 118757994332248) (lf 17114783927) (lf 17114783927)) (lf 6641530511643681980440))) (node (node (node (lf 1433735) (lf 9371954879332323426328) (lf 1433735) (lf 1433735)) (node (lf 12819292339) (lf 1035926877456089140) (lf 12819292339) (lf 12819292339)) (node (lf 15101321375) (lf 9371981933915436531796) (lf 15101321375) (lf 15101321375)) (node (lf 3244383) (lf 972885283463430212) (lf 3244383) (lf 3244383))) (node (node (lf 10805780631) (lf 1026906483658915868) (lf 10805780631) (lf 10805780631)) (node (lf 5033730115) (lf 8855473083357955145782) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777063) (lf 134706147426414) (lf 131407277777063) (lf 131407277777063)) (lf 85771235688476)) (node (node (lf 1008911880453079192) (lf 1008900880973905964) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 130305886871749) (lf 139646433312826) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211049) (lf 1103503967650562116) (lf 7584211049) (lf 7584211049)) (lf 105562176553024)) (node (node (lf 58827831877675) (lf 918833285130829876) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564253847) (lf 1144026463994478664) (lf 14564253847) (lf 14564253847)) (node (lf 2007261) (lf 1044928581165973546) (lf 2007261) (lf 2007261)) (lf 774702703623634968)))) (node (node (node (node (lf 1335431) (lf 7084369463003828371480) (lf 1335431) (lf 1335431)) (node (lf 12819243183) (lf 9371810779537410097204) (lf 12819243183) (lf 12819243183)) (node (lf 66526426767385) (lf 1117015860944044104) (lf 66526426767385) (lf 66526426767385)) (node (lf 3547567) (lf 1071965572093034566) (lf 3547567) (lf 3547567))) (node (node (lf 46731190542357) (lf 8043591149838238384156) (lf 46731190542357) (lf 46731190542357)) (node (lf 2039989) (lf 1144014369366425654) (lf 2039989) (lf 2039989)) (node (lf 123709958062240) (lf 1117015860944126048) (lf 123709958062240) (lf 123709958062240)) (lf 3285391)) (node (node (lf 120407060603027) (lf 8855419025868775440412) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747289283) (lf 119852807815226) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642341) (lf 1130534358420930582) (lf 66528037642341) (lf 66528037642341)) (lf 819754097556504628)) (node (node (lf 99517413499043) (lf 1008900880974020652) (lf 99517413499043) (lf 99517413499043)) (node (lf 794701) (lf 9150503900445091135552) (lf 794701) (lf 794701)) (node (lf 2007219) (lf 104463000993854) (lf 2007219) (lf 2007219)) (lf 136348502523976))) (node (node (node (lf 10000375941) (lf 8265006119719660945432) (lf 10000375941) (lf 10000375941)) (node (lf 16174686381) (lf 918833287144243252) (lf 16174686381) (lf 16174686381)) (node (lf 122610245066955) (lf 1144050653250650184) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309863) (lf 882795696313892900) (lf 3309863) (lf 3309863))) (node (node (lf 99516339626117) (lf 9150404801462079504412) (lf 99516339626117) (lf 99516339626117)) (node (lf 532525) (lf 1026920777310076982) (lf 532525) (lf 532525)) (node (lf 1603338648727339044) (lf 9372063008604333998182) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3506553)) (node (node (lf 990879889489084564) (lf 1116978477548781596) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 179227241013314) (lf 1008922871206674490) (lf 179227241013314) (lf 179227241013314)) (node (lf 1630363545429098538) (lf 134705073881182) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 864791193341919286)) (node (node (lf 161635054706722) (lf 9371900847131911159852) (lf 161635054706722) (lf 161635054706722)) (node (lf 1744981) (lf 8412724209487914467392) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 891795198718820374) (lf 2023543) (lf 2023543)) (lf 1035953267949748324))) (node (node (node (lf 95118293049477) (lf 8412634115505134338072) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557072917) (lf 9371927873127721943092) (lf 3557072917) (lf 3557072917)) (node (lf 14832738461) (lf 1080976068272013388) (lf 14832738461) (lf 14832738461)) (node (lf 3342667) (lf 8560262117887677497380) (lf 3342667) (lf 3342667))) (node (node (lf 10671546515) (lf 7822284264148849655836) (lf 10671546515) (lf 10671546515)) (node (lf 1144019871287656622) (lf 981884781439172662) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1892455) (lf 16443113608) (lf 1892455) (lf 1892455)) (lf 83572212318232)) (node (node (lf 106113677910173) (lf 9150395803058917769260) (lf 106113677910173) (lf 106113677910173)) (node (lf 1486237360156401730) (lf 1144037459110920250) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 132507192058063) (lf 1130512369530224682) (lf 132507192058063) (lf 132507192058063)) (lf 9328721978)) (node (node (lf 1908903) (lf 819754093060210740) (lf 1908903) (lf 1908903)) (node (lf 9003002018649834406084) (lf 1116998268758081600) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 765703205245239334) (lf 2039929) (lf 2039929)) (lf 702645109585575960))) (node (node (node (lf 1695919) (lf 8855473066865280729112) (lf 1695919) (lf 1695919)) (node (lf 12819292311) (lf 1080962874132480052) (lf 12819292311) (lf 12819292311)) (node (lf 17114587355) (lf 9372026969911710318676) (lf 17114587355) (lf 17114587355)) (node (lf 3490145) (lf 8560172060188781084734) (lf 3490145) (lf 3490145))) (node (node (lf 10805780629) (lf 1116978477548503068) (lf 10805780629) (lf 10805780629)) (node (lf 13624713411) (lf 1144014369366818870) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 138000118939690) (lf 127008828350631) (lf 127008828350631)) (lf 1080949681804935196)) (node (node (lf 2886000675) (lf 1080958476085575724) (lf 2886000675) (lf 2886000675)) (node (lf 130305886822541) (lf 918839882200711232) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507124990184) (lf 1103512763877933126) (lf 132507124990184) (lf 132507124990184)) (lf 1035933476740448320)) (node (node (lf 94569476931722) (lf 1026919677798334516) (lf 94569476931722) (lf 94569476931722)) (node (lf 1108007568621060294) (lf 1035944469373550664) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 69826438225983) (lf 118759068074072) (lf 69826438225983) (lf 69826438225983)) (lf 9150359763266782461976)))) (node (node (node (node (lf 1597579) (lf 9371765728147973521432) (lf 1597579) (lf 1597579)) (node (lf 16040452267) (lf 1008905279020531764) (lf 16040452267) (lf 16040452267)) (node (lf 16711950553) (lf 1080989262411497544) (lf 16711950553) (lf 16711950553)) (node (lf 3277079) (lf 1044957168468295774) (lf 3277079) (lf 3277079))) (node (node (lf 86321931657363) (lf 810733701947621404) (lf 86321931657363) (lf 86321931657363)) (node (lf 2039961) (lf 8043645207327418089526) (lf 2039961) (lf 2039961)) (node (lf 7181475939) (lf 8855473108646722584676) (lf 7181475939) (lf 7181475939)) (lf 3482023)) (node (node (lf 981871590588432522) (lf 1008892085552283676) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289221) (lf 7114129466) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789404901) (lf 1130507970409906202) (lf 132506789404901) (lf 132506789404901)) (lf 98965375221812)) (node (node (lf 11611185285) (lf 1080958476085690412) (lf 11611185285) (lf 11611185285)) (node (lf 1728595) (lf 8486457142587358347328) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 127552745177192) (lf 2023603) (lf 2023603)) (lf 1117004867103031372))) (node (node (node (lf 13221666949) (lf 9371810764144247308312) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 8265096207105371308084) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 9150539935839179931724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473717) (lf 720660612706942996) (lf 3473717) (lf 3473717))) (node (node (lf 6641530511650192507012) (lf 918820090991296540) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 368669) (lf 1116992771199664182) (lf 368669) (lf 368669)) (node (lf 128108474425541) (lf 9372063014101892137072) (lf 128108474425541) (lf 128108474425541)) (lf 3416479)) (node (node (lf 10805829787) (lf 6715425585324827770924) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177349128326) (lf 1117009263874179130) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177901) (lf 138000521789476) (lf 16175177901) (lf 16175177901)) (lf 981884783385329718)) (node (node (lf 12282290339) (lf 1026915280154820652) (lf 12282290339) (lf 12282290339)) (node (lf 48933972254741) (lf 9150593972437638709312) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 891797397742075930) (lf 8523800679) (lf 8523800679)) (lf 126453166194790))) (node (node (node (lf 774704907278172292) (lf 8486457120597125791768) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 99517816152213) (lf 8855446060660679245876) (lf 99517816152213) (lf 99517816152213)) (node (lf 192422991364191) (lf 1008922871877861460) (lf 192422991364191) (lf 192422991364191)) (node (lf 3424597) (lf 8560145027595900534826) (lf 3424597) (lf 3424597))) (node (node (lf 1253401) (lf 864776897476165660) (lf 1253401) (lf 1253401)) (node (lf 1144019320927797406) (lf 1008906379203444790) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 57731273252903) (lf 134703463071814) (lf 57731273252903) (lf 57731273252903)) (lf 954846692946640920)) (node (node (lf 123708011454623) (lf 819749695013699628) (lf 123708011454623) (lf 123708011454623)) (node (lf 8043708269824413548682) (lf 1117018059967332410) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203773452495) (lf 138001461411902) (lf 140203773452495) (lf 140203773452495)) (lf 123154631229498)) (node (node (lf 1908901) (lf 8412535051706494795828) (lf 1908901) (lf 1908901)) (node (lf 9003002018649834291348) (lf 9372062987713613070400) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 206716307046488) (lf 909818393321357350) (lf 206716307046488) (lf 206716307046488)) (lf 8486204919017992585240))) (node (node (node (lf 5570224147) (lf 774704901707366428) (lf 5570224147) (lf 5570224147)) (node (lf 135802505322647) (lf 9372026952319524274228) (lf 135802505322647) (lf 135802505322647)) (node (lf 17114587295) (lf 8486529214475047567450) (lf 17114587295) (lf 17114587295)) (node (lf 3424613) (lf 8781695118660283990078) (lf 3424613) (lf 3424613))) (node (node (lf 10805780617) (lf 8412634117704157593628) (lf 10805780617) (lf 10805780617)) (node (lf 14161600707) (lf 918839882200645690) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 134705744805992) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 94567328596012)) (node (node (lf 11476983971) (lf 7527136367765052981292) (lf 11476983971) (lf 11476983971)) (node (lf 1062970472097464460) (lf 1026926274868215872) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132506990739632) (lf 1103509466550960216) (lf 132506990739632) (lf 132506990739632)) (lf 1116998270033264704)) (node (node (lf 97318390292621) (lf 1116991671687921716) (lf 97318390292621) (lf 97318390292621)) (node (lf 1108007568620961942) (lf 1144030862041055304) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 140203773386943) (lf 972881982244192318) (lf 140203773386943) (lf 140203773386943)) (lf 7084360455804573614104))))) (node (node (node (node (node (lf 1106053) (lf 8412526029114077249560) (lf 1106053) (lf 1106053)) (node (lf 792728653582860428) (lf 8043645206227906461748) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287332377) (lf 1080983764853276744) (lf 53332287332377) (lf 53332287332377)) (node (lf 9408965512754617893054) (lf 972885280779075652) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10403111059) (lf 9150359765465805717532) (lf 10403111059) (lf 10403111059)) (node (lf 12953510041) (lf 981884780365168694) (lf 12953510041) (lf 12953510041)) (node (lf 123710025212121) (lf 1080983764853407834) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424615) (lf 8781560015069509140550) (lf 3424615) (lf 3424615))) (node (node (lf 1269787) (lf 8265096193911231774748) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1035933474257109050) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1103509461987557396) (lf 1908841) (lf 1908841)) (lf 1008900883859898412)) (node (node (lf 8338730055520019054755) (lf 864785693569187884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040714443) (lf 1144019866924679232) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 81373256810516) (lf 811059) (lf 811059)) (lf 123154362794056))) (node (node (node (lf 1089541) (lf 1026904284635545624) (lf 1089541) (lf 1089541)) (node (lf 11879702701) (lf 1116991671688036404) (lf 11879702701) (lf 11879702701)) (node (lf 1117015867454554264) (lf 1117019159478976584) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3326235) (lf 93469226926122) (lf 3326235) (lf 3326235))) (node (node (lf 117110136283283) (lf 7084369465202851627036) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576050203) (lf 8855301946572114755638) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 1144039658134257764) (lf 15504007363) (lf 15504007363)) (lf 3506547)) (node (node (lf 88521223397517) (lf 9150611967044938924060) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026932878448541828) (lf 1008918473160097850) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803301) (lf 137999850668070) (lf 136905372803301) (lf 136905372803301)) (lf 1026919680415924276)) (node (node (lf 99517413499013) (lf 8486421102795223040044) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295916739) (lf 8265123235300205346880) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 891794099207192596) (lf 1859763) (lf 1859763)) (lf 1144034161180262490))) (node (node (node (lf 1368199) (lf 1035911484024619032) (lf 1368199) (lf 1368199)) (node (lf 12148170915) (lf 9150539922645040398388) (lf 12148170915) (lf 12148170915)) (node (lf 14832853197) (lf 9150593979034708475980) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 8560172038198548529174) (lf 3350935) (lf 3350935))) (node (node (lf 7822230220957885309060) (lf 1035913683047759900) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 69823216705591) (lf 9371864823832450269238) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474179749) (lf 137999045165082) (lf 128108474179749) (lf 128108474179749)) (lf 3473791)) (node (node (lf 12819095707) (lf 7822230229749414133804) (lf 12819095707) (lf 12819095707)) (node (lf 7047028807) (lf 1080983764853276730) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 1130512369261789222) (lf 1957999) (lf 1957999)) (lf 1080963975187660854)) (node (node (lf 8486322024707295297670) (lf 9371981911925203976236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311307530437) (lf 9150611986836148224064) (lf 119311307530437) (lf 119311307530437)) (node (lf 2040055) (lf 104464343171134) (lf 2040055) (lf 2040055)) (lf 1117024658312331376))) (node (node (node (lf 1433739) (lf 8412724187497681911832) (lf 1433739) (lf 1433739)) (node (lf 65424633159703) (lf 8855464075059188760628) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025195679) (lf 9371972926716181774420) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440987) (lf 882809992380973118) (lf 3440987) (lf 3440987))) (node (node (lf 84122774184073) (lf 954848888547246108) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953460897) (lf 8855464076158700388406) (lf 12953460897) (lf 12953460897)) (node (lf 128108608643271) (lf 138003608567902) (lf 128108608643271) (lf 128108608643271)) (lf 810733704162213916)) (node (node (lf 864779649745649816) (lf 918828887084318764) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1679437) (lf 1144040757645852730) (lf 1679437) (lf 1679437)) (node (lf 1144046262788145326) (lf 1130512370872401982) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 131950724382778)) (node (node (lf 1908873) (lf 9371765743541136310324) (lf 1908873) (lf 1908873)) (node (lf 16577716441) (lf 112157300195400) (lf 16577716441) (lf 16577716441)) (node (lf 2056429) (lf 855777396816068650) (lf 2056429) (lf 2056429)) (lf 6641602569237720039448)))) (node (node (node (node (lf 1597573) (lf 9150395792063801491480) (lf 1597573) (lf 1597573)) (node (lf 1062946280693858444) (lf 864790091615698996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526963769417) (lf 1035951066443415624) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326211) (lf 972886380290703430) (lf 3326211) (lf 3326211))) (node (node (lf 7748434236364146507923) (lf 810733699665920028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581237) (lf 100062672142390) (lf 1581237) (lf 1581237)) (node (lf 123709958095064) (lf 8855464099248444571744) (lf 123709958095064) (lf 123709958095064)) (lf 3441003)) (node (node (lf 1270064576834265106) (lf 9150539909450900865052) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 55531042054213) (lf 1144019866924613690) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642343) (lf 1130512368188047382) (lf 66528037642343) (lf 66528037642343)) (lf 1080958477897957420)) (node (node (lf 11611185315) (lf 918828887084433452) (lf 11611185315) (lf 11611185315)) (node (lf 6510190665) (lf 8412634137495366893632) (lf 6510190665) (lf 6510190665)) (node (lf 2056437) (lf 91268861460518) (lf 2056437) (lf 2056437)) (lf 126453166161992))) (node (node (node (lf 9463472261) (lf 1143997876692008984) (lf 9463472261) (lf 9463472261)) (node (lf 16174686383) (lf 8265060178308352278580) (lf 16174686383) (lf 16174686383)) (node (lf 1558297154224275482) (lf 139646433312840) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211559) (lf 111061412970570) (lf 3211559) (lf 3211559))) (node (node (lf 99516071190661) (lf 8486322014807327686684) (lf 99516071190661) (lf 99516071190661)) (node (lf 483373) (lf 954863182198407222) (lf 483373) (lf 483373)) (node (lf 55531981545509) (lf 1117019159479009382) (lf 55531981545509) (lf 55531981545509)) (lf 3424633)) (node (node (lf 121506840682637) (lf 9150620974244193681436) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 1080976068271767610) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 138001998151750) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 1080962875944468532)) (node (node (lf 8412526040113556504708) (lf 8265096202707324796972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728659) (lf 8855419045659984740416) (lf 1728659) (lf 1728659)) (node (lf 2007269) (lf 1044916486538067988) (lf 2007269) (lf 2007269)) (lf 1080987064931844192))) (node (node (node (lf 1269899) (lf 1143997876692123672) (lf 1269899) (lf 1269899)) (node (lf 819754100241744018) (lf 981883681927544884) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101304989) (lf 9371972922318135263308) (lf 15101304989) (lf 15101304989)) (node (lf 3293511) (lf 1071984265401319528) (lf 3293511) (lf 3293511))) (node (node (lf 10268893331) (lf 1144000075715264540) (lf 10268893331) (lf 10268893331)) (node (lf 140200551833775) (lf 9150539923744552026166) (lf 140200551833775) (lf 140200551833775)) (node (lf 9003056068993060733092) (lf 134701315588134) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 810731504870522904)) (node (node (lf 14966841503) (lf 8486313016404165951532) (lf 14966841503) (lf 14966841503)) (node (lf 7047159881) (lf 123152416636986) (lf 7047159881) (lf 7047159881)) (node (lf 69826438324327) (lf 1130534359494672422) (lf 69826438324327) (lf 69826438324327)) (lf 1144014370239397942)) (node (node (lf 1450151) (lf 9150666019036560490540) (lf 1450151) (lf 1450151)) (node (lf 121510599237781) (lf 9150620994035402981440) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023655) (lf 122056529215582) (lf 2023655) (lf 2023655)) (lf 6715317487938654404632))) (node (node (node (lf 1695879) (lf 8855464059666025971736) (lf 1695879) (lf 1695879)) (node (lf 12282388647) (lf 8855473082258443518004) (lf 12282388647) (lf 12282388647)) (node (lf 140202833862863) (lf 1080980466318524500) (lf 140202833862863) (lf 140202833862863)) (node (lf 3318163) (lf 1044953872617767000) (lf 3318163) (lf 3318163))) (node (node (lf 10268893321) (lf 1035913683047874588) (lf 10268893321) (lf 10268893321)) (node (lf 5570601027) (lf 9371981917422762115126) (lf 5570601027) (lf 5570601027)) (node (lf 135805324288199) (lf 138004682309742) (lf 135805324288199) (lf 135805324288199)) (lf 954848892238331932)) (node (node (lf 1008911880453062808) (lf 1026915279751823404) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 112713566560397) (lf 1117024657037197370) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317723713640) (lf 1130514570432561222) (lf 202317723713640) (lf 202317723713640)) (lf 105562444988480)) (node (node (lf 1342104577746755618) (lf 954862082686664756) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 16577667223) (lf 981901273039798344) (lf 16577667223) (lf 16577667223)) (node (lf 1941725) (lf 1071950178930245674) (lf 1941725) (lf 1941725)) (lf 7822194189957278826520)))) (node (node (node (node (lf 1597575) (lf 819738699897421848) (lf 1597575) (lf 1597575)) (node (lf 16040468655) (lf 918833285130944564) (lf 16040468655) (lf 16040468655)) (node (lf 15101272277) (lf 1144037459110920264) (lf 15101272277) (lf 15101272277)) (node (lf 3383707) (lf 1044946173352017994) (lf 3383707) (lf 3383707))) (node (node (lf 46732801155093) (lf 8264952078723155656732) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581209) (lf 864791188845625398) (lf 1581209) (lf 1581209)) (node (lf 123709823844512) (lf 9150666047623862812768) (lf 123709823844512) (lf 123709823844512)) (lf 3309935)) (node (node (lf 711654513434574986) (lf 9150566931048665137180) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907840311491) (lf 123151745351738) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454227529) (lf 137999447965722) (lf 62129454227529) (lf 62129454227529)) (lf 98965375107124)) (node (node (lf 125905692565667) (lf 1026915279751938092) (lf 125905692565667) (lf 125905692565667)) (node (lf 7584096329) (lf 9371864829330008408128) (lf 7584096329) (lf 7584096329)) (node (lf 2056439) (lf 107761535877188) (lf 2056439) (lf 2056439)) (lf 136348770959432))) (node (node (node (lf 11074117765) (lf 8412580072309605793816) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607917) (lf 8855355988668131672116) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610245066907) (lf 8265096220299510841420) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195179) (lf 882809989965054014) (lf 3195179) (lf 3195179))) (node (node (lf 117108525670533) (lf 9371765730346996776988) (lf 117108525670533) (lf 117108525670533)) (node (lf 532509) (lf 1035927976699035702) (lf 532509) (lf 532509)) (node (lf 1603336999258325028) (lf 1117024657037197418) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539321)) (node (node (lf 990879889489084556) (lf 9150666010240467468316) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13893165251) (lf 1026937269984591930) (lf 13893165251) (lf 13893165251)) (node (lf 1630361895557480490) (lf 138003608764510) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 100064618414134)) (node (node (lf 161635054829607) (lf 9150593961442522431532) (lf 161635054829607) (lf 161635054829607)) (node (lf 48933972369477) (lf 8486511185782886891584) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523817079) (lf 909809597228335126) (lf 8523817079) (lf 8523817079)) (lf 1080989264223535204))) (node (node (node (lf 112710479093893) (lf 8855355973274968883224) (lf 112710479093893) (lf 112710479093893)) (node (lf 1387137825643986964) (lf 8412724202890844700724) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826911) (lf 1144026463994724428) (lf 1826911) (lf 1826911)) (node (lf 3391821) (lf 8781415882289246978086) (lf 3391821) (lf 3391821))) (node (node (lf 12282159251) (lf 8265006121918684200988) (lf 12282159251) (lf 12282159251)) (node (lf 1144019871287656606) (lf 8855419040162426601526) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 65428391796839) (lf 16845766792) (lf 65428391796839) (lf 65428391796839)) (lf 864774700399067160)) (node (node (lf 123705863954589) (lf 9371756731943835041836) (lf 123705863954589) (lf 123705863954589)) (node (lf 113813212455107) (lf 1035953265466703930) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192058031) (lf 1130514568553513002) (lf 132507192058031) (lf 132507192058031)) (lf 112159514787898)) (node (node (lf 1450149) (lf 7527091336166825705524) (lf 1450149) (lf 1450149)) (node (lf 9003002018649834406036) (lf 1144019866924957760) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693419988264484952) (lf 855775197792813094) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 7822122132363240767512))) (node (node (node (lf 927837191354269830) (lf 9150666008041444212760) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 12282290327) (lf 1116991671688314932) (lf 12282290327) (lf 12282290327)) (node (lf 14967070879) (lf 9372062998708729348180) (lf 14967070879) (lf 14967070879)) (node (lf 3514795) (lf 8560181067388035842110) (lf 3514795) (lf 3514795))) (node (node (lf 10268876937) (lf 1144000075715379228) (lf 10268876937) (lf 10268876937)) (node (lf 14161584323) (lf 9372026953419035902006) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 16443113612) (lf 135805726941383) (lf 135805726941383)) (lf 1116978478823964700)) (node (node (lf 11476967587) (lf 1116987273641410604) (lf 11476967587) (lf 11476967587)) (node (lf 1062970472097464516) (lf 954868679756546112) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1085498367919587504) (lf 1130534361642156102) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 105562445267008)) (node (node (lf 95668988559498) (lf 1035926877187293236) (lf 95668988559498) (lf 95668988559498)) (node (lf 999917878626533526) (lf 116555346772040) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1720444884563640414) (lf 882809989696618558) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 9371720692151699734552)))) (node (node (node (node (lf 1335443) (lf 864774695634288664) (lf 1335443) (lf 1335443)) (node (lf 12819226791) (lf 1026919677798449204) (lf 12819226791) (lf 12819226791)) (node (lf 15101272217) (lf 1117018059967332424) (lf 15101272217) (lf 15101272217)) (node (lf 3293463) (lf 1071984263790706792) (lf 3293463) (lf 3293463))) (node (node (lf 99516071190675) (lf 8855247889082935050268) (lf 99516071190675) (lf 99516071190675)) (node (lf 1116998272919437464) (lf 8265006136212335362102) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 7181492323) (lf 9150621013826612281444) (lf 7181492323) (lf 7181492323)) (lf 3359091)) (node (node (lf 1286173) (lf 9150593952646429409308) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 131948912115770) (lf 125907840311429) (lf 125907840311429)) (node (lf 136904835916005) (lf 1103489671180615706) (lf 136904835916005) (lf 136904835916005)) (lf 918833289358835764)) (node (node (lf 15369347237) (lf 1116987273641525292) (lf 15369347237) (lf 15369347237)) (node (lf 6107603027) (lf 954868681233039424) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 130851280060526) (lf 2056419) (lf 2056419)) (lf 1008922873824018516))) (node (node (node (lf 13221798021) (lf 918817891968155672) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 8412670159695316156468) (lf 3691421747) (lf 3691421747)) (node (lf 9224362949183415074970) (lf 8265123241897275113548) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522869) (lf 855771900063236116) (lf 3522869) (lf 3522869))) (node (node (lf 7822122132367603810436) (lf 954848888547131420) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564735) (lf 1144014369366540342) (lf 1564735) (lf 1564735)) (node (lf 128108474425509) (lf 16845471880) (lf 128108474425509) (lf 128108474425509)) (lf 3359103)) (node (node (lf 10805829783) (lf 810742494819418156) (lf 10805829783) (lf 10805829783)) (node (lf 4899528773) (lf 1144030862041055290) (lf 4899528773) (lf 4899528773)) (node (lf 15906676941) (lf 1103509463061299236) (lf 15906676941) (lf 15906676941)) (lf 981884783653765174)) (node (node (lf 15503515811) (lf 8855464070661142249516) (lf 15503515811) (lf 15503515811)) (node (lf 1531272257522516036) (lf 9371954901322555981888) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800631) (lf 909811796251590682) (lf 8523800631) (lf 8523800631)) (lf 1080990363735162982))) (node (node (node (lf 918820095354028164) (lf 954846691000483864) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12148056213) (lf 9150593965840568942644) (lf 12148056213) (lf 12148056213)) (node (lf 192422991355994) (lf 9150593983432754987092) (lf 192422991355994) (lf 192422991355994)) (node (lf 3473749) (lf 8781505956480817807402) (lf 3473749) (lf 3473749))) (node (node (lf 48929945346069) (lf 8855301932278463594524) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581121) (lf 9150593966940080570422) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 138001997955142) (lf 61029808136231) (lf 61029808136231)) (lf 954846693215076376)) (node (node (lf 106113677893785) (lf 819749697295401004) (lf 106113677893785) (lf 106113677893785)) (node (lf 927853687049044106) (lf 1144039658134208570) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140203773452463) (lf 134704671359064) (lf 140203773452463) (lf 140203773452463)) (lf 125353654517818)) (node (node (lf 15637717129) (lf 8486322028001467220020) (lf 15637717129) (lf 15637717129)) (node (lf 14967054547) (lf 954875276826345544) (lf 14967054547) (lf 14967054547)) (node (lf 16712016089) (lf 972868788104658982) (lf 16712016089) (lf 16712016089)) (lf 702645111867277336))) (node (node (node (lf 10134659219) (lf 7084324429206577840156) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 864791188308705334) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9371954918371161129118) (lf 1026940568922259546) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3457381) (lf 7969885260326791331908) (lf 3457381) (lf 3457381))) (node (node (lf 119307817394313) (lf 8486421093999130017820) (lf 119307817394313) (lf 119307817394313)) (node (lf 15235342531) (lf 954868679756480570) (lf 15235342531) (lf 15235342531)) (node (lf 8781695141208057757862) (lf 138004682342510) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 864785695783780396)) (node (node (lf 12013854883) (lf 7822284272944942678060) (lf 12013854883) (lf 12013854883)) (node (lf 8707854107422429315212) (lf 1035933474257174592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 1130531064315183192) (lf 974947) (lf 974947)) (lf 1144019867797536832)) (node (node (lf 97318390243469) (lf 1144013269854797876) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568218308758) (lf 1008926169741606984) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1148555360443678942) (lf 1044939576282251326) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 810731500642664472))))) (node (node (node (node (node (lf 1138821) (lf 8486313005409049673752) (lf 1138821) (lf 1138821)) (node (lf 1062946280693907620) (lf 8265006135112823734324) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426865737) (lf 1117012562409111624) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 999906878543347780) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 6715425576528734748700) (lf 12013723795) (lf 12013723795)) (node (lf 16711688375) (lf 1008906378532044854) (lf 16711688375) (lf 16711688375)) (node (lf 123710025212065) (lf 9372026973210245202010) (lf 123710025212065) (lf 123710025212065)) (node (lf 3457383) (lf 8560262136579375169606) (lf 3457383) (lf 3457383))) (node (node (lf 50031738724379) (lf 8412670146501176623132) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505150531) (lf 105560230330426) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454243941) (lf 1130531059751780372) (lf 62129454243941) (lf 62129454243941)) (lf 1026915282369413164)) (node (node (lf 1351717) (lf 8855301941074556616748) (lf 1351717) (lf 1351717)) (node (lf 14966972615) (lf 7822338327135587500096) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 82472768438294) (lf 679987) (lf 679987)) (lf 123154631229512))) (node (node (node (lf 2483200005) (lf 83569997725720) (lf 2483200005) (lf 2483200005)) (node (lf 106114751783085) (lf 1144013269854912564) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794139) (lf 1144040757645852744) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 104464343203902) (lf 3391773) (lf 3391773))) (node (node (lf 86321931657349) (lf 819740898920677404) (lf 86321931657349) (lf 86321931657349)) (node (lf 11584834533905444192282) (lf 9150449851752004452406) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15504007331) (lf 9150666049822886068324) (lf 15504007331) (lf 15504007331)) (lf 3252619)) (node (node (lf 121506840682651) (lf 9371972895929856196636) (lf 121506840682651) (lf 121506840682651)) (node (lf 1026937276495052932) (lf 1026932871938015290) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175145189) (lf 138000119103530) (lf 16175145189) (lf 16175145189)) (lf 1035926879670681652)) (node (node (lf 125906229502117) (lf 8855355984270085161004) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295916691) (lf 8412697187890150195264) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 909808497716707348) (lf 1728691) (lf 1728691)) (lf 1026943869403299936))) (node (node (node (lf 1630343) (lf 83569997840408) (lf 1630343) (lf 1630343)) (node (lf 12148170899) (lf 9371900851529957670964) (lf 12148170899) (lf 12148170899)) (node (lf 14832853149) (lf 8486529206778466173004) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 8560172040397571784730) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 85769020981276) (lf 1237015) (lf 1237015)) (node (lf 140200686117047) (lf 8265096208204882935862) (lf 140200686117047) (lf 140200686117047)) (node (lf 130307497435301) (lf 16442982536) (lf 130307497435301) (lf 130307497435301)) (lf 3506559)) (node (node (lf 14966579355) (lf 8043591158634331406380) (lf 14966579355) (lf 14966579355)) (node (lf 57730333745223) (lf 1117012562409111610) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856929895) (lf 1130514568285077542) (lf 62129856929895) (lf 62129856929895)) (lf 1080963975456096310)) (node (node (lf 11879637157) (lf 1080958476085968940) (lf 11879637157) (lf 11879637157)) (node (lf 119311307530389) (lf 9371972915721065496640) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783975) (lf 107762878054468) (lf 17114783975) (lf 17114783975)) (lf 1144050654123114616))) (node (node (node (lf 1695883) (lf 8855446045267516456984) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578662) (lf 9150611980239078457396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321423) (lf 1035944469642133588) (lf 15101321423) (lf 15101321423)) (node (lf 3473755) (lf 972881984928546878) (lf 3473755) (lf 3473755))) (node (node (lf 10268893333) (lf 981870486714122268) (lf 10268893333) (lf 10268893333)) (node (lf 106115624206496) (lf 9371972910223507357750) (lf 106115624206496) (lf 106115624206496)) (node (lf 128108608643239) (lf 134705744773224) (lf 128108608643239) (lf 128108608643239)) (lf 85771235573788)) (node (node (lf 1008894837821505688) (lf 954857684640153644) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 5167996997) (lf 131948912394298) (lf 5167996997) (lf 5167996997)) (node (lf 1144045712428351662) (lf 1130531062570352702) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 136348770959418)) (node (node (lf 1044931881714614408) (lf 864790088797077556) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14967054487) (lf 1080976068271767624) (lf 14967054487) (lf 14967054487)) (node (lf 2056413) (lf 882798994580340778) (lf 2056413) (lf 2056413)) (lf 774702702684110872)))) (node (node (node (node (lf 1138823) (lf 9371756720948718764056) (lf 1138823) (lf 1138823)) (node (lf 11879702699) (lf 8855301945472603127860) (lf 11879702699) (lf 11879702699)) (node (lf 53332287234073) (lf 123152416637000) (lf 53332287234073) (lf 53332287234073)) (node (lf 3482023) (lf 999907978054975558) (lf 3482023) (lf 3482023))) (node (node (lf 1220629) (lf 7527082315773431414812) (lf 1220629) (lf 1220629)) (node (lf 12953493657) (lf 1080963973643714614) (lf 12953493657) (lf 12953493657)) (node (lf 1013431976714764448) (lf 9150612004428334268512) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457387)) (node (node (lf 87421711769747) (lf 9371900838335818137628) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042086981) (lf 112155286896698) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243913) (lf 1130514567211335702) (lf 62129454243913) (lf 62129454243913)) (lf 1116987274916986924)) (node (node (lf 12148056227) (lf 954857684640268332) (lf 12148056227) (lf 12148056227)) (node (lf 7583932489) (lf 918839884214009920) (lf 7583932489) (lf 7583932489)) (node (lf 2007267) (lf 93467884716074) (lf 2007267) (lf 2007267)) (lf 9329000520))) (node (node (node (lf 10000343173) (lf 864774696171208728) (lf 10000343173) (lf 10000343173)) (node (lf 132504104607919) (lf 8412634130898297126964) (lf 132504104607919) (lf 132504104607919)) (node (lf 1558297154224209946) (lf 1117024657037197384) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227943) (lf 118757994365016) (lf 3227943) (lf 3227943))) (node (node (lf 117108257235077) (lf 819740901202378780) (lf 117108257235077) (lf 117108257235077)) (node (lf 483357) (lf 981884780365283382) (lf 483357) (lf 483357)) (node (lf 57731139018789) (lf 1144040757645885542) (lf 57731139018789) (lf 57731139018789)) (lf 3449251)) (node (node (lf 121506572181645) (lf 9371981903129110954012) (lf 121506572181645) (lf 121506572181645)) (node (lf 179225227747394) (lf 1117004865827602490) (lf 179225227747394) (lf 179225227747394)) (node (lf 61030076604459) (lf 138002266587210) (lf 61030076604459) (lf 61030076604459)) (lf 1116991672963498036)) (node (node (lf 1368103) (lf 8855392013067104190508) (lf 1368103) (lf 1368103)) (node (lf 14698569923) (lf 9150566950839874437184) (lf 14698569923) (lf 14698569923)) (node (lf 2007253) (lf 693636815114158102) (lf 2007253) (lf 2007253)) (lf 1117015861950873696))) (node (node (node (lf 1400971) (lf 7822338305145354944536) (lf 1400971) (lf 1400971)) (node (lf 1482805) (lf 8855419039062914973748) (lf 1482805) (lf 1482805)) (node (lf 14832804045) (lf 1035940071595622476) (lf 14832804045) (lf 14832804045)) (node (lf 3342663) (lf 8560145024297365651492) (lf 3342663) (lf 3342663))) (node (node (lf 10671562903) (lf 864776895194464284) (lf 10671562903) (lf 10671562903)) (node (lf 140200551833759) (lf 9371900852629469298742) (lf 140200551833759) (lf 140200551833759)) (node (lf 9003074083391570215076) (lf 137999850471462) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 810731505138958360)) (node (node (lf 8191210140627843104918) (lf 810742498040643628) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663051) (lf 1080987063388209210) (lf 1663051) (lf 1663051)) (node (lf 1648379043718709350) (lf 138000521838634) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 105562444922938)) (node (node (lf 11879637129) (lf 819754092120686644) (lf 11879637129) (lf 11879637129)) (node (lf 119311307415701) (lf 9371981922920320254016) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 127554087354472) (lf 16577781943) (lf 16577781943)) (lf 702645108646051864))) (node (node (node (lf 1433759) (lf 9150611964845915668504) (lf 1433759) (lf 1433759)) (node (lf 12282388631) (lf 9150620987438333214772) (lf 12282388631) (lf 12282388631)) (node (lf 140202833862815) (lf 1144030862041235540) (lf 140202833862815) (lf 140202833862815)) (node (lf 3342687) (lf 1071975470382039128) (lf 3342687) (lf 3342687))) (node (node (lf 14563877015) (lf 85769021095964) (lf 14563877015) (lf 14563877015)) (node (lf 5033746499) (lf 1080963973644107830) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 137998776762390) (lf 131407143526599) (lf 131407143526599)) (lf 1008892087498440732)) (node (node (lf 2617548835) (lf 1035922479140782124) (lf 2617548835) (lf 2617548835)) (node (lf 130305886871693) (lf 1144046255204073530) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192107185) (lf 1130525565549002822) (lf 132507192107185) (lf 132507192107185)) (lf 954868683447631936)) (node (node (lf 1342130966025822242) (lf 981883680853540916) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 14967005383) (lf 1008922871206674504) (lf 14967005383) (lf 14967005383)) (node (lf 137455329968348) (lf 107763951796292) (lf 137455329968348) (lf 137455329968348)) (lf 8264916047727113371672)))) (node (node (node (node (lf 1204363) (lf 7822239225953552613400) (lf 1204363) (lf 1204363)) (node (lf 11745452199) (lf 954862082686779444) (lf 11745452199) (lf 11745452199)) (node (lf 16711885013) (lf 1035953265466703944) (lf 16711885013) (lf 16711885013)) (node (lf 3195157) (lf 999917873659625560) (lf 3195157) (lf 3195157))) (node (node (lf 46732801187861) (lf 8412526031313100505116) (lf 46732801187861) (lf 46732801187861)) (node (lf 2040001) (lf 7527136373262611120182) (lf 2040001) (lf 2040001)) (node (lf 1859683) (lf 9372063005305799114848) (lf 1859683) (lf 1859683)) (lf 3408241)) (node (node (lf 981871590655615114) (lf 8412724189696705167388) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125908377182403) (lf 125351037042746) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500738633) (lf 1130496975293464602) (lf 66527500738633) (lf 66527500738633)) (lf 864790093830291508)) (node (node (lf 125906229436579) (lf 1035922479140896812) (lf 125906229436579) (lf 125906229436579)) (node (lf 794697) (lf 8265096213702441074752) (lf 794697) (lf 794697)) (node (lf 2023651) (lf 108861047504966) (lf 2023651) (lf 2023651)) (lf 1026932874555457612))) (node (node (node (lf 13221601413) (lf 864774698452910104) (lf 13221601413) (lf 13221601413)) (node (lf 16174817457) (lf 9150503893848021368884) (lf 16174817457) (lf 16174817457)) (node (lf 9224371956933029675210) (lf 8486457149184428113996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244331) (lf 1044953870201847896) (lf 3244331) (lf 3244331))) (node (node (lf 117110136348821) (lf 864776894657544220) (lf 117110136348821) (lf 117110136348821)) (node (lf 434221) (lf 100062672257078) (lf 434221) (lf 434221)) (node (lf 1603338648727093284) (lf 1144046255204073578) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3187075)) (node (node (lf 990878240020267148) (lf 9372026939125384740892) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503777987) (lf 116555346772026) (lf 15503777987) (lf 15503777987)) (node (lf 16175177957) (lf 138004682506350) (lf 16175177957) (lf 16175177957)) (lf 918834388870463542)) (node (node (lf 1324114369164140578) (lf 9371954890327439704108) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 48933972369429) (lf 1008911876761583680) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 747682209665957914) (lf 8121147495) (lf 8121147495)) (lf 1117018060974129252))) (node (node (node (lf 112711552835717) (lf 8265096191712208519192) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170917) (lf 8486511179185817124916) (lf 12148170917) (lf 12148170917)) (node (lf 69825498701915) (lf 9150666036628746534988) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375445) (lf 7453376409769309945894) (lf 3375445) (lf 3375445))) (node (node (lf 12282224791) (lf 8412580074508629049372) (lf 12282224791) (lf 12282224791)) (node (lf 1144019871287591070) (lf 9371927874227233570870) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 61029942616135) (lf 138001461084222) (lf 61029942616135) (lf 61029942616135)) (lf 83571943997464)) (node (node (lf 106113677910169) (lf 819749694074175532) (lf 106113677910169) (lf 106113677910169)) (node (lf 120410416455883) (lf 125351439925306) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203907735759) (lf 1130525563669954602) (lf 140203907735759) (lf 140203907735759)) (lf 116557561364538)) (node (node (lf 11879620745) (lf 7822239241346715402292) (lf 11879620745) (lf 11879620745)) (node (lf 9002984002601856041108) (lf 9150666030031676768320) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206716307161192) (lf 882796795557085222) (lf 206716307161192) (lf 206716307161192)) (lf 8264843990133075312664))) (node (node (node (lf 1543675923) (lf 6641602571436743295004) (lf 1543675923) (lf 1543675923)) (node (lf 16577388695) (lf 1144013269855191092) (lf 16577388695) (lf 16577388695)) (node (lf 140202699612367) (lf 8412724223781565628506) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375461) (lf 8560199081786545356862) (lf 3375461) (lf 3375461))) (node (node (lf 119307280490633) (lf 7822338307344378200092) (lf 119307280490633) (lf 119307280490633)) (node (lf 15235326147) (lf 9372062982216054931510) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 16845766796) (lf 135805189808295) (lf 135805189808295)) (lf 810742500255236140)) (node (node (lf 12013838499) (lf 1144008871808286764) (lf 12013838499) (lf 12013838499)) (node (lf 990904631520952460) (lf 981890277923422272) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507124990128) (lf 1130525565817438282) (lf 132507124990128) (lf 132507124990128)) (lf 1080969472745799744)) (node (node (lf 1417261) (lf 98963160514612) (lf 1417261) (lf 1417261)) (node (lf 1108007568621060246) (lf 1080980466318344264) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1720444884563640382) (lf 891817188951375934) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 6715425574329711493144)))) (node (node (node (node (lf 1597587) (lf 83567716024344) (lf 1597587) (lf 1597587)) (node (lf 16040452263) (lf 1035926877187407924) (lf 16040452263) (lf 16040452263)) (node (lf 16711884953) (lf 1144039658134208584) (lf 16711884953) (lf 16711884953)) (node (lf 3326231) (lf 96766956503060) (lf 3326231) (lf 3326231))) (node (node (lf 117108257235091) (lf 9150395794262824747036) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228341803) (lf 8412580088802280210486) (lf 4228341803) (lf 4228341803)) (node (lf 15504023779) (lf 9371981942711529554020) (lf 15504023779) (lf 15504023779)) (lf 3391859)) (node (node (lf 1946378261) (lf 8486529180390187106332) (lf 1946378261) (lf 1946378261)) (node (lf 125908377182341) (lf 136347495497786) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257893) (lf 1130514567479771162) (lf 15638257893) (lf 15638257893)) (lf 954862086377865268)) (node (node (lf 12148056197) (lf 1144008871808401452) (lf 12148056197) (lf 12148056197)) (node (lf 6107586579) (lf 8855392024062220468288) (lf 6107586579) (lf 6107586579)) (node (lf 2056403) (lf 87970863448084) (lf 2056403) (lf 2056403)) (lf 1117009264881107028))) (node (node (node (lf 7231862348606289805445) (lf 954846689523990552) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3959857203) (lf 8486457135990288580660) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956382669815962) (lf 981896876067078220) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3359031) (lf 7453367392674450538516) (lf 3359031) (lf 3359031))) (node (node (lf 7822230220957885309074) (lf 981870486714007580) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35738356244535) (lf 8486421108292781178934) (lf 35738356244535) (lf 35738356244535)) (node (lf 130307497681061) (lf 134700107628564) (lf 130307497681061) (lf 130307497681061)) (lf 3383707)) (node (node (lf 12819112095) (lf 7084360466799689891884) (lf 12819112095) (lf 12819112095)) (node (lf 48933166964805) (lf 1008926169741606970) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 1130531060825522212) (lf 15906676909) (lf 15906676909)) (lf 1026920779927552054)) (node (node (lf 12282355879) (lf 9150611975841031946284) (lf 12282355879) (lf 12282355879)) (node (lf 1531272257522515988) (lf 8486529200181396406336) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986798647) (lf 1044919785072951322) (lf 7986798647) (lf 7986798647)) (lf 1117019160754192486))) (node (node (node (lf 918828891447050372) (lf 8855392002071987912728) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098977826827436180) (lf 9371954894725486215220) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101321435) (lf 9371954912317672259668) (lf 15101321435) (lf 15101321435)) (node (lf 3490133) (lf 7453367404769078444074) (lf 3490133) (lf 3490133))) (node (node (lf 1261056275853262868) (lf 9150449837458353291292) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12953575601) (lf 9371954895824997842998) (lf 12953575601) (lf 12953575601)) (node (lf 65427854647335) (lf 138002266390602) (lf 65427854647335) (lf 65427854647335)) (lf 1008889888475185176)) (node (node (lf 123705863938201) (lf 9371765739143089799212) (lf 123705863938201) (lf 123705863938201)) (node (lf 981897982156300426) (lf 126450951569466) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1144046262788341966) (lf 134705745100904) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 126453166161978)) (node (node (lf 1450121) (lf 819754095341912116) (lf 1450121) (lf 1450121)) (node (lf 14564352199) (lf 981896874993221704) (lf 14564352199) (lf 14564352199)) (node (lf 1121531563521933528) (lf 999890385868931110) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 8855139800492854706200))) (node (node (node (lf 10403094675) (lf 774704902646890524) (lf 10403094675) (lf 10403094675)) (node (lf 12953510069) (lf 100060390441014) (lf 12953510069) (lf 12953510069)) (node (lf 1843297) (lf 9371972930014716657754) (lf 1843297) (lf 1843297)) (node (lf 3506533) (lf 8560181070686570725444) (lf 3506533) (lf 3506533))) (node (node (lf 14563942553) (lf 918820093004709916) (lf 14563942553) (lf 14563942553)) (node (lf 14161633475) (lf 981890277923356730) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 134701986775060) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 94567328710700)) (node (node (lf 15235080355) (lf 8265006130714777223212) (lf 15235080355) (lf 15235080355)) (node (lf 1062970472097415308) (lf 105560230395968) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974931) (lf 1130531064717836382) (lf 974931) (lf 974931)) (lf 116557292929096)) (node (node (lf 130304007577765) (lf 864790089333997620) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777753) (lf 1026940568519524424) (lf 1777753) (lf 1777753)) (node (lf 1148555360443678910) (lf 1071961174046523454) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 7527082313574408159256))))))
set_option maxRecDepth 524288 in
private def p31532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x190e1588b06842f1aec32141fd809607f46a7417b82f6085c0fa49c9873a102c78746118c22197a4e3c671090526ee2da85d68cc71aec33146ad8d5e1ab232cc6bb0cb1045e69d89bb196e346408b8d5a8e170e241fe41179e461c2c2f1859d0b2a17842f289c71392346c69082e7052e0a3409d811b022e049400e8161041208340fa81c903b60674039821b09f611f42ba89cb1a7e272c2f182c515a62bc456d8ae315d23d0c22b85091d11272e2f18eb916862da45a68b5716be115c2848d7e93931c2c2d085950bca09f40df8f3903920a0c10389ca938f1c2c2d085950bca0b744e589c904fa06fc4e349c985ba27247ad8eb89a7f0aac53b49cb8bc225c44e582c1130918b60b9862d1e4934864e48b069a3717846b389708e171794027804b04121c2a68cc9bb1a3132de4dd8f611a31271e79c81c9040d26ee69d89bb1a3e3d7c69d8d3f13773d8c2f089c71a363d9c1198231139226ec1608cb70b1a16742f085e503aa07841458d21099632e42898ca49377271c0f089bb1a413d9e4e38d1b1ec617844e582c1058a2614141895c938f3d8c2d085950bc23c8c0e6827d138e27241188d6793960b144ae49c98bc2272415f82c517a927262f08af305822a8a4e3c1e11ec6359c15489bb8b3a16340ea85e503c2132c4dd81cd0b2a17844c28bc1046608945e885071ed22f224ddc231052e08dc4e389bb0a2627227b1c971046608c41128b67160e3d8c7b38f2316ce3ae42c685a10b3a16542f085e5039a07540f0827d09962a345ab82c31ace141c5af8f6989f613fc1c485649ecf3ae42c6859d0bca346c1618a8d03aa07841458d2109962da42898b569ec7178416b81451a7f3cec68a4d3b9a760ab469f4f5b85862a3269fc58d0b3a17940ea81e109962d5c1598b07052e0a3411b8b6913ee34fc5b34d3b855a3ae42c685a10b3a16542f28f631a323c8c6ad8f5b160e0b0c546827d050207240e989f71a76132c0c48b569eb70b9c09d8f5a9ecb05841734f639a3e3d8479b8d149ec3347c7afc1451e893d760a282da9a7f06242898d3e9eb70b940928cf69e47050c7914f59809a178c03f81290231347e110821303651af635f86bd1e0d345e68b852f1a3d3ad675a8cc49eaf01fc79a4f2180c63c827aac043029209cc06c4f5381f60b840b24f518bc635547758d529e9f178c66f8eeb19b935c626c84dd1ae13d1e03882da9e8717845798aef0a962ba26b6cd4709ba35b2761c6911d853cc674986769ac3162479886769a9f00d402d462d83de18b435c86349a8717845b2854916bd1a4602185e70d22012407480e502651a462f3802d005e04da325c6a70c95182e319866d0c9906ce66a8f4d1ac63d1c7a18d431a9e05cc2f2859d0b2a07940ec857509f6358410384d9036618bc30586910ad6270c2a781eb16c13d0e2f082191e8503c601780f09e4701347914f4d843a17847a3827184e20b6a7a5c54d12993d26025812b1e413d1e09f8d289e7305ec0fa4d639ac63cec69b4125824a3ce27a2c5e11e870b6c14182d69e831794104820d009e086479e4f3f841a3cf60ba81f49e7704fc2f0821305c60b5a79cc5e3009a045a79bc5e1027e0b8416b4f35828a3c62799c07d01b1185e35c86169e631afc34e4f2f84e60b6a796c0e900913b4e0288ed29e570a0c16d4f298d821a2e35d868a9e47178c7914f27809a3c8a792c17303613c8e042811a9e4300cc02d46999aea3bac6bc460f8c1e1a6278fc5b50bee3c7674a85d49e3716742ca81c309f53c662f18f17809a046a78ac3f707f20e1c7574e998b6a3a62789c59f0b2a0cec1c383f685ab1b042fb42d385aa01bc1694f118bc208842b3807105ad190611b857a8c2715442ff417f8c2619020bec17d02fe16a2787c3bf1e1b197c2ec86118c221aca785cefb0c2b185435e4f098b6e14442ea4f078b6a17e2782c6ab0c731aec31c46158c2a1aa42ec4f0393020aa44b64f018b6a176277fc17900453bf632d83be9df716f42fc463f8d7e18fa77cc5af0742106422880ab07a91a8635085888cb71abc32d4ef78bc217042ff46218c22188277ac6570cc31afc3304ef382c21252778ceef0b5108be11780749ddf007400f84a88ce31ab435786709ddb002400f832284b7096c04080ba9d6f0be475b4eeb80a20e0417c83629dd3038c773c07d01753b9676f83451c193b8e2f085ee9dc301c40b34edf869a0d0c7084ed99db20fe2078c04101e2012276ec04707020cec76dc4e509da16a276cc1410b9211f276bc06700da008a0bcc17702f216a21fac5cd07ea011c1c0833a9dab01446728ed387060d8a768c5c50bbd3b3e2ee80ff08493b3609e80e902c93b2e2b9857b042a3b261c580749d8f112c1bd4ec58b2e168c1fb4ec3827a03a40b340fd808203f40244ec181e609740624ebf88960dfa75ec5410bdd3aee03781689d7317845b54eb780a20e041ad43fb87f616641fa4eb599be10a46724eb38b6206842684eb1890e17ba757c04705e20cea756c5b908221762755c5411d53167c2c88ea788a617ba752c6ab0cf31aec33c4ea38b3e1644750c5411d3f112c2f74e9d86a210c274dc5b509fe140c28285451d33175c74bc5f71d2b1aa4749c6bf0d793a462dc85d89d1f3a3c15482b511913a3e46e82af16113a361d283a700453a2e0bd8217038931161c783951889) (ReplayFast.packedGroup 6 0x18741528651036d18766ac8d411a16098c311458d82e603a4196800100de018c09e814b19921874005802d03ea163230ec069019e01222c6ccf30b1a346c5a48d368b1b10a469a41b78bc62a34542852f0d3105ce000807100de018c2f085670aca134c0db8d470b1a343c0b98e891aa905ce131807902e618722c6c13d1a5d06de00080710bc201bc2b280631d1216842ca864904fa0004074869102821a4c39b82a5036e34920f6c2331a4506de0a081b704c6077c66141b782e601bc03885e10ace134c34f80690bce16342ce85e508fe06dc1ba862f05e200dc353863703da33240fb8d230092075c77c84cb064d1cde0a08d268d27179c2f2837b1a4e0a9439b847e8d2316842ca864904fa00042cf814f0d221a4c54d8eb5005a03f41fb469380e21784037856502a608d469146918bce17941bd8cf3054a194423f4649800204f4318c1df199111fe2f18a8d150a0d4454040e99eee165400080711ebe1674281806f00c616842f080e91a8e35e46b6864900e23d7c6bc8d6d0b2a167428185e70bc6178409e814b1aee17cc79c8c83054a041c6aa892f03f604d2074c00100e23d7c2ca859d0a06179c2d080e904fa1a440a0869308fe07ec09a86310e6f34941318d088c6318c439b8d45199e135c0f18d4a8e6f18c465e81e31ae118c62f18a8b15a2041c456447f8b2a1674281861b08fe078c3188d451a82352c152852f1ea11a4e2ca859d0a06179c2f18ced1a9a344c6ba81e304c6360c26d8a8b15a234fc08381fb026a22b2348ceb901d300040388f5f029603a2324c27d1a1e098c5458ae915da0a9416085491aaa2a847b08aea8c63098c31882a51a1511fe23f82a51ec5186e66882a50c3506c62f285730bce0dec6778cfd036219241318c810ad6352a0d8c5e103623d0c2a6854715e906c62f18ad115d20d4455f40e983be16542ce85030bc617846678ced19ba3ad46428ce48027013c10781f500263db2000c00103f6077c65e4001800203a468b81b11eee16842ca827d0bc20a943488d471a1e35e40b9807904c62a4c546854d0c3b18740db46918b42165413e82a503be186a328c64905ca2a6a324c4291a22098c6a4463591460b0c45b463184c634346898d811e79186e6678cc31ece33b20d8c0e91a2e00046688d511a82342c03c82630196186c349863103ae34e40b781b08c47178c2f08d571e1e17cc56b447f8b3a16546a985031ade0a8454540e98002085423f8cc5008203a41c48d6700e911fe10a85a10b2a000413e85e70bc6178423f80e9008e0e243118f5b08fa012c1f1849519f2178415287310ed20b0c172874e8c4708542d0859504fa179c2f2807500960dec67c85e3054a1cc43ac87610eaa34441a882631a8d11fe10a85a10b2a09f42f385e30bca33446a88d551a82342c020826301d20e2403a804b0e861cf41bd83510e6d03a62ca859f1eea0ff2000c00101d2345a22cc22d00e90436172816a821714bc6a18b6681d3000408681df0bc616742ca8ccf19ae337c67682a50a5e2d0c75a83f10a063cf466e4001821a010c10a8b3f00023d7c03a83f1000e042c0748cc48217010c79640e98bc63ad47b78cd680032cfc10a859d0b2a17841c48001198a03a40f1810a80030e2c59f847f00021164672447f99be116617280e98d223b32000cb3f021a10a400086b90c9219a4074847f08b1042e11b84ff0ac103a6214838919ba0bbc7618458800310a41c4838b00ce179c328800101d2042c6b282ef06a60d9467c802d00be03f4118848d02d5042e1c5810a800318d431184290002335a59fcd15021a2cfc7af83f11a6a34ac2148d2e9a5734b41528d2a9a5b085402185e30eb201d259fc10d07160e246958d2f1a6a0a942f384910bc610a40858b3f0d72192469682ef1d870e5c197410b8c6a188c2148001854a0004085447f88fe3b0a086c1df19a100060008173021a351c2148d489eef077c66b4f7587163d7a6c0cd811a253dce24483f89b0314bc6854d6f9ab213746a04d67809a012c6784c8783c213fa54dcd67153532162f984dd190532062f185e1190e32142a68c809693178c2f082a50be62d2268dc5e31ade355c6c08eeb054a346c6bb4f61846a07c2085cf6102153dc635c865086bf01441af4f6f854a1d627b6c04f00e93dae1f1849489d717842f284ea9ed3178c1b1c05106c5350e2b485e116d6152c6a18b609ecf098c7b1c52f15190846022821100e933f66ac81fb19f93d7e2ce85950bc23d7a7b0c2bb03d913ae10f85650ace13ac2bd4f5f842a15942b3857109fd3d6e1c380749ea3135c5af4f3d89ba2d7a0fdc20f03f53ce66bc859d0b2a17842818d6d16c93c96027821b03ea00842f1838506c5344668884291a1d1a666c084290bc61a62787cf510852355a691c07100c6179c2f185e500b60184006803706c60dd268bc1171a2e348a75cc5950b3e0ff2744c23303e135fe11b82e69a3714bc5a1469f80e201bc2f08d1a8c671aec34f85888c3b18cc336861d0195359e2f185e11ace0afc1618b489537178c2f08a9b17620b1457f4d678bc6178456b82c11509356e0278f3c9a9f08542b34d3f9a460a946ac4d3b82ea0822690c07d1ea9193e322864e83f7012c0fd81f09a3715c42b24d19842a15ca0bdc04f02f532de2f0814504260b5a578c2b115a70aa44fb49cb8556)) (q (ReplayFast.packedGroup 6 0x3ece225836b0bdd3ec60a080749f5f04fc10982e305a13eb628b851318453eae1598bc29f531434288850918351af635e86a89f4f144c25b8fa59d4a175a7ccc0431f313e8e22684151a9b0e846a64fa1893612d27cfc5b90ba938861b38e209f3b354c2994f9b8ada183c35849df93be0ac455147f785621fda7ccc04707f513be1c485fc85fb0f8c17e85fd09de0cea7cbc03901813e5637e82b10ded3e4e027821900e93e460448f169f1f00f40114f8d894a173c2d44f5f87023d7a7c5c14504320b427c4c20100bd39760f585491cb93c2e1628f0a9f0f114c02c81389f0b084c16d4f839d2617d27c0c2b113f93dfe4fe82b712ed3df64f882b712d53dee0b1844909293de645e82b515f93dde24c84b28d8f120c33986c69eeb11242f74f6f88920f4a7b6c5b513913d9e1d48438818b01fc08a40bf818a002405f4f638a9217da7b0c3a307a53d7e17c833a9ebb12c432a868c865714dc2bd4321864200341954f5b8b3a17ba7a9c03706da3d4617983229e8b16942674f4388ae120a79fc44307460f5279ec6590cf212c42c183bc9e7316b42f74f3387460f62796c1a704bd3c8e02c837e9e270c641ec4f0f81a23bf62e883fc9dcb0e841eb4edd8b46132c264803d05ea0c8a76ac3a107a93b4618c84ce9d9b16c42f74ec987fe1232761c5d101a210641fb4ec18946008a75fcefd0cc93a8635585d89d1702d41ec4e89894612840114d8388060ef4182837e9b030e8c21b4d79845201d26bbc5590aae35d66b784909ae3156403a4d6f82aa01d26b6c0b704bd359e05583d49acb08842b14d598b9218026abc4150919355611a85769aa71ab43464d51893614d26a6c0b707a9352e10c8f5c9a93012c03a4d4788a601d402581349a8b111421e4d43806e01726a0c35f06c60bcc75f4d3f889a04e269cc02d00b911c62388d37875210da69ac143010a0452697c54106f934b604481149a57039c06c4d298752110422f84369a4f01fc09d81230229349609f816a89eb13bc27a85a89a4712a42d44d21889e346e2d785ee9a2f11442f7427784de09dc68ac2fd05f616a2689c44b06e9344635383229a1f04b42f74d0d88d21232685c3a107a5342633d8665085533f62ab85fc99f3010c0a4807499ef1724234860099e7052c06c46298c52062a678c5390bdd33be29d820a990b05346424cbd8d4e0c9a13dc27b04f216a2642c2211d91320622783d496930c9c29e8ec6967f0bc41914ad780420c92568c5ab0bdd1cf639e82d0958b080c2f74abf889e17ba54dc17903592a4e1c48eae925f16c42d5829c8ec317ec16b474385a60b442e4873d844217f239bc5c90bf91afe0a486bb80fa036235cc5fb04420b6235bc66108551abe17883268d4f0bdc17a85a88d4b00d4101837300bd1a8e079847e8d4304fc0b5869f85a20b4c110869d8b9211a42fe469b81821a6622881348c170c241de447f806604ac23f43318ba209f20dac1b50c160cc2065c07901951a5601780e887eb0fd41fb469385f23b72348c0471e251a3e2d58ed08d13141477246878bc63b52342c0391d8119ee35786a08ceb1abc34246558d5e19ea323c6bb0ca9189e35d86268c571a9c31546078d6e181a31ec6470c7919ce33a86728cbf19d432f46818d361a3a33ec69b0d0d19be34d867c8c1b1afc306466d8d7e1a22329c6bf0d011916322866e8ca319b434a46098d7218222c4c6a50b11192635185888c1b1a742c440038c1a000a304c6090005181e30380028c6304fc7a9462f9a3e3d12309c5e10c25096e01c825a86b701441ad405f8096017a265c5ad0995097e2d8825e86bb01441ae436180a20d820e2c045038907d602781f483e3013c0f841f3809e07ca302c5e10c09180e2f086028bff17842ff45fd8bc217f2300c5e10c01177e2d585de87ab16bc1ea44398bc610e221dc5e3087510f62f1843c886f178c21b433b808e0cea06cc04301b10176025805c80b7012c02d406180960182264c5ad099113462d684d0899b16b426644cf8b5a133a1edc5af07b50f5e2d783d687a716bc1e943d98b5e0f6208ac04d022904660268118887f178c21f4049869e0122311c0e71a41187601880fc8c370114745458d808604f407580d881c704f402180e31e6511fe025805d00b63a840b341ed8a82081a0f1c02d01d105ce24585ee824b11f41d4843c82371914329404980023cec3184001824a000402685e319aa0104694813b01f6046c0048048824b07340008f230b42165413e86311eee04ec0928105022e3c8c0b941b7803e0024193417385ca077c54d85e70bca333c66f8cc304c60d441bd8173152d000600081d119aa073400041b18436159a0b9c5e108fe0b04562414f809e179479f81f082170ab445b40e980820122000c00119aa03a467b802d008203ec02440e99a52000600080e90216345c0fd8cf0821733140348cf11a2a00b40a7810a81d303a47bb414f82a20122085c0710bc201bc0f6856481d303a40ef8cde81d300040378063021607d401081fb0b2a05cc074807100d2167465e81e309f60cea085c001029e16842ca858d04fa05cc30d859d0b2a17940f1857309f61cdc152810b0b3a165427d85e50ae635346898d8304c62a2c547850f14fd053e2d085950b1a09f40b980e9065a00040a781b703d207ec2ce8595197a078c27d81b0836f) (ReplayFast.packedGroup 6 0x19641e14e17889e36ae1d083d89b4337140208dab1b4241641a18e171b523b3c6cf50598086010482e841d020536861a18041197e33046d48da11ff6121482c4da180d201046cf810d1b4141d60f08da0a0e71834354505d89120d0c6d45059a0ba41646e25071893e132a837c5a30b2e0fe2836c011000a030405e90538b623a9a280c5cd20a513f6280859709f941ae2278ed49b6301a46d8506986e617ba82cd0590bdd1e662d685ef0a7a14dc3cc4ed9898617ba70bc06d008e010c02084190742385c0818f3f1db13c4e1d0844f1e25413628d85cd2099419e2da85f49e4715047914dcd802a001429c85370649370607c83cf084936c607f816a8f17271c2ed47358b92414a36bc4430bdd1b3629c835c8d731b5c2ee82970d9a1714145873520ce036c034816b008e011402180411b9a373c6e08dc91b62136c13186b90f15419e03480db02d641926e2c0470082371239ac06901b605ac83287349b8b36b41a28da48d731ae46e25065808e01046e783451b911b3614d86cca0c714dc2645061893212c282fc4451d99417602380411b4a0cf46d1505b8e320aac3a85059802a00142618326a0af383c1a28e1aa0ab02541e14e178082385a36bc29b0dae01a4020829702d6372a36bc29b0b8a1b5a3c2c5c520a51b5e36b90530f091b5e36f86d720a6100436d46b98d721402829c04700860e841fc4785a0a610242028784a0a71e74207877e9b9b01a402080db02d63732828c3cd0bdd1b5614980c08d9b0a4c14b86d505621b3255fc539157d413e22385eea09b011c022904b893e13fa824c089010204ca823c45107a53fbe76b833a9aeb0e2419d4ad58b9617fa21ac4351e2d2b2e1d583010b512b0e01d83248ec704a40624745888a0d5c238460b8b6e16e467b869d08d20884305874515862d842ad87650ec635d47474ac3889a3a3a3a2d027151d182e67b85b9055e182c22688b1058e3a3a305c2af05523fbc15582ad08d21a7467b85e10b6e16e43058745141e261c3bbc5b11d791d16110902705962bac3a2855b00e9182e1548cf70b72182c56182c71721182e2dc8cf70552410456585b70afe15f43bb868d0cb62b54203860a9fdf1de47f886f295ab2ae41638b8095972b2c1638b9e8eef1a742a2846915aa1ddc8138fef15dd411609a8d3f00fe3c5a821c38506020d72820c4691aad40fe6b79028a07b1a04333477799ee1a74110877717961de4552855b059e01d256ac69d0a8a33dc56a82c7175a34a481e8bd095ab1a742a28ad51a522bbc81ec34f0a6140ee81d903d0fb20254483503d8122025c42c503b900a225c0498a3ca0731aac33c84b0a06f154481ac5c70bf940ce2db85d4a0630e84817c5d10b5116162c28254a05b0c34815c49b096140a62268490a04f172c16386009e0b0ea421b8f5f07f918ee18585170961160628985810cde12cc2be85850bae3c1412a45818c761ac412a85810bad409609f8f92a04716d42ea50218802145480fc30d1e79407609a81330066017a7a8c4cb099200f47a8501b8ba20fca80cc5491ebb126c7ae8530a02f091c052825ea02b115c21550138a8e127429850118a820164104500f8096013c29f81a704154036025804f0462402e0cc8204a01314643a94b4980a2012c00d800716920dda309c5c70c25401e39780970de940162d183fca0070144026844708751c4e15687129fb7112c7ed45898b12400632f83bc9ffb14dc2f74ff588a60dea7f3c5450bed3f162208ff48e270abc371463d852e3f147fe863d0e260a3415586f69fb714e47fc471384623f04025804f0412081429f8713051a0aac3964713830e0a343898fe70d5619e4155872b1fb61c92389c5b90e253f9e2eb85130a321e2235ac19d040918f67fe86fb052e3f14398863d0d6a1b9a7e0c04b009e08d43be46b5851a3f0231ecff11fce1d6c0c39001011e097438a823d04aa18f435a8ead052a1b4a800c04b009e0134098813705ca3ffe2f682089ffb0ab47fe4ff1809601347f84ffd851a0adc38a4ffb8892105476a4e99858a3a627fcc05100960dea7fbc49b09653fd6028804d08c610ea712c04b009e38927f9c06500c601442f082db00013fc6226816102693fbe1a885309fd31014376c39d077d1b76028804d08863fa2364c6c90dda1b3c04b86dc8ddb024c048871e8d931b2437280950dd93f167e287669fdb0ab43874feb893607ac1a885348d37012c00b8007009a1a6c0984fc5851a3f127f4c3a308793f9e025804f009a081410582e51fcb17b409a4fbf80c6005c06c82951f7d1df629d82088e9b1df43a682c10e651df615f82c50ef93f8e2f68fdd809e012c7ee417f84d205fc2eb4fe180a201347efc3a908e610fa7eec23104113f6e24d851309653f660cc820a9faf012c7134fd582c63f227e9c26902ff05fc35a4fc988d2123a7dfcfc91f7e0abc15486e89fa3115c2164fcf80a201347e6c3a908793f2600b80631f920362389c2ab0e253f2e025804d089a057c09a4fc98096013407580e702613f1e154877a9f8b0aac3974fbf802e018c06c80e7002e3efc373804b009a16340984fc38cf61b0a7dfcfbf1f830ae438a4fbf802e018c14880d89f7b00dc02f4fbb81a20e8478a83d2830306040c185a88c0f05bc3034fb986ba0d8c2228f6688b7120422d4fb78b7617da7dac13f00e9))) (q (q (ReplayFast.packedGroup 6 0xb1c56a4da58b9217fa6d1c07d0012007c1938da1a0d60c926cdcd530bb136562d284fe9b1717241d4847307e534ae2398f669a370aac15487fa9a1f3de415482af11a5337e1878fa0997f0ae415d8952993b1f543e984070fc11ede22483d48f631454287851919391ebe3d68c270a8e30b23d6c54b0a9230823d5c84b0a1a21123d3cedf1c311e9650e8bf1012e23aa3d1c5070a2a144c6124435983a3ea460b408b811610d239ac3a308711bbe0a380c48db716a435386b9894e008a352c5b51e3a17d2175c2eb06ce0d4a30ac4e91ae915860428f548abf113436844c380fa09bc69544858abe01cc2b043978b6e126481c85d684cb41cc2eb404588a604e2008c44f07b10016008800504ca01040f0804482e714f42d6806b88963b8a014c39d0779009e2ca85ee802b18542fa400580220d1435c83970082009c352848500d2010400a800500d636c40b3802906460c941e585ef098614fc02f8d9a80530b9403584850082114c2f783731b21009e0088345090a1ae41cb80410dde05cc03586db0e6a366c014837302c2009a39ac48500821cd41b981e11b211cd603585ee8db70e5c3778011068a121435c8041002a001419287350db6366a39ac06b000a00a402f81610a7e009a36dc015000a0c9403584851db105ce3778485008200540028cc920ca05cc0208d8b06e612143778041199217ba35cc39701fe0104352d06503c2370a30bc5910b160ff21cbc011068600441cb804103c237ca0b9ced9064903267fd832280ef01dc064402980d200140b3805d091641a2013c1731b6100460238041002237240238041004e383430b8db10082011c0144617808e01040138e0d0d4a113420a8617209a0992352c0ff008e0104034816500530b946f840278082011c0348015000a009c1d984010776101c70083230d4a00a430b844b02d2059c14c87ae8c2f1cd430b46a5804e0ecc00a8005008e01041dd8e0106461cd422986178082011c35c40278082011c6cb8cdb19ba0014013805d00b615042f7804700820dc404cc3491c0100a602080471b91009e0208047008636cc06e80770192186430b8d9707fe023c08e80990052009c7008dd10d4a040c36d84511da91a963528041008e336c66e8d0e8ddf005400284490ddd1d2e26487398b460f6235cccdb0d71137e70b842488ff371c19e8dc884cb011c02080f981f238041a58e1081f30d1426f4045867a37ba008c2650e72011403480470082004407c8cdd1b92369407f847f1b2d03e6008806900821d2c19e8da31b8e03e423f8d948f3f1154248474b88aa011c0218eb88023010400880050b6216bc65f80f901811a8617086a08dbf1ac42ed42658e72099436f8015000a0c8c1e78dc48dbf001400a8265064a130c39c804106460f3c66083cb0e9509960228455008e010c75c873904ca1b7c02083451b5a010483a46df808e01046d280470082337439c8015000a1b7a308c6110bb51e7602380430b46165c1fe47858a960b0c7db426581f209923a5c4850bdd1cee2d3859b07f91ce602284551f311ae666e85ee80d701b403580151ed212e679b8000872f0d0c02380410d123862079c5d11f75011602283971b42011c02084b90d121ae47068e110692380402080470e72336c07946b9808e010434484b90686338470c833d1c0a1ce407944898d7a26ea079c49501e61ae42f78dcd0986122235cc015000a1ae239cc015000a0f44377c44b06451b4629d85ee8a0317042ef44b9808e010c2cf859507f10f7602083dd19a9122628087850a59121600a80050b5e16b41934265879e12e2022cda100820054002804504ca339419e80f90dde381a132cda1072e01141a28489090a0cf407c8264897312e48364265808209946e384b9879e1cd2132c041097233a40f0826489733b3400880051a3603021eec06d008200547b480498092337a132c04119aa334c2f740459b42011c0208015000a337407c804506961bbc70040458082011c70783dd0082011c70885dd072e383c2428da101f2336c66e8011000a011420a83e501821e7c2f782590e6a16a470084b9061a1eda022c79d0082011c1cb8e0f1b4201146ec80431b660ffc368826504c6175435586a90cb23a4c78383ff082a11a43d186ed0f491b46020804701f201ac0348011000a1b446fb8469082a0304140828d05b11b4615e846901f201140218011000a10541f280c104b209f436887390e963db439d479d8082011c1cb845f1c1d1cd600a8005064e14f419146ef879e1ae619386b906451b7e1e78327064603e435cc53d20d913762d683998a7a3a9a1cbc3970d721ebc1cc87ab0a2213741ff85b70baa1acc3108da101f2038436f4399872e36843d684dd0dde14841cc46ef8d721ebc0208dc10f4e137e19e8e0889bb1e741cb86b90f5e010426e85010f5614443778e1889bb1e743d68397008a010428286ef1bba137428087aa89bb1ae43d784df09ba175439a86a91f061ec23cec7ad072e1ae43d780410f3a101c82c905d867a381282cc3970d721ebc3ce84070082011c182868920b2176a3d6c3970d7241721ccc3990f59417602380410f5e1e9c708904d83c237c23d3c5110a2e14643d587a7209a1eb2391c44f1a151bbe1cb86b90f5e368420986df015602c437782b90e45368602380411b42369282cc6ab1d9f) (ReplayFast.packedGroup 6 0xf4a8decf9b137546ee1d0841707a510c60828430a3730bcc1b051b7a36e144c28c8c18a36f328428b8c28a36b03641fe51638562458a8d9c5450ae9462e8c58a10a363173c8d7c4a70b5146b65e282b5124944fe34686ad227d46ae09483d8a3530adc4bc474b81561d2a685c3ff1a15469e4e385d8a34b32fc44f51a39d4a17528d0c4a30322132a8cfc537093e146c264519d8b9a16a28cdc3850af1466622183a3228b00f401c83d89fcf14dc8a24f298a9a3f9c7948fb6a32f14e48b851958a4215e26aac53b1aa945de29b914506c13e967d2902aa2db151434e515fa2ee253a800d02b1117400433f46518ca20ac415c916c8ca3457c445464d8ca219328c9c15d02714646187830d17c94636158918ca16b0bcc85a4ea1847a18cc750518f861e3cf28c6c2b71311462e15989529317462c15882b71315462e4aa82b314254626049880ea30f112c246514fa29e19fa8c2c2b91101460e32986a8a30308f42df860c93bb16dc4ee4ec189a2132c18e8ec09a3334642bd517f8a4e15ea6a7cd4f0af545f61d4901aa2b3127c2e79158a2f702543e951798562225a4c0c2b7130145de1598a0ca2eb0acc4a051738566252a8b8c2370aed40b628b902c9e973d2c4aa516f8b8217f28b6c2b710f9222e43b82b3111544fe2db913ea2d715142bb5169856e22128b3c163091d459629385729fcf12742a685308c5714147f38572831718ac0c5515f856a457a8b1c2b7130945862cc8438a2bf0aec49f515d8646133a8adc03500b945660e184fea2af08cc89b5155856222528a9c2b9140d454628b89fea29f197c1e1514d87e60ff40688424a1033cf4840514b860212a28a4ca45057224328a3cd390419451618082f30a4e132246cc2b111b1450e24f851b0995450644782b5140144fe28485d6a27b08cc2bd513b85f20e041ae5139870a159a89bc19d040d44d64e58ad2a26717842e485a8a2631734281512f8462079c14a80e8a25b0abc44650d78a26145c51150d5a1ae4352895c5130a2e23c2894d1291816104c4325129881a10444214671890619c42ea51278a26145461551238d123de68918f789d17113c18d8e8aa24b1a3432a902aa2470ac41558af8a2430aac58d4793800a1e4a3b5c0050ed5447e03880d8a23b007400f81f500e60d8a88dc1611e1544661558b4ca1c701bc03890e299db051416b4ce599ca33b42f98cd6a15f0aac8575117803e00340605115855227ba889c39d00b244462018d830bb5443e15489f4a21b27c4855c2a9140d42a685482ab2155442e15882ab160144262d68ea6a20f0ac48824c7b8a9a31ea882c2ab15fd440e1588bc6a2030ac45e250ff880617543558d830cf2160c25990fd830e427a87dc3ab004543e61588b98a1ef02544e450f584660832879c5bd058617da878c15100e9360e22986ab0cb2360a877c3051ba143b62258ad0a1d70abc44950e98b9a0fca132c49d0b6e0992873c3c121cb197c33f4183830605d426550e383ea00841b14d9b8b6e366c809508f91320ad450546c3a11e1b0a870c403080e303a819c50d2065437e2018407182143762d1859707e5436e28c85d49e3f152c2868f1ea1b329641ca8a208b0f161c1df50d785720ac446f50d5913e0ad450850c9a192425a869c2b91215434635585d6a02b40541ce84031d7d433635585daa18b2b2c1b15095a18a425283fc3ad00fa0ff228ec51d093e433283ac52920fd3eee7dd9074a0f308c483c50cf8b76152c2fa50c7a18e31b2866c5c309f1432e5e8854b1791432615c82b111b9431e2a58c66a18b0ae415888e0a18715242a68c22a18315242a68c688fc7025c04a87e2a17f15242a68a6ca02b0e7480a50bd875a16a23d3c3fd07e6033421246898d121e9a85dc2bd091142e61d680d51df942de79e86aaa16b00f419341dd83ba15ea859c2b9114942c61c285769e1b3c341e150af85622c2a856c40307852b4e5698a0c904f025441350ab85622bf2854c9ed0552280a853c06f02d531ae2a38c6aa14b1af42ec50a385822d6a850cfd51f41427e118820c8f5b1eb4614509d9d26422a84dc51f099542662a48f1ea12f227415a8a0e8d8b1a0436285f6a12b228415a8a12a1270c74848c1a9099d423e35689baa11b19ec346508b8a963eda844c13b00e9421e18e837ea10b149c265508385722302840c6ab204541fe0ce84d0a0fb10042018c1ca0f71aac2ea5079833a08327c1c8b71f0541de157888a91a7282415a88968eff00143bf489191220ae415888d29123224415a8a02a0eb226c15a8a0ca0e727e4157889ca0db1704300506985561f3a826d04d0572419615588c0a0b3152474c504d93e20abc44a5045a06240e615582b9117934ce69884811a6540c644882af13d93f5615c82ab118d22de15882b9055622da7ddc2b10572236a7dac5b50b7227927c1cf831f5b0ad415488888e33001438c4fa98802100c5124fa193ee3e66157889a9f07222c15789e69ef327fc15489e89e3b223415789e89e17113482242fd87d20bf276fc5bd1e153b661c28fb8872f14241cb479987ba1e62079c41901e52d262258b489d7316bc8184e0f8a123eb2109c2131f6937ce20e8fd49ba3114c7914dcd85863bea045c1470115371e1af835d07460bcc1ec4dc58716086c03a4dc384620b9a6d9c161205136c61188f649b5b)) (q (ReplayFast.packedGroup 6 0x4a7a97fc143010a036297ec1451e2d0f761ee81350272013479a807f1eae00ec00092fb85e6008a96ad2d5162a101c59952d588064b5297cc36109420bcc26752f7856e0aac4b54955855a0aac4aa515d801600848ae52f5846a0832979c40310414bc610c81f48d231a441fc4f35804200742f18f171e6a01c4977cf6900014bb617f835a958f2b1c20692dca5d73d7c90683f2a5d308842b34af7870e0cea087c10f026604f404647a796e20afc57b479d8b2e168c3d3879ca5cf053423e807305ad1e7676b879d00454b8e22383b102264b8c972d20d08794b8e223929d08720d740898ed6a5c3044421c52dfa1620d7a96ecaad1562100c55d4fd38b6a3f4c78052ad8b9e4afc2d44c5da55a317296dc2c114fd4b661788feea5af0bc496552d5881a2c42969c5d121794b4626585a50942128c12f92cf8142008a966c9930806263a965c245048e008a950c31725414afe12492bea59309bc2d452c7933a26d420089b0a58b01c419d52c387524a72960c46b092145362e8832305e2453295fc24b00454ade2ba8f119e220002420c841107e10445f748418816100c4204e978b6a3a5a57fc6ab0d52196474992b70bee281c95782ab00522bfa00ac5b500290ef62bf83bca54302dc95e523188a20e8c21e81291e7d47c695091cc98bb2c2c1628aa690d347c4434923118b932de0008f3b196e04ca586cb0d0556284a95ed01704be091401152bb96d215345b152b98ba20eb412585a8a56f17dc95b85f498bf1144746802301460f52619c4550d8530566198c1518bd4ade87982c1150e115c54251ef80b23fd2787cf0f08492b368f78acca56b100c54151ed98ea2e0c5d08401177531d68f6840708062de2619cc3318ea100464b4c15880e100c60a52b382be124a416c2bf10594ac612685a8a55f2bf41628a98a55b0b0c1608a90a557035c77e52a98102020c2d452a780e205aa952c45107aa03fc09c52a3827e0b5a950c141026534be2298d2ea53f3c5c098529d888e10da94dcaf9071a2bea94cc16b02614a5e160908a940f281c4ff838d14014a561d88438a52711ac06b83fca523274416289e6a51f28d41c68a22a51b067410546c38d86419a945c44d0bdd0d561aa8ec6a5130dec1aacd4106aa3b4a943c2b7144521764008413142d1fae42e840708161faa42ec98f08261fb2423c85d080e102c423485d97ea104c42e526f802e49ba942c5cd09f54a0e1fc8cf307e54a0624d863a95eb16d42dc8af4a4ff07a41a78534a4fb14b40f35263a4c629e293dc49b0a6149e62858cb0a4ef47ac2ea52758562250a315c5b50d561b0431585d4a3bf16e47d25175a3be45d2939c5491f36408a934c30f24d149c62349036a4df001c06091d2a4db14ac2ef526b82be1a82934c30d17d1499e187830d17bd35de2268d770bf940f622883d49d3b40f474e511fa452447a932c4110ff910be298903d085d498e28a8a24a4c317342d486b9894a1ae2905c4a7241546fe18291bea4bf0c4c1ec52518a92494292ec5450bf942962da90a48c5318a4259525b831e067c01152598a720dfa92bc3ab094a467266fc30f229e337a92ac2b113b5494e28b8b78a4a3144c34b46df8aa215ca314c66f0dbd181e303816f0c51493e23c85fca49b067c12f46978ada1a5c33c868b1fee07e48d45125a24a46a2924d2490bb53a862dc8ea0a4971754924cea51fed491e2a185ee92bb0acc4ae50e5a1ca337a35bc6b70ced491602a8044a48704140995241882e3b52363c6c70bf148fe00e9232a47b0adc4e1523b830e097a8efc2b123bd12d618284b4a2eb45d45075239856229a2362c6c52353126c2995175856e261a8b9d03d0a61458e8ba91a893032604158917293032604504515fa2c6457a8d4d1a913fd45d61589174a46f023c1e1523592f60adc5005001861e4002919c133026a00cc0604e979d2e1762918c40f17f148be1a79012a2df151422a916ea45b086c6d2522b875644ca914c38306bd489e0d084cca44b0eac2d452238a9246f2910c34f060a0dd290fc2b31325487605981ab04bd486e1c8838d17ed48669009217806e04da90ac54921e5484e1a89012a4230e3c607520f8a9216f42fa520d87060d72905c1bd09fd482624f84cca40f14dc8a152058a6e1342901c3090051480602f81368663034419851ff8016008419151fd8062079a7e8c39d1fa147ee29381a309a147e618a84cea3e347c4434518d8806101c20588409f3b3e742eb518ba31a462a8fbceeb07e5421e229853d00aa421a8fac5bd0bed47ce24e854d0a6547c620284091825317e62f840d17f547be56e8401157547b68f68b969f533ea45128a5d080229127d4d1ef1f52103450b51ef9436101c51d51ed881a2dd2563cac7080e2ac2434c8691096100443047198e320ac43b551eb8b6a16e42db8aeca3d3128c0c884cea3cf10343fe51e587220e5450a51e3893a151c29951e189fe13e40e08564a37711448dd479d80d211f43ce51df92a20acc50751dd83aa0b9a8edc13f0265476628c8a1ea3af29cc28c8a20a3ab018c0b5869aa3a701340258136a3a3128c0c251cf82d604d288fceeb06be447c1fe51cd82d604ca8e5c5290a01472618180229ffb16b47fe51c785e60d728e2c391071a30a28c9c0ab2325470e2e781c3093e147c27d51c18946127c7f751bf8736) (q (ReplayFast.packedGroup 6 0x3c228d3c403234d4a7e1d4847307f94a76307856ca53319e43458f77252b46a40c381e9040d47ee29d82350ae9473e02e820ca34314fc39c84cea2ef06040fa51238b8a448a787c5211e1d34be02c8d2e9ffb17847fe50938a82424a83ac53f20e93b4629e8ed09f5b0ac47d6514388824c2289cc44725293d8629f931286f3110c7b0437786f217b41bb4227844e01d23cec4410f39448e20d85dea1c3148c2ef50858b8e15742ff5041883a3f227f3c03b06453bee2378490915f0ad44574d718a6e42122abc5571ae1372e10a8fb09a9f0b2c164807498b70b242ff82151ec91e7623184908f33112482047939a9e15ca3bfd0e117ea103462d46bd8d7a408a3a5c4571df51c6601b803b02611a4603780710ac901a62d685370a4e01a475981a109960a4414085a30b3a16942cb84a12516487412f8dc101424704941437d809a012c8e7406980da114c1b285270ad20df43cc806886fb14dc68c8573233e44e41ba40698a6e149c036845300d23f6c68c8573140e32dc8d0831500461a441be8467071242e414e46918a6e149c20e848d092a0554765437d9ade4b0403a406980da32dc22985370a4e4684503806906321e1c26485a307b2028c042871900450216025805106f901a60428a07084a1a44020806902d61dfc3c9918d1b951a46042806d140e32dc22985370a4e4684348919f099212843a58fe70f3940be026805108793f9e2128fcf20de3f9c011479d8a6e01b42298691233e149c65b84c909421d2c3ce8ed306e91d2e7af83748d2302140368a07196e14dc29391a1062a1a4424f85970b461d2c212829d1f7b03541fc8af707ed1a46042869100da14dc29391a1196e281c18a874b002e16b4817829c8d2314dc29391a100da32dc5038085062a1d2c21285ad0d2217347f383ad002e3ef41fb92e7000216a495f829ca213072413e46918a6e149c8d0806d196e281c04283150e9610943488fe781aa0a72348c3ad002e16b414e92bf0ba21a449694d45a57e4b4a3a5c023261e0336026804b00c64a62042c06d08a6149c29b808506321d2a042ca070e3201b465b84530a6e149c8d08d450992168c2ce85a5094202147f380231dae01340288063024a400a042c5370a4e351426484a10b4a168c8d0806d196e114c1bf804b0046026c06685370a4e132422980850942165c2d185371f7a0dd27f3c09b022603327deceeb1da60ff26a2c06d1a8a167429b91089a8b01b429b84531ff23512787c22d0aaa15e26a2c06d196e14dc29391a1062a008c04d84531e1e0ec40898d451ea604da787c06d0a6e149c2658a070b5a3c3c144845305a600042f74f0f8a4e07547f34cb78a6e0c748fd4a078a4e190629b864080db14dc293913d00d91e1e250831709911b862238f0e8db3134426584a106450616158877a80db14dc293806d0af5029e053840d08221b62053c6e108261e1a036c53700da07548a1406da602281c03684a3032206ec124818480db14dc29391231f7a029c228806d063e0c5c2d68cb701463b5c94f928b07ba3cee79d8000996f14dc2938237224601b405384510a6e16b494585e322ee32da891c1d509a101b65039301046e029c2938317063e01b419d929d01560f3c074912280db0c7c18b822d046e019c0368071257e0b5c971806d062e0c7c03392bf1dae174406a9303839a09f294ec31f046e1144144929ca5c7128c0c881bb0309281e0ea8a06a54b1dcc288876ca53b017c900813922ff04ec0b54a07846e029c293853709a2132c7de85a3053a02ac95240a78a6e45fc29b80a723f6149c11b84c9094216748f485ad25162b3438c8a07088e4b8a053c5270a6e029c2bd4f5b82c234fa7a8c39d0781029e05385270a6e16b47ad84c103ae3d44024928a90230b044084f5b814e149c29b85ad099616749454aff8a6e45fa053c53722fe029c29b85271dba08dc1168aff0346130456683231ea2006c38c8a071e1f4a7421e8471028e01d2503c98b2316281c159930295ff029c29b8527038f16b47ad84ca814f14dc293857b014e14dc2938edd045a2bfc0d184c1038e0c8c1788f0f229b173c27f4f0fa61a453257fc22d014e14dc29386410bce3b742d69143099616942cb84a11a224c3401891651aea3c3c89140a78a6e149c2bd85370a4e190422385e70b5a029c566898b15fe15142b94aff9dda0c8c010824d1a2216cc182918b15fe3c02053cfbd045a14dc2938641088e00340d1803122860a748b28d750ace01c405380ff2245459629b9164959b3ea415891ec958f2b1c56652a1863e4a8298bc3a3074e3c5a98ac45123a602ac8ea5313894606542654183830607d2988c13b1e2d3e5e09c813500fe3e5a987c03b01814b8e7e792e300454c362b9838b0acd1e9e3d38bdaa5370fa468a515d89464572181c3ab06050336066808c940f281c155929b160148962e892248453082c106822903e94bee09c813501424bea985c2a912794c2622f8f66a60f4b7c0005305862e0e941ec53039e021aa4749930305820aac783894908ae251a981c2b1127942f62e690bca5f70134011515d8a6e45728e7c063239d466e02892fa8f3b168c2cb84a320360ff47df879c9fcf3f9c8cd8362a05f178c95f902e93cb0afc4f2529582264a52980c20f03e140be1d4902ea53f3f9c1ae501b9e1e406a053c009014e) (ReplayFast.packedGroup 6 0x4dac3a38d991b1e012c02682a51b1136661a287529b27019c031912308f91d1e0258d92836b4dac6cc936f036a06160c2873f850618f20dac61300c6005c145829b01b236440e693731b1e012c6c98051009a0a946db8dbd1b5e0bbc131873f0e8e14540da53738eba1d9428a8752a6df184c9b7829326e31c9439685150e354dbe397828d0ef60a043b3804b0e92367615f8d929b3336646ce82870c7936460258d909b1f012c0278d8e9b3b0194031828b05a136663dc87c31b3215443e285150f293666025804f1b3236742978d8e9b3301440258d98a6db0a946fb427180ca018c138536b8096365a9b4c7b90a161e52709c3a9087d376670984d91bb13b0629e8ec0a6cb008400f824c896b0e6c2c184b5266d4d7e29e84c8a66b070c119853b0a42079c14491af83c60832568c53b15a11ce622783190e723b428d1c5e10b8e46ba7a0d1a32055339628b9340843701642a0823520223a9c0a78f4100de01cc10d847d23f60794672501986fe0dec182834f203143c60ae80ab1f0d42461ab8461086d3ce629f8f38a00f14fc18f90909ad701741054d618332081a68ec4730e6d3466187902a98e30d3c93d4c1188f21c2e38585fc8423084427d48758cf212da437c40708161ff23d2c2b110610eee0b0848e876f3584258404380860edc0f281df1abd0ede0218ce703c2334a067c47919f9010e02180cf0b6216ac2d78fa905564b52021c34d0f4a0edc1ff85050b5e010c1dd878110dd010e02185050bd617a42468d19092a21bc233846b08be35240af804d00361e0c375935f1a3a041c3a947a5819e0edc1ff85050b5e4d943d2884110df010c2f585e9091a346424a84671f611e962d685af0bf3101c9b440cf876e14141a680ce890316b42d786ae819f401c04785ab0b5e16c45fc8a25012e0254479884b07fe010c2c585e90b22033c24083f3071215ca240c0710bd23b2a067c3ff008617a40678d1921e1033e1ff80430b1617a42c883f7019e346403a43b787fe141404785ad0b5616c443787a5200e21d41dd83b7182230bc5128c1d0f46025c4798c71182612041ff85eb0b5a162c2d785910bf20fcc1fb8d6b066e0c9c01b80eb027117e61ff80430b1e162c2fc90f106720e2c27c50f1a1e201d40a393348bf316ac2d68c1d0b6228942c7858b0b2616bc0e084ff250a0fc4110855d04fa30ac60a8abb163e126c11e85bd058a17e2638c5eb26d530463d2887510de0ffc2f585ad0b5616c42008c1114ce323c04b936b1249304643a85eb0b5616c428a8a79192a025c9b5893490eb16b42d585af18e11e962d685af0f4a21d428b851918c11e9643783ff0bd616b42d785b1080e100c6088c0b26d61e92608c5eb0b62435c289809711e230449b5c15f092921be2d6886f26d6101c20588490a26210a9b5c5ad0b5e21d49b4c4130a2e216243ac5ad0b5e2fc42898bf690df16b42d585af10de21d4638cc6318e214545fc4875812a4da2437c5ad0b5621bc43a851510954da62d585b1101a10245125367921a025444f5365811e17ac2d785b123a61b229b1c5590ae94d8656c8c90a00f023c2f585ab0b5e16c48e990070f41010e2c585910086011c1fc535f8bd616b42d785e9000e01441bd8328a6bb372c2b953598b9e09f2217c351085d3e7624e85470a1a3e729a9c3672025345e9ac8833051a4d4a219c5af1a2d0bfe17f843306c54d6e9548022a6b30aa441153578dde10da9aacf3d20f52b5e0058ad6a6a7200c9a8c2ab10454d3e29f820ca69b067429f84caa697113c18c83d29a8b3514011451b8aa2146c9a4c5370ae5372e1c58dcaa68f172423d8600a1030c2428b9080a5db0ea497653458742174406883f88daf16bc2f186d6a0cf115c833506588a24192016c02d00bd4d0e97782f300013b0e1d08ec28d6f0e7424d830f09620d4435b5341a05a101c8d1533f9ff6112420a933d80760f4a299c5490a654cee1c5932aa67314f4268533788a20f6299ac5eb026506d626d81b4a417173490587ef00454cce5e78b05058a2a82998c4850ac60e2c300532f843607d2742cd4f0c01396618584b09caf3a1472b84d71cb13a1626d84d91d094cb63dc870f03121cba995c2210ac94ca62d78f74a64f006c192410980f20422992c115230b00248c2520d92a247361558972a30b007c192509b8042007c12686a69f87473409e81329dcf00bc773464d805e03022a7c2f324190cce26b83330c9a153a4d4c49f2135269e29d8206934b1104231843892f7110c695406d92f626a403689a693470ae44a1406d92f626a47e189430a0a263428b85111346269429b86df00da461293ac2ab12c925ee14b897b24ea3f0e7e1829313513f0e7e189a50a2226327e1cfc30342481c4d3c9a70a3226327e1c9a30a2e26323f7c4a5066e13fa2fac5b70a9a17d22fccfc30bf11fb699287ef08061fb24dac9b1136a10143f953258822102c4d653238a96143474c4ad996960b1456c532183860b6a98fc5491f4a0d9c93d50659d1a0f4a44ac8d5051a419444a531d875a0fe294ac49b0cde1a0494a84b2a63708d4173505f8bc6417a8fbced323ed4c6601e919aa62711cc961530d85623ea2984c6790cb212dc12983c0a60304ec08a52e7827a03ac0b3473588861cd2971d2e304f9359e2288d66a5c70af485252d38d6640ca4e3c40d138e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a62177c2ef0192012c02686e902621b8a374c24f0192005c00387408dc70ac415b86e91f821b8a3a4c051009638b2177c12505de14643a482b90dd50216227831901091d2612780c90d351d0634d80ba85df032412782b90d361bca064c1250a0a0bbc06487270e821d243c885110f7a127c9a682b70e191d260648741024a1ed428b87908e8f1134771474185de032439381250a0a144c28c850d0f121e3424f934d056e1bfa393c1250e5a146438d445d8a7e41e20d6c1ad0e4d03261778063019205ac7e0845d0e4f1bdc156871488bb018c064816b1f8206b615582b70df5032639f82ef035a03242ba845d0dab012c0278cee8aeb001c00c8668835b03241778007003215d413881ac8aeb1cfc177804b009e081422ecf95056e0acc38b40c985de005c003850508ba058405d863d0daa08dc29b8fdb00ce019400d80070aea159c064919e8dab14dc2d685e11d62409a22ec06302ca14dc22685ad1dc614dc2d6806302ca1134033806500360b5c97785ee85df0bbc03186c902ca05ac22691d3016e117404786d50e4e0ab414386fc88bb0bbc364806302d6059422691d3011e02dc36a845d055204943b885130ef1117617780630d9205940b5844d23a602dc807808f0daa1174393c2ef0d92018c0b58165089a474c04780b705521b56092874f0eae1b4c3ac86d50ed227242db875f0d3a0acc2a886fb201e4dca36ac7570da63db43ac46c984fe18f235ac2ad0ec91a3e092870d0a261c1a177c06305de01348a1816685df111c7e741858dba003c025801b002e001c00c80bd0182111c97d4125824a1d9c1778125030919a611981ac89e30d448b9842a824b0494003801b0032005c7f784f10cd2001c03182970a0a0a6c0b5804b009a04c400b868f082e1b52334c29b0b861414334866b882e177a334c4f1052e001c00b80bd01d20a4c364806302d2367a278c505224613c2325c2330ae914762a08ea689e3098c7f884d78dea0abc3b343c580ca018c16842ef85de40347e342ef9fda1d9a0c2c1850e5d0a1e11982718096013c3be41b585820b0c3984125836a0a2c0928287068e14143e1870f05de1d9c0f5832b04e10bbe14381d11b2109c613887bf0f86019c032804f0ac61f142a383c51cc10a1e13881b500ce019402782ef050e08dc11887c30f7e1d9c2b187c50e1e07ac2a38ded1cc2073c1e2c4db1ca90bbe0da812505161f0c17782330e1e1d9c0f581df1b1d0bbe032804b009e0bbc11c4271836a04942829158836b049428281b504e218f424f934d00ca08e40ea920684e306d4032804b003207140ef83c50c7a09c41b2804f0ebe1d043b987bb0e1207ac15f8de4878b0494199c53f0096013c94642ef8a7e4a320dac365036909c66cb84db1b1906d6025863d05de06d43a4877b1b3a1d9a0dac12505de18f403280190a0a06d413881c50ee61d3c33484db06663752138c4d709e106d609282ef002e006428281b504e217042808ef70a3a127c27f81c9052609341e2451d9dee019c03285630a6e012c02782b304121bea138c12505de019c032850509e2159c138851d0a6e15d2138c06500ce159c00c81c504e2376228ec06500ce159c3de87c10e821eec2a482c31bfd13c603380650a3906d609282ef00ce019428284f10cd206d428ec51d0c9614dc2b241b5836a09c43dd4669809e01346f4936d1b7509c626d82708c97127c2e184ff039241c2278c50509af3bdc28085c100ce019400b8019052609341e281c920960cac2b143c59fe616b4032801b000e00640f381c509e241c490485a90a7a0f14191445d855a1bf21a3c04b009e1ad2092c12505df0bbc1a3436580ca018c22e4347868e0d9222ec63d05a10d9631e826286a7166c6ca4347800e0a6c07442ef85160bbc141877a85df0a2c154876684c73f1c3b3412584c60494177828b26d10cce027804d1ba60a946db42ef85161efa131c12526d6098c13884db0c7a1dcc154875e84e3019400c81c500c6013c0268dd31b6e0b6c6ea863d054a1d3c39882c30ed1098e0328019038a0144027826305de376c1388de309ae1eea177c50509b61efc28084db0f66014400d8007009e105c3c68327068214546f38e031c160bbc297833284c7098c26d87bf09b60a5c149877305621c9a131c0650032071428282630f7e140400d8007082e1e3419383411bad098e0328019038a17c41318ddf0bf6013c6e9804d1b6e3754152801b000e1d4c285834706821ee46ee8dd7082e0c9a131c04d1b6e01446ed82ef0036001c214845d0cd619a43258f71065e0d4c1a08365064a375a0dacfbf00ca00640e28067009e159c0da826304e2136c3a087c1058a1d7a138cdd30a5e378a131cde50a5e37fa0dac065003207140288df91b6a376c72b82630e8104960328063036a1d1c09285cf05b5049609287951b0e031c802850509fe1d1c0da806500c64c82092c747036a01940318051009a14140928d99087d04960da87471b5e14146c986dd0bc6019c032806300a2013409284451b7a159413884fc9b7b0194031804f05b60b5c1438fc10f721e843cd87c30ece1c3c18781eb1bcd36be032806300a201342828441087a36662cc85a3264213fa6c9c6dd0036001c1934795836a4dac2828d93068a1e526c4c3a1082a0fe26c3cd87036a1d1c03280631e5d361e0258d868e8f) (ReplayFast.packedGroup 6 0x3bbc00580ba9a37353c9a3855699df171c236887d8ab617f2085c10b10fa0aa443d410b8566042a66fc2bb055e25d23dac3830f69011e02392d68233045408c8147086d329e01d9117064d31fe005801d017931f600e802123fe3b041934c7b942a0c3c50b4c5d8166028435c4807807632f2335c66b18ba024c04b880698bb216c0488a3e98b3483c798902a96cb0dfc222836306ed2d4e2a491a88e7b1cf43004b0d81ce188c9a380d895db0afc1628b8495cf04d40198132959f018c0b449b5810643ea4c4c4670925242629d86d691334d5c7e648699d12069c3af4857834e4af240dc03300b91db60d385ed0eda3d1412f47b18a0613fc2a285050d490fb61f687b11036145c2888c9a90371ec440d8ca690831194369482d8b16165475e481b89561ec493c4811889e105424a848d0aee05046bc44cd9d1213322c2c6790c72161425947ed98fe31ec63e47e38a76066c87a422d845a4d8a3edc53b0fab08d42bd47c1a596097a3dfc30f09611ef618d80108f77129419b84f88f73150410647b585e60d8a3d9c2c719ed1e9e58987a385522dda3cac47b25551e4600f800d01751e363c68093012a22723c6c90b0122290a3c4c1471e2d1df699d8d628ef70e8c2da8f3f07b20ffc1828f408ef30e849a5477388323b523b6c317063e0f4495e4769848e028479647658bc2347c16b475f8a7e133a013c58b004d1d6615689f08eab0aac5a941a5834a02e412f474f8a8247ba37bc53f033a26a221ac36d23710d1e1a386f705860b1440e43ed886a383c3d18c2e87c303bc06c83e107da4b223a6c36306ba111421c44f389e613dc2d44749806203a23a0c6a71f1d1cc66c281df1c3d1c9e7b983fc8e4b21a438fc841231a104c20688568e2f1f543eb84030fc11c5658682a91f011c4e1558afc8e23102c2088c588e1b2cec2028b508e13262415489748e0f14ec1198d608e0b1b3c15682b313cd1c0e8518bc48e034ccc5b282bf15d91bfe5738bc7057e2d7237ec6fd153e0b1458146fd85860b0454446fba6660b0c1608a8a8df30fa41ef85a88def0d1c416883a8de71fec15c87d0868f0d1c40d46f198ba1e9a375c2a912cd1ba63f689b48dcf0ccc43146e581ae1b562e883f68da7111c97046cf85620adc15589608d97346c40e82b10ff11b261b38e228d6b11b467e468f8aea082a0acc159092519ae3ed8909012a22621a3c81110250cce3f1918911410bbe1ce8ebf08550a9616192da850f2b3c59e82bf174506d62e2866a824b0ad415488b881930acc15a887e80db2df41548b18801f03240da806d050e003c15286fe801f0494288800f019206d403682870a0a0ccc17782b30e110cce2a89348801f003c14881b5019204942e98069050e01b4328432987424672177d2a502490a1e31e80c91f8209fc0d641b5824a06d428b82870dfe0adc1778125036a145c3b686c90e350bbe14382a905661bea0c2c0b703090a1e14380c8836b06d439282ef05621dc2177c1b50e4a03247e082b70e0d06d63ae80c90e420ab438340c9819206d419986b50e1906d619981250a3206d41568752854b0acc3b641b5824a146437f418588a2474a064c0c9024a145c28c87b4819304943c885130f1101b61198346801f01b4007812520121d92036c06d001e0bbc393406d8192012c0268185026201b48078712830b01b400782ef030a1cb480782ad0e190616157806d05de0324092804b002e001c02685050a3214340c280bd01823f9480781b520e20ab438441b5834201b20c2c71b016e1baa042c53d010901b6007812526e60614289806d055e1bca036c00f00da4dcc064804b009a06d20c2c00f00da4dcc064804b009a061437881b59fca1c74156868e830b003c1579372814f0e7404983be80db003c1779370801f06d400783290e420aa437d400f836a003c14682b30ee9003e05380070192012c00c800f003606d497d8453009a04c405b8185011e049403682a5055a01b405380c9036a0494194804b009a04c40478185016e001c00c800f00364bec22982a905490ca63908748854b001c00d832900a2013c3ab86d30eb21d543ae840b061e337c1a88e5f030e07e436a86fa80db029c00380c900960064007801b036a4bec229844d009a04c405b8185011e0494807806d0eae1b4c3ac875b0eaa1bec1ce8fe906a2195c32f90150cc21acc159876908563ab43a78455204e1cc2036c0a7000e03240258019001e006c0da92fb08a6403c226804d026202dc0c2808f024a0ab4381806d0d961c1438083511fd20e7480a86570cbe1c4433086b308563ab415484550df2409c37e41b581921a6c053c0c905de029c0da86e5054a1c5c7e082bb0ded0a9636e871f0d9e1c5416e82a51c4906d606480a70d921b9c14081b4854b06140328063009601340498e3b054a389c7f082d6836b019403182d11fae06d43748fe10ed11ba6032806305a23f5c7f0874c8dcf1b24712874f0e421d240f58774814f029c3a087210e921ba415686e68e930a3437e4741814e1ba415486e68e43012c027853b1fb11c76025804f1fb1029e05382ef01921c8438e872b06a21d22374c2b505760abc3a7900d0df5029e05386eb055e1d4a053c1251fb6029c06485d30a2e1ba437882af0eb91ba629c8fdb009602142128e2e8dc7068490342ef85720bba34cc04b009a)) (q (ReplayFast.packedGroup 6 0x145c5d34e9d95ee41ba31ac8b50c6923860c6819b004522d645a8e9d11c13a9e0be84f30386093274ec2c5114939861d08f6e90c321849b3809301222912430c8610fc2025c40642c185860b044e749e593ca27f2046c08d0d71395e86b9262916b0b0415f88b49cab34b477881149c772c8c2018b249c5f09bc1fc4e2d8a524d32713c3a908e634ac2e48d3507ed38965e182a916b1388e15c88d09c3f0ea42398d2b0b92180489981451a59383e37f8f049c1b2f0c1588a648dff0f9c69a8f668dfb1bf437f4e0b96060ad44614df98b36164c2d085a722ed232683982ab057223226f6c5130a322c5c15788ea89df11e42774de98b4a166c2d085a7030205ec99784fa8ddf1bbc98084928233046421e4de38556294255fc5af157d30f61ca838f1879027e04f80af0045375e2dd8dd68c9714ac3254b0d80fa2c326eec3011db10ca62d783289b03061498a482d889620b23bec5e10ef9344e2a0905e8f7717343dd40f781ee1a52382c1f70e0933f6227925e9977110484840e581ca3b9a4d3c235134d1fbe20c934481bb17343f7407781ba01da65cc53b25e92b4e2218d8094ef04ac40d40cf8b92033a53ac3a1267d050e0a18f2694e717842ca859d090a13fc1c485e31dd64cac00046e187521b82114c53b0451108e2118f7a94d70b249164a638ba24a4a52cc4a12381293629f9156948309248d842fb85e20bec1ec4a3380723bfa510c44b09290db601b82f306da0c92506c1451f25026604c834320b9026604c8e0c88431124210848c93ef02d405186b8929f48ec25b489b861e100c9aa48098bc6413a395d0b70bb5047e08f8ad28da3105c07342ff8a7610ca08fc11f05fd189e1628f1e89f30474850429982ea4cba10dc47719f904862f08432823f048452c8a21023e290410d838d1465047e08f829714e9047e14c811f14c6145c80f90cc823f0a6465c811f0d563c24689411f8ba60a6465c853b0cb2198c3688a330c4e047c27c8a768da304841c68a588c4f32e429d86630cb20a6410d8a41203e298c2d6811f14ee178475390a0823f16b40908a590be201a444d8627088a29347e8811f0dd9086e0908cb90b5e113c48486d10c4e086c53b429982422964206840f053229d2368c5e10da232e227cc5050a221b7c53543bf893e412c27c821f07150a6614c880885ff29cc86c8121824229d414b8fbb077e11340908ddd14e9048609082ff1975119e7cd85d685ff0bfc8eb84668e531134779438b87161592233c12108aa1ca43958489057a27dc1608a0d1f32058417382ad129e119c235822688cf119c0904dd9873a1bb4216808f2485355e19e8dde9a271bdc53543bb889a0eea619c407240504860908c331bb20bfc5398de3092130ce0af90288243048452086a58892355a313c6a511360aec2f78541129d048617f8a730242378c246412190120bfc5398c3314ee0ffc6898a330896124420d8a75144216d486d86ab0c4e1964090889b077f0584569412181260efc376839b149a10e408281209a270bfc6898a7298670bfc5398c331bc7112c5198d13871e2882619cd131866344c1ff82ff14e633dc34e879914420884520838f146637a46778de314d6197c9694de98e521cac6a7903f1f75378e1c28745149a00a4182830d06ea14f45314d139a2612326edc4091c8137660b18fba9a2711347d04c33883629d217fc2ff15a5204620e83fa85ff428417f8db2899b064426646a59136178c08b89f7020e293231dc44b09210bfe51082ff07fe379c53a84071022290217fcddb186615cc28285771bce29d4394872b1bb21aac33c8527046614845318a2114d6126431d8a330962112c182830d1a260dfc520838305fe16bc1ec86a508b23c842ca928a9867379c53a84550a8a30cc6f183ff08d237a2619c38b0a8a11346194de9802a29da619cddb0e521cac2358c330a0a15ec1178fba986711a453b8de7186629d26f1c5451bce29d46ed84550e521cac24a8db70a0a11a43618a7690231cac3948ddb089212546db85050b5e379c53a846908ce0e8453b83d3137629d422a86a91d263c1c15e93430bdd1a962248de714ea376c22a87290e5620442b98db70a8a12541ff8a211bc629dc3c986a50a2e298c18c919e9023376c394872b0892117c1d08ffb082a4cfc9448db5092a04ac1898f491dd2204430a83f89bcf14ac8914de388de155a6efc4990a1613826edcddb08d229dc29b8a630a7228cc2f68a211bbe29d424a83ff082a42045204ddf8bda377620d84949bb714ec8af853b129e058415d889a9bb3408c65dc46914ed32e64a782ad13ed32c629f8231226d32b66568cb10a9a32d2656c5490a9632b2659ccb31976151c65c4dd7893a15342714dd588ea1b4a6e9c5ab0b8a4bb42d44dbd894e07d26ddc087049936de9ae857a9b6b113c1e94daf879e329a6cfc3a3082a117c8a18d2905e634d41fa4d9d893e46726ccc2ab1281365e9b28d149b2b0fe403e9282818300ec1e78eed0181364e29b84ca9b2308740e2487f855e21fa261d09d0ced052e1a88e9d0a61039e1d08ed507a600ec192801f05ee0bcc17883f307f2052c0738f5501b2130c0008eb89b1f151468e4975855625d26c6c2410c651d8611085fb029a3cac3b04d8794f20aac5b64d85816a0f3c8e44761844205343b0456f8ade17ba6b1c7910952) (ReplayFast.packedGroup 6 0xe7c001864f065d0a8615084f0876f0e741db8c2b184a126c21785050b66151426a8dad23f62aec4ce8241211a3faa2d9c49b06a213c493d84550d1a409c55d82410b7e19ea217c49b073a0c3c815842d0cee16cc2e5860d04822aea1dbc3b70a0a1424610842f0a8a47ec8c6442f86a20c3c93d868d0cb60a54014840b10890ede1ce842f061e308424c85b7076e226c1208c0f0f662ada298cbff17e230741ce8c1906a214c460b8551206e36b45738455156610ac33286ad1f3e14148fd8fba8a630d441ce8c1d093a16dc29885451b5a2b9c55982411b1a192435586810a6a07ac4ca85d50a0a47ea298c35109e214c422a868d204e19ec1208ab28d6f19843d1866100ee2fbc89b839d184640dc22a82a916fe0d4435b842b0a0a199c36f86810a763fac4bc4c299fd62672611c30f05522e0c5bf8b7d1d2a14248f6916d180b0d447ae4befa24e1982573d07d0d3a302a330c077162e2c445898b1f061e0e7458d83510cc22c642a8903723ae11540148ef508551986284842f8b9210b2150c67b08aa09048138aac84cb0d44187839d04ca141428083ff0052197432b86810cc249ec8b7842a80ef472403b4265861e0d4435b916f1eb901de03b8bdf17d22c3c5f38be517ba2f841ce849b0a260aa41558b73142a09fc55585b91b1a4342083c24104c901de03b8b1117da2fd45fb8bf117f20d440838bf305522dd424d82af11ca2b9c2a282a1085d2b9e5fb869d0c8910be217921b08aa36cc5f742a18f022dd41558a170b620abc4728105054219161c88bee820f2fdc89f901280ef041c03b861f85520a8c5c0442d86a20c3c30f42a385560a345114077864201dc08382a3085a1e0c603851305520aac1578b771432239c13f8aaf0b72226c5fe845b88d2052a216c32100ee041c15182a9085a0aac157845b051a395a22dc30f0b8e116c1a8861f8d6e41bc7ae445b800a171c3c78c2b023e23bc2d8827f156e16e444d8c0f19de0a8462d8075028e3a12216c30f16fe2e0c1a885131eba1adc2a2845520690a8e1548b7b05560a3450e42a1800a1784677844d0bde05845738fe51a9e3e24173414b800a171c81a8cef0c02088481f410796362c5c5898b1d163e0d44187839d0a263d74800854523ad01de1f6852d08b6041c1878077180a30a46178c2306a23a547ae916d21bd01de1878077180e0e5c6004077861e052c1ce80771842309435b9001080611541ff82af181a0eec4764077873a0c3c2f88fcd0542391c03b81431c89052e15182a916ee0aa45bf83510859041e5ff8c19183a306c60b839d06a2151c6cd849d1e4e052c1ff907d081611540838c0b10864acc475445b96362c5c5898b1d16320d44187842d8a8e3d7203bc67f0cbe19dc330839d005210b41e080770c3e191422d520385522e028f7d18f2199475e34e92d4a3930a5c8e0c2931ef10a8624c9061054219da151c2a916f90a8615182a10c1a39cc2db85bf058e2aea8dbc4551b6546c658b8b1f14fe2c542dc889aa33f0aac50e519d963a0ab44cd518d855a265a8b9d17323130ab41548978a2e7258c1598af8a2834504587515fa26e2c428acd127162d455e1568990a2830aa45b9513785522dd2893c2a916f543ee1558a18a1eb2fe49348c1ca1e7118c24650db88c617f286cc30f16e9435e2e48f6725fe3c1285bc44107fe389a851c51d12c5427623983f6899b00142665091a62204e2844c3131b69420600280b3259d416e00e93108ea3069c10640058ea20014146905aa0f311541dd506f88aa497282ec0b71ada169c99b5015816e35b42d383d48d8f16f416286c6a013402412f500d88923b8a804c5a70f6d401605b93369e67110c799456d8a8e15b2233c50d08cd3fce29f84329fdb117c7824fe9833235b2233c5b70a8e119a3b5c0590f711d463b5800505521d427ecc53b1d993f46224848c9f9b126428384b09f8f00ec90b488391060ae44a84fbf995a39ea43fc2ad10fd3eee15689949f4308646fc4f9d9f3a2c3c1c88b1c9f3b0e341ca8b2c9f330aec45c4f9588a20f6a73bc54706cd396e73d8e770a5e396a737c2cf268d346e68d8d4f1b4915ae2b58e6e9f2705ec1034cb596da145458f4ca3a36e328c8938cb49f1f01348444f818bd612324b3c2ab12cd3d367a680009ef70f542f384f29ee70c9c1918f718a7a41c27b7c2ab16c13a1e740833d1d0d35162e883f920de167c2d38d4485df0d441774f6d9d1a0f626a2d2251a893d1604f83d69e63178c2d48f2f87620ebc011408d8b460232795c495028212323bec77d00013c9e24e854709e13c862db8f9c9c4745041588e229d3b0abc155889e9b8b0ae453248b5809e371231ac635116a23321b3c3670a613a5628485b71e81354e7488e9521e5337e8198d5323c5264e74e8ec48083101c2018992805f0104017935a8fbf1e343ef80971015221666f88cb055a22126e5c14901b132ce2ff8dcb0c0104c60988139088e4bf2656ccad19653c7e2d383a5074e496c6b64f09861e453c3df4f078b36169427d4eff833a1d7a77bc50b09323962779c38506b93bc616690849dd3148c0da4ee78b920bc4277833a8ee70e843b984190fde027c17883d29db30a945904ebf8a421b7a75ec13f268d3ac60039326921f08cc57f46e788d61b92199c04b0409024619986e7121e02445234ead96ee))) (q (q (ReplayFast.packedGroup 6 0xc07785c1043616ac2f083e1088a0ea42398d1d20da40dc369843f1bba44ec1ae8dd31b160ff400f841f04f2372a1f0c077045e0f8400146d3828a04541d88e548d1b0c3c471407781de0a5c11780ef0006111c03b85e115a24622077c003045e03bc22285390bc23b3403b842b000603bc222822f0a7217843278ecd065e01da1f0c4730da503be11780030bc21a3407783a90b9211cc0678d1d0c0240dc16587830bd6395421f874d208644ec00f8d8b07c20ff2369d0370f0503be346822f0006111c1d485c908e64c4c81b902722721b4c89d8f051b1603bc06c48459fb2467a346c0770d1a1e3a3d1d13b087d1e3e15482af119d1e0e2e48e0f1c4d1a36346918900ed1a36001822f0d1a111c2f0853b0bde16442c5847326261b4c89d901b0e791a36117807700061784346855f23111e0600285cb1aed1a360028fc508c6162c6bb422f845e0a5c3464753800a01c481f468da38208ba322c5411dc50a3e1548b82845f08bc001828f08e600142e48fe10e8a3a122d9d0ef1e790a3e001822f00ee46246898f78845f0a3c5fb8bdd0c8a0a3c5fc8bf70d1a2f7411780770006118c38d902707fe2ab42dc85130baa1aac3458781055e23945fa814b09363d0473b8bf2851f16cc14782a397d230bc1c88c12851f16cc117868d00ee000c15187530e4a0aac1478fa88ea7144c15582af0d5a2854471827f155616e45f285d50d561a2c68e93130a8a31c22d9c22f00ee16cc151471b888243ca35bc57d0b721efc55545b38006118c117868d00ee0abc2d98db311e516ce22085b308c61ab46d988e28d5b144c8f7422f80ee44dc34680770d5a0aa45b98b8323da08bc2bf8b788d5b01dc90180030d1a01dc7e2846305520abc5b9822f119e0c3c5bf902b0cee19b40a58b7d245e34a234bc0a91f0d1a3603b919f00ee0aa41468b7a8d03160c3df407780ee0a5c8e0807684cb110420d90f280ef000c13280770a72417c4f482b712c6193c15c88b880ef000c58b826500ee2c7c5888b0f0d02118c2209037204e19d66f990d680ef2c7c33a8077161d19d6588830f0cea1a0658a92d50afe142458c85511a3915fe187889b0afa15fc44584b08ceb118c22090f3206e0ffc58c8e951635099658f8b1700062c7421682650cea1a0433d8a7e8d03111458887530bc216e434089e9056e258c2a082b90bde22e402c868d21fe2c52346c0050b1616442318cbb1d091a0668989631636363c34b467584ca2c7c2168b1100062c3c33a867b88e6409a33acb1f162e46c453f84630b7219941ff83bb216d19968c7907a84cb3de457c80030cca344c132466596222c3c14086648ccf102c8f74665962e0c3c58f842d14fe16e47d28b1a8cc30e7c45c42a1852a1c920f8d2d5163d000e0f880030542198443f8003054207c433085390bc2414c197466192c63e6429c85e120a613c232dc295103d195615788f2860f0aac51241f1854207c40028fc1060d193e2f0851d0b1608cc0bac76b202205d4325c1f5265e08642ff443180b234bc09b834f086119261588a1c8b670ffc6864531855e23c2197c2ad1b310a861508297065d13c615b89e889ab3e44099442b855644b21cfc2b913d10cbe15085ab0006178419782a923120abc28e88ce865f16ac2f08af9024a0acc85142a1800617841978b11055a0aac157898f142e0a84472432f800617841cf832f08562c7a197c42d065e0ab415582af0a26266c72b82a1225510b658b851316390e7e0f880030bc210b41cf842b855a0aac157899d144a0a84479439f800607c41cf842d0bc20ab415582af0856264450c82a111cd10ae15782ab055a000c2f0839d09aa1c6c4a0888d0a82016428e858b0856444450d442b800a10aa26ac27f0b620e7415782ad0bc210bc2dc84d51332126c6c686ab0baa0a443f544d58b720abc2f085410a3a01ac47788e90936100c6c6907a885f256c28e88a6885b2c7c0028b13073a1d4c2f0828d13d20adc15c89631172150402c851d2222162c58a842b82c23c2c038846f1d090ede147881e873f000c2f08b17065f0ab415582af132a287447582a18b6214720f8c00303e20a82188c54100b2082a0f8d1890a8207c2150c00300ef2be403b854104cb0acc4b1423f855208be5c08513170507c62f082a9055e3de482988ce80ef2be42f08f7920a60492001c003052e450403b915e820f14ec32540778006456403b87a304ca0aa45bf40779626099458d400380ee000c5ef8b0f17ba07c45b981070aa20ab46aa898c820f08fc1ce8be117d22f8c24c85090b6e2f9411785451b5a041c555423f848208fc555827f142908be33d860d0d1a19dc8d48ff703d207ac0c389a7131907c61548b0e800701dc19086610d6e14c40018551206e36b491481f117da301c55785b9045e14148fd9156845f226c9388bfc83e31544150903708aa15441ce81f118560d44217842b0a0a199c8fd8681185107c61ce830f0c260b2481b84550aa236b4117850523f607c41888351093610ac72f866503d6256c12085b90cf50c468fd82ad133108be0028613059615446d685c7085a1e3c55b85b91136303c677822f2329000e00280030f060c1e0678d1a800714c41db8bf917e614242db800305430ab46aa898e80072fd424d83510a8a301493d830706221a3432a86751eee1384271816f0542) (ReplayFast.packedGroup 6 0x23d659082af11e9212e7238a7e8f4f2ab420588148d6f0ffc3948ac68773023c1dc4431a0f21222134c28d04d10ee6229843084d31e3c11f826905220afe8af82bf08160a3a15fce95105d09a68b98003054a0b4c1348e790522109422681991c9e45648af828f0bb60afc355808f0cf23cf412f84ad077208ec12386330dba016435b426980060a94169826910790afe2ed86ab0cb21bb43d342698a5a0a440f081d303b6109400182a522e645643b582bf22be0a3c2ed86ab0d521964331863f0caa16e4134808f1392499c79e42698b7211342e6825f23a6169c11d85a5048e09a436e80c700a61f0419b83fd1d361c9c22a8bfb1bb2302232acaad15721ab4555423f885a08fc8ac42a5854a195454a483d83c2399a32ac2a515da2be215fc83f1092195442142a59db20afc1528abc8cab212c356883c873f06040f9432f8caa2c7a001c39f1d96000c1974201943e0adc4cb40039d9608041cf80030bc20bfc2154e47855e229a1cfce4711720e7c765c28d1d95391e10080030bc20bfc4b182b71c8e27a277ac32f09e13b2e2f0800304023b068b982ff0f1d3a56154881e9cab172423986009c8f16bc2f08451016e3f642f785391caa0e841ec91851cbe4862330c42b0cc1080610082af0572391c4f44e8da66217fa100c2011c8e10ac45c4e47851a391a744c3051f4d3a161d08c5a9cef17b41064e4784021e3a3c1c4730f05391611280748f1f04943c78af89be7087c6bcc0e903cd3046038816492f711e403a42019af20a5c10043a788a23cfc1ea83a70db90b8e1718c7c89bf0aac3fe420180060e842e48df3000611446bc897b026a080426f80ab016e1a6c0518e5f08e61d145fe497b8b92000c6bc820109be03c40a980a3016e02d42f084510b5e191454d897b07a60c4c60884791a4e06b400185af0bc2008c03a8c7d02fa421493e4d27858e0d945f64c11a04e038c1fb497b800635e410084df1a4e25ec2f085af016e37cc05180ab079e304423c83771da6431414193649be7000c6bc820109be0e842f084510b5e17bc1b986451e9204a402580b7014602ac1e985c9182211ec23c894117da17fc10a82e698231724813860118220b2c35d4dada5fa3c5c237c46f0c0121f67f88db308da11bc03a8bed04563d9226fc5e108a216bc2f791d309be4cdc1b9836b0b9204dc09c931302a64c447c885a91dde181403a8bed210918162e4847910f9137e2f084510b5e17bc302859907460e9c36e83731f2a137c0ae8dad02651b7684881368c0b11440b08f5b02660dcc1ec808b1b6508062f0800308a216bc2f782010a850f6e2288f3f07aa0f6c1d383a5064a37cc01b9090840317240018e47015639146bc820107461b7423993131a3a409c3028ef28403000c1d082009b5b4bf404586008403000c7238e451af2114410082311b5a039a72fd2fd268e3c5a6d6c003014635e42288dad026a36de97e82e69b5b35e41418d7902a60ffc00180a3015616bc35d8c1108f235e40a98003014617842d7863d05c201d45359085040a0fb40c38a331b6e4d9491584971b5a467a608c5e107fa13bc17e86f917fa006412642018006391c2f08d7908a216bc2f7804b14ee0804173862318222fb2723c5c90006391c00184511b56000c2288e5f026e04e48c293109cbf39142f08d79000616bc02983250506426a72ac0b71c8f11449898d1d070a371a722c28d1af1383e16480749b97426c1924d79800635e46c08dcb1ef137ce7e3832489e313c44b14dcb9b9635e40018451016e45cc0cc82911be6097a147c28f163d37ce8f8814708e63e426e5cdcb1ef137760a483fc8c0b02d405185af0bc24d9468a83fd18b61aec03780710292158c3024dcb8502000c6bc8dcb052202dc22885af0bc232141ec85c90c06374c1fe82fb1aea13d402380371f8e04e41c4855d1a91374e97f8fc29b970a046e5442d885a2c7a6e5c00308a202dc6c287429b6f2c5c58f9249163536b63148d99860e2c7a6c7c1e30402079a6c5c0630ea701bc3a94d85828a476a6bcc799000535de11087530e7935be43f917a9a9f0ae44724c7f98fe097a614c0cf185100160028f6c916b001445a4d49800a3e3a6a2c0051a89351e0028f309a370014797408d800a0232659c0051e891dce0028772946700145194c85800a3c7a63ec0051965238600288e0813f001404f49f7800a27da506c005141931c60028db688b3001422c4c5f800a361242bc00510ad1db6002876c8f8300143e04869800a21a262ec00518f926d600289b48d73001435c4c5b800a4982615c00518b930a60028d1a8e8300143a04c23800a4c62610c0052559304e0028e8897fb00147424bf1800a41925f7c0052415089e002822697db00146a74557800a155a370c0050dc12f9600292d097c700148cd4be1800a317a5efc00525952f7600292a095cf001495e4ad1800a4afa55dc0051d811b6e00286da956f00148124a19800a3ec2109c005042528560028d7893ff00146a4498f800a35ba4a0c0051a8d239e0028c8491c700147654075800a01d2011c0050045233e0028e8c8dbf14ec36f488ba1de40aa035c54100d521fe04b80930ff91b4e187883c883f0ad447740c98192233c15d897887c308bc46782b913fd08be15882b51119086e5c180ef856a23ca03bcb8305622892001c077045e)) (q (ReplayFast.packedGroup 6 0x282226fc2af057227ca25ac2ab16b112b66e289228863245c15c8a5488572a5415889d2860f0c1c54a43fb8ed61d3c85a8dd087eb0eac62d43dba50e266a1ddc8ed0572287a1dcc05306490ede70e81e31c710e9e1878fa4860f0ad4453428f83962c7c134828d060d09a614781cb874e072c1578268874f00940e588b9051a10aa153c30505431054730426985720a344f441cb8f1e00960e5802504d20a8415383ff074e10441db83b90156359c1ed859f157d0ee6228841107fe3b5405b84de876f3be440f43a7962a0fd41c9c4511a990a9e1d38f010d523a4c15383b7058a0ee41fd874b072643ec4848ef487270b1478086a91d261d2c120863f0b6a099c0d78e970d560eec2f18909055a2afc1c9898c8777151433c85b51806126c2a68d8d077630021fdc2411e021aa431f85b5058a099c0d78e970a8a1aac33c8c0f093615346c68c0d07760fd61558a1a87770e6c22880b7096a0f640c383051ada3d042828f06876f0e9c78086a91d262c5458d828d09e2242458984570bea1f6c2908b18854f29fc1538909055a256a153cab11e021aa47498aaf20ce0ab42a28d5512b50a8613481cb054200940e58269054e0e9c1dd8295076d0ee61628f010d523a4c605874b17fe178c22382ad108a26521dbc2c51d2e15141208fd3018e3b7c22a8f010d523a4c355842507720edc22383f4876f10941628e970a8a09047e980c71dbe115478086a91d261aac1db83f587ea0b143a582ad1aaa26421fac5b9181e126c2a68d8d181a0e6c2e683f687730b14605874b07722ffa1ddc025039609a415383a70b720fd46bf82bd052a2c5478086a91d2642943a583ba87eb2c545888f010d6619cc0ae91a71e860eee22a83b916250a9e13481cb004a000c55e8a7f054e0af4156895b2636057496e8f010d6619cc2da8ab1155a469c7a18455155e0ee622383b79ece0ea415f92c2854f000c55e92dd1562429422a8457155e111c7b383a925860a5415f426983960094226816104d20e9c15383f5214a115420a83ba84d3072c0128269074e0edc0b0844d07720fd61ff8494877346dc76f43b7854e2c441db840b0cb50ede8db90a4874f000c590828d0556289a134c1cb04d229fa153c2bd046e3d92134c2ab04d107be0c28c84839700940f781ca83e302dc0c28c850f6d07be8b98f791d8216847f441cb83de0a9c0e581f105523de48f68b791dbe115422b8b77088e3d9c1d492c305220afa0f8c1cb004a000c16982a503de0a9c8ac844d048216e48af82a922e63de429d8fd90bc600045bf8b77069e126c1ce8d091b1a1154764862a8397009400182d3054a0a9c0e581f1162a429422a84571626111c1d48f6725860afc1488f78857f109497f81cf87f60fd419b8f5e83973de42269173163614ec76685950b3a178c0008cd7069e3bac7948b191d3605ec0e581cf040d0a9e0018b2105522e1211fc05908a604d20f7ca95055229fa012c02503172c7c15482ab17060a345124025804a1984012828d0f1d009615f823f000600947bc8ef503160aac5138a1d14460b1472b81ef07fe10c410b8a1b015649920f7c2c5076d062e0128ef51ef20afc11f8003162e2c744f48b21085a062c15e81ef07fe085c055881f082236c458a421787b601641d341ef857a26ec3598673163a07bc589821708a21dec58d41ef963a07bc10bc08f0b02061c118876b161e3d941c88b1483df3d0c7fd8b14831726ec3548e930b723d8c58d4025847e114415f85b9016e0ee4256853105520ab401283ff202a3e541ed83a7030e0c1402c8fa713350096012828d170100961628241030a02dc127851320461af484c86ab0d52115433c82171d26195433183a30e6a2b4c99b810505e60c1415384b7129e05c40f78bdf0c6e00940c54663851a2dda32ac74b1f460a345bc4531847e0afc1dc84ad0b72000c58e842d0a620ffc555828d054914c605b8451202a3e540c38e88895b02dc2288c1b162e0b1476a83ff1d2e152460c43b980062c84154828d17090afe53f82a905562a54134c28d13a508fe11f8d99047e000c7bc826908560aac5138a1d1446274c72b82c5057e0ede84c811e857f0ffc2188fa884d308fc77a8f7900062c5c5888b1d14fe27a4590842d0b7a0ae411e89bb11721aac354826916260edc1ff82bf25a90ede34586651e7a2c3c1828d2f069e2c6c2a4927a84d3198c1ce860d261212b4182830f0b0a0ee4587423f847e0cbc11f8531000608fc47a884b0f1e09a41db82af11ca23c432a83ff0806102c4748c9d0882117c8b34655858a426447743b78f1e2c5c5888b1d11720edc35682bb161e344c4b1442f8a924a7211fc23f163e0aa41468b82857f117c1dd423f857e0a3411f42bf84d2000c56382a9085e0ffc32a82bf0d6e0b1421882910e490afe1ff91ed15da0afa32ac3ff170a1ca460a442f855a30246ec842f155a2fdc162909917e910be2da82ad0bc616c4332842f0caa266c28e8be68cab0b1481186ab1e7a0ab42f185b12132464428e8998885f04742f1842f0ca9376660d8ab3058a426460c4c098006307c6188bfb133e1ab46898bea958f000c58b8b11158e0ffc20592d5103e2bb60af845f09252b1e53f85b916422c7481186650d562c3c33c8b1b24a2222c4b14aaba1322c6a298c42d1bda14c21dbcb1108160eda4e4c44b0eed) (q (ReplayFast.packedGroup 6 0x9ce18a935e83074aa405e40159ace005453985e10b9609cc0c183a10b5a003c282849f14824ae42e742739ace09cc0c1c183050231c213cc289084909ce00a8a730bc216b40078505093e146c0e191c30dee4ae406e855d1a1248247b9828304720d4a0c1ca730bc200540078d3703060e84331831f062e2b4475c8c13181e0f2c79c8d370506274a100c47308863c120c1c0151a6e093c53985cb0bc216b40078663030633dc34e87b308d20b3c77382cd2172080498788110ac60e146948dad04e606446848741075609e477e4273840242e42828c0904e63bf42d18edd269a17b4248921918212046007850515a9080606888108307198c00a8d37049e359c1448183033a08020c1c5d3084a00542828dc51afe1b6401b81829aff35fc00a4183802a1414100820b041a08940c14dc5862a30246d0c3ad181d35fe29f8200981314f46044d6794e6005400785051cde2b5606784590655198e3318283002a14fc69b89d3849e25bc28891628cc7005428284d109921694250800f1a1229cc2e580d522120b1c0ce86ce8ab30b342ac8ad48b9f173c904866313a5173e18b85ce9a9b0c649af4d37802a1bdc69ac2830d9d30662348490970711cc69b4a739706306400a828114e631c6638850d23b12e0e69a85190a1a306400a8a731705352612782b7110534d669a851118320aac58e4d3598323dbc60c8a73002926be15b89ae9a37346c21b4c7194da144451149f59a5244ec453494d929a0ab44fa496f856e0aac4b743db87b625464a882ad13f1227615d889c87b70adc8e6420187b6143428c820087b731c428883da98e348f45364a738ba216b40078505093e070c8e1904b01ba29cc19c92b90512342463885649a13068c0c8802298e3085490483531be5161e2ec86ab0cb218e42c382548107020c98747518a7e1d42632c4a1094610b24e9c5ad001e141426485e50bda274a2e7c49f063e173a42bc42d10ad119623284908dcf0e8420a86e6983300544878c18983701a43284c19802a174c03482810c82194260ac14d08f9303e2e88fbc981b456c1044c0b863e304a604c00f0a0a134418a8aba980714143ed477988321de25ffc4a113251906282864082d301c40b4446f9dde4aa2167c5cb059e11ba5f3c51114392e0e1558b1896fb0ac45be44f18c6e13c258fca0b05562c124c1c983055a2c1258dceef25711f6615a87d8962f0abc46b48c38572230a58ac2ab16052c4e1568b02958f0aa45ae4ab190ca100c42c4015802a2ac415882a9050227ca558c28316060aac1408a08955f0604103450985620a04887406d85520acc4b74015802a145c284828300d92ab622085ee80bf002402f4aab87420ff254ac7350706226250dc3a91ba9265679993250e6922661d184431131263646785a892c34b0c69a8e12912f16bc2d485e707a91b962d785e3074616a2366c04919a917de01780228b9f16bc4678c208aab0aa44f6410b82160ad415d82af12c1154e019820c89eb0acc4b5442d8172225a098c00900a604c21f8d08102710f5e6d083d681cb29d450d402fa67a0f5200ac283050200544cd82a91331005621682890a0a070c06e800f002a0ffc15884f50822102c4c686e514ea39841928539230e31c45104015885a005475f853b0d9d00562168289049e14140e180dd0b9e0ac44ad85b509ea00bc00a8f0709fa0ce41f885531a523ab487b80e50dc9154e3668572802b0ac4017842d051213d44ad8f010d523a4c2da8505038603742e7800f0a8a154c2fb8015057a115497785551d5a43dc37285af074229d420a8e6115a2316c6d183f68dcb2dd428b8b988aab15542a9844122863524248402f92b610b414485050b9e070c2e9898d005e4a1478384fd0b460fc4372842507d609f415e90a508ae3ab42218f0f13291b962e781c3085a14140178f0709fa0fc419c92850b46003c372856f88b215e227ac8350a2e20ba017c98d085a0a2478086a91d2616d428281c301ba174c2a285f7002a419c15e84551d5a0ea427a8425005e15ba27ac3a90aa614140e180dd25de173c00783f70dca116413784f481cb10540724a7f94ea105450dc3251cc10fc622a83f125c503960e1850509fa0ce4942858f0b463c6c06e85cf001e0fdc37280d508b21ae41a98ee5016a28cc07281e689eb0ea48be84f50bd215ea4e9ca3307b115be1d085af0aa614140e180dd001e178c39a8ad309ea0d7485c92ab17de3a2c08a4353807a47f2017c00f15a214140e18353049216942d085af0b9e2b4c8cc844322761ef4017856f03cd266e8a88a08933327a428b89f2932b33b421c4991944e145c534498da4a62eca4b1cbfb0a2e3192438c8710a2e21324adcb850a2e2f1a216c2830859196e15c88dc885b196c28985170ba62e04154842c929f0ac45c049178eca4bba474c8e9056223d615489f891df0aac5a748e996120aac50748b9943a0aac58b48a788be45f244bc0a50045137e26f88970556230a425ca69108b0aac5ae481f8b4613ea3dbc58111ad1dee15888d28e9743e451e446188c236ca32dc2810cb61af625a8a648d6f15742ad80748cb70a0432d46638386037232dc5190ba6467c21646558146008a31bc2b1055227ca002c0a3000918ae4f982ad129513c62788b028beb45e446b4581856a0ae4504453197823d8c5e344f18556) (ReplayFast.packedGroup 6 0xa1c95782c305522a0a608c5b1100e493465e498d8d722632606c4070826217a604c4a52455300e19b850296fb178c7e783a918b52d562d8804718b52c5e2d38b1599fa091421687bd17bd2c2620684131a2d14c637e853092cf290c1558b3888f3369423c8bec928b259c4a282ad13d9259e15b8966960b242c15a8b9e95fb11440994aeb872228ba1c5caeb1c1507060e08691071646d2575c2a9162d06ae2a48d52816302c47fd4197816e417499b81ab032d2ac66508c9b195227762a68d5293a7117c4a6414b88c6052a4e1c14d1f0926f667b8d650d39236684782b911b126e60a486009337443c505499793a627ca3f1c2ab05622c122fac0530fc51576119853b0e0e186c0cc855c8b0316042fa49839f26079a380c00b031a473a37dc6fb0e0125f62e4807519f211ec1fb4963a68e155c6d2406d80da260a4abc5b913b9246652b82b9123122b655082b511591c463888ab092ab0ab4580493b92aa3dfa2b7c56f055a0aac49d494d94360ea489c91b4903f13f489d881e92470a44476825f016626d46ca48ed8b4e091c941481f886e166440f487392da18aa382c70505660aa44ab470594fa0ab44ac46cf8d9e1c14985893e88cb056c232474192fa0ab457e4663881624122e7c24518fd144e1878b948a23174c00785050a26173c47683ed0a22266c2dc87410a7e3d849a68eb30522169425083050cc63cb4047842d129a102c78647418a2623b428887410a1a46723a0c997055a26f2288c51311da174c1f685cf002a003c28285190a222bac3a0853f1ec24d3475982910b4a128418288731e5a104c748808f085a1aac7678c688e8323b428985190a22270c156874091db248c47685cf002a174c007850513720092491c5cf11da144c491828d019123b628985cf1246003c28288ed12c626e629b81a117ca364c2d2921c92c7145c28985110b9e248c4dc82ad16a9248e00a850511e314ec38381990466186c10681e70522078a476c5cf051a042a2e7c0150ba614142e78963051e23c49a6859d1fe623b2352c45f0d4923b64b18513124623b415c8c70929f11444b745cf8a2600542e9850511e2258c491828f18e2067415c88ed0b9e08c4584850d129d2c262898b7c8b9f14fc2e74ab9981a081a4b1c5130a3214444918a6d05561d02491c96311e1173e3b585cf041923c64918ef491db23b428688f0937b1d042868b189337005455a850d157125be7fe8068929b2fcc2868bf69247144c288851b92de2532289c5130dee248a289c51b0a2600542e9828f133626f40d08b1493372c244cd4197832e233a58ac00f0a0a2f749044b09851a26f628d8ef49337146c06449238a363022305c5411a4115463058af48a37154437b899b0a36248a4cdc28d0a32146c1ed499193c20aac54745518a36146428b8e250a36146428b8b590a36146428b85508a37146c4b1c53b0a0a44f24adcfd90e0e3c94000446b88d61a924a5c5af1d091af60f181e68c830adc4af451b8d7a481c0d086bd0a36174c60d86410d7911d61d08443086e10f437284751a5924f67fd80e5066e365235ec6bd1acd21b654f82a915111af6146894a8a27144c37b86bd10da45ca35ec86d0d7a248e28c8888913b3f1c90c82591a2104466d6811108c61cf2444c88905520acc4b94889930e0ab458442db8d220b6a436c28d10d9220e0d08f7090f70b0c7b1487788aa4aca438c0bf0e6121b677a86bd0a320f6a425c2531e191b7e4418d4911391af628986f70d79046622081188d7b144c90385d30a3601a40d085d98bb20ab415782ab10ed17662ec893d057221ea2ecc2bb056e22222b7c9cf056e255a2a8c28d05562992289c5130006146428b85510ade1af41468e248adf141436f45518a26000c28c8517182215444de828d1f551546289800f0a0a033c2a8903708f615ba177c09505dd144e28985d9002a174c69b828f052226622ecc5131afe14142ec886d033234dc60f8519195214ec425486d802a174c1478d370a2635fc2e680150a3221b457281991d221aa431f801515ca16d4007850516b209041628e9704ce15140d78f0709f6097c1468c2b1d1d21b62ec85131afe141429d8199109708cc383820d03c617e60bd81e68bb30a44289c5130bf2258c4c888711096005428b8abd0b72025420585d90b0e1aac257865920a917e628985f90b6a144c6bf80150ba634dc78086ab0cb2256c147851910da2994630809505720ac42c389231786061c118876b20aa0c24624495b92b608cc29d85051806266c6e28a0893370ac458a495b802a276c1558a888a2735fc4cd89910a26307c28c8ca91806440a289c5130a2e30c460182b112b5266e6bf80150ba6266c69b8dd5051e14642038c609bab34dc6018a730c92101c1588a3c94e72e642038b7a933700542e98d37052a266c14785191c19266e69b8d7f052a29cc282853b0466371469b8295162a266a539c01514e537168d98d528bf317e46044b1396263c0a6bfcc11051a00542e981cb1acf145c78180150ba6072c28b8b1385662c4a69bc0151a13174c28b828e982300542e9894b051d302600a8ad58ba6072a4ccc413080e21624a5c51712da252c156899892db0aac15b896c94e7495454f49d385522822408c6b909f51eae18b8be08e832d842888b1c8cc71eac42445cf80a61b622aed14703cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc148158b128ee323441c587710a2216e42ea86ab0cf2066456381851ada3e8c1828ad511321cca468c5110ee216e42ea845b8d5619e48158305158e116c56a47cf926e277449547718b7200944688bbf0ee2256c2338bc28ee31dc45d9816d16f60e341ca8b8d1786113c47881e519921dda3b8c771033235b47d18b7b11321f3a468c5110baa1aac33c902b060a0a84563868b1afe1e3c94088d1089e15041ca8e8f0e0e07a46a8834f06e935be0d980009aaf04446a9cb8725022dd269bd2811c4524f62e683a1082a24f2697cc491a2f0e54620497b88f625ea57dc2ab15f533f62e9829c8cb7196c5074cf98f0a31ba58cc1e91ac12ad629388f095672ad40018ab32532153455e4abb95762c6262fd00f0a7e132c572c5a518bd2b8643f8d6f11191d2e0018bfa83e71d2c15881f3142d15b6572856d15c13216925849b1e8231960c383050221216e42d846710bd317e90e8be498bb149c9024c1f856a0aa44514879856a0acc43c4bff85620ad44434bdd860a2b1e0f790048f930ad415987c88cab14fc0ce84510ebe46848f484a1016a195255dc56d1639065e0d081969507178417f49ad9da20214632873892b714ec11985af08923b8c169895b0aed26861698cd690af405c0fc875f0b4a06923c3d00f0a7e1e1c7b084d1063e215a4c6c5471aad0bf627782fc82973f140a5446588821192441c49f17fd15fe201857e8edb164c6f443c980321db2139c2731575065e5ee8185032d020e1e4808289df172427743dd8bce0f72434c003183d09ce250827290630e9467e481d8bca2a521e3c3c718bd1b462e286d08edb002c62e404180824b1a1dfd00f0ed907e6807886883e7126c8158ff725023394182818714520446188927f1a5d01069668041081a26b2012c2910ba6009408881f307fe042c1c986e90dd60acc1568403160107ce14080250e0a16e40128111077e14444c2881d0dd6174c212917326822c4c28f849f0342220c90392271ca647fc44481f31cc60e541c781f9134120761408d81016e321438293370b720c147a08b1303422f72088c02502220efc7d187578fd60acc3a0c7410816101c41747419062104c5ba43bf804a042a088c0250a2226140888187034249245894111804a042c7d186eb089a173428882810e0a16e42ea86ab0cb21d04589851f093e220c91383050786023c12f9219048e04441df4741850212ac6ea46eb8e8214c615986ea8397147c90440258ba600943ab8725004a0a040cc86f7103a14c45d986f70ba6072c4c68395178514c640e87570a620a0437b85110ba6072c86685110cf2407c67c928111162e1a40ec0250502066437b82a9103a2d2c37b85d3039626344acc39516b1207628882810552176c35586790eae14c40128dc50a2240ac37b85d30396222c62d47578a62009414081990dee14442e98d811fd202dc228905d1daa0c1444c81cb07fe176c35586790e6626343ab87cf97661d761c68b8c8eaf14448158d53071e345a399c2a90e6640ac5a5838d164d1cce1548b4d071a354a298c7cf0a62343c2058dac8a63352437b838b004a0a040cc85110f1e116c6bf8395131a3a3a22dc7cf08260ad415488a30bb616e43598f410c420c1418588d11c2e023c07040258502066437b85d3131a256440e844d08b60ffc29880250552144467c8d371532343482c8ba28a63174c2988025880e0092298c5d31042104c012445b903a25640cc898d05021bdc3ab8733153e1dc45e185b91d221aa4749845b0a611cce28882810e661bdc2e68dd50eb91cce35585d5204616e4399845b15511d762888cf91a6e2a0c3b78d768eaf20744ac8199131a0a0437b85110552176c35586a91d261d5c5ab8a8916b21d742dc845b158d1d5e14086f70b9a14443ab8dd58ba637523abc51119f234dc54187571aef33dc34e84691aed20764ac8d0f1b5a102c3e7c81d056a0aa43e74dad9a1e1bdc1c582810a22174c2ed8dad0d55256614081990dee17347fd83a10f32405c05c84151b2a0b4c730833706720c949a185410e3a2d523e8c7d105761fa2452c8a5057625626ead01f004937161548511169a33e42bf8f3d21de2caa6d6d01f0395364e53e82af114920763e882af103935fe46a82af16012f760c28bdc930b359c4c282ad160d359e15982a912e1220e28f88829acb14f42654d53971e0aa45954cf9966e0aa45ce48d199f22bec15788d09a93231c46dcb07055e236a69bcb3905522e7a541ca8324e62e8a541c2a9167a06ac5414d2b8baa1aac33c8f41203e4a0462d82a9170d2b1e37e85311ec62b1a68bcb6705522f424c6c5211319231e15a82a9118d33e615a82a9117532f629d9328857f11141d4847317060afc6954ca9884a3b1263fc05700760dfa601c5cd0b4a300c5ef4c7180ae2a561068a9504152c56188876b152b08940fa48998b4e096458a40c591320d7403880c51529265602c8e36909f0c34185884e931b14ec119889da35e260a2e3c07113290fc62e385e113190efe838853d0bda179490385b10b9a227402692ff07e20bd417883bf07f90fc68ff8eed0a223f9c191825f006e169c36e83f118e21c9c89d8d2898e3174c38f84251c6d266628888471332101c209849b1cb2213a630c4070826218a62dc30d06162c8a60dc5b107423fec53a80a518b500fe02a803e850f) (ReplayFast.packedGroup 6 0x6640d58ae90ed62b6c2db8ac111360e5c5ee8ac888b701b44ef819780da116c0cb855e88b71444036845b0a6200942b68197115a0ad423388b08adb2a8455290330a8e3e6a2afc8791149116e298802500da065c2888ab51b26176c22d86ab0cf20ad445487711155116e03681970a62364c0128ab50a220ad422d88aa8a6301b40cb8bff216627420cbc53119fa065c012806d0a221d0c2b68aa524e62aa20d5cfa30b6206642af82330a761c842f1876b05a64c1a0cbc06d0e0a14c40cb806d19fa009428885d3033221a40d5856d85522a2c2338a8e83572a9455085b719be06ac0f483108a6301b4382819700da33f401285110ba6066455a82330a761c843b591eb24ee1aac4368d2b156506ae54e8a99153e226c54b419780da33f40128511032e2b1c18281ab0bb61aac35886790c1e40ac2b641ab80da144467e80250e0a2b1c1828197150621b48f58f40814f27441558a7c80db01b431388c70c4e01b46b3862700da029c28885b90baa1aa474985d30e9600940d588d705521dba0d5c74b004a06ac313806d014e14442dc85d50d523a4c35585310e861f3c3c286650b661f7a3c2cca119321e1465247df98a6313c3c28c548f9f31b467c8c668a6314442dc85d50d560aa4298476f96d62d9c3c28b5e8357189c036874b004a065c15481aa8c4f01b431388da8ed33bbc899462780da2614053806d17a216e42e9874b004a2f243b48bc111ae2f543138b068ed300945e485110baa1aac33c8fcd060a2b1c5ce86651ba22e3a3a5c06d023e01b44e540a780da029c4c2446f98ce30e477b8bf481c311bc05e40a7814e01b46a440a7814e08cc28885b900da174c3a580e1004a06643b582a903561bee59b8b570cca2caa298cdc516ad06ae563830516ae0e5c5af40e1814e01b457840a780da352403680a7004a44d2053c06d0ba61d2c5e082330a2216e42ea86ab0cf22f2424c8cfd03321dac5c7918f09622f745ce406d814e01b408540a78a2214c40538cfd0df60aa43b4802500da0ad407080250e861f3c0d588cc81c30ad429f85b90baa1acc310876f269a3acc2d283051e5a023c78680e110b51dbe29f871d0baa1aac32c81a10ba610943b787df03c21d7c3a885a511063cb403e803318251dbe58288e5072a241237dc769014e14fc67e85110b7214c42ea86ab0d1601b43b788ed0a7e009428887431d1e078458c86fa8edf14fc2ea86ab0cb2174c3b788eda69a3acc2d283051e5a023c7868d0e8edf06843b784250fbe1d7c0f085a30b4a165c44187511e5a3654019807d14b11f7e29f871d060a0f0c0478f2d03c2166c47687510f1b00dc0234769814e14fc67e871d0342215c3c3831f062e2b9c1e783d103ca338c76646fba3c61bea298c06d19fa029c0128ab502150ece3ef878d10bd01b605385110a6201b467e80250ed223c401283b291e31444053853100da33f401287690b721754358860f0e86222415982a912d60e5455d47698b721754355868b0cb2174c15488d710d2068462f853f0ed206ac0f0876b1ac207a48f18c27071e31423b4c7690342317c0cb88f103c21d4402981f9060a3d4c0148d29168923c663989dd18d101b62888531014e33f401288f11112119c03648f1832e06842dc85d50d561a2c32c85d318be235c43488f103c21da429f81970ea2358402981e903f20c147a980291a522eb48f18ba891e32e8c9398b9e90d3065c21281a118be07840f2875110d2338c2cd8f39025e3cb246bc53f0342317c0cb85ad0b921d1c21281e110d31da429f871d032e06843a8876b00a607e48ff832305e2248a3b7cb97173e0e545ba46fb979e1bec84c4531814e149c29b85311d221aac32c886903423acc6b883050b4a48dc12f4531814e174c3a5876f10d2065c298476f814e14dc29388690342065c6b8876f15c921a62e980a70d9e1d2e293819d18be0a72053c0a711e22c4a399c24113cd0ece15482b300da27744bb40a7814e23c446b80250e660ecc55881ab08ce327a1d9c73311ae00943a583b30a22174c296886912fa1d0e67b8469137a01c43a1497d884a05b4725486990d2249e67b846924d640a2434c8d7004a1ccc2e9852d000623c4053874b0766144421289951a5e0aa45ac839116951cce46b8199004a23c4053874b046625f439982b5123e2774493473390d214ec10681e30b623a443558679076614443b58321132e0c2466c928b0e6521a643489dd182d265e62689dd188d25f646b81990a7608cc383874b0766174c39085cf12c74cbc2bb472191a2033c2f081990a7608cc10687210b6217d4945812f0f8210944b183ab0aee08844be48d791e2029c1588996814f1d2c28885b911e21754355865909e22efc46b883501260f0c0538ba716f60c246898b8c977f00945df85110b7217543548e931afe2f1c2a686fd1f6d35fe0128bbf033216c42f08467178608cc2af876b0ebb2ecc3ae8b7a9aef16e44ad4d578b7235466728ad497e719945b9cce516e5256e672800291e31d2c2dc85110baa1aac33c8771a05a2b523a5c7710dd61dc43a58d0e91a317847ec474b99fa1dc4012851111a21d2c47882a9166923c674886ab0d1616e47a08c850552316a3a5cbf313ba1d2a468c1990b722e6424d85d50d5619e4345902b060a355a3b8ccfd0ee2042c28885b90ee217543558679158e)) (q (ReplayFast.packedGroup 6 0x8bc05884f503e614fc2d687470b7214442eb86a91d261c5490a88e889eb243c0f9c025052207ca1bcc4070dd907ce2dc80b10a22175c355822f004a0de432d8511004a08bc05885b90bae1aac1bc81f3083a11346868555056216e42eb86a91d2613d451c9215146913d62dc85d70d523a4c35586791a3213d490a8a6486f319e477c860e83e702c4288822f004a0de40f9865b9122388c2dc85d70d5619e468c877a874f14ec027804b074d07ce2dc85d70d523a4c355868b0cf210740af844d1a1a123c22a8dcd03e613d4626902d17d513d62dc85d70d5619e468c923886f314ec0588511045e009477c82a106f246e420f446b8b5a1d1c03443a78d1e0822058c0c908d602c471183a70f6e0f84487838f0cb50e9e44885b90a220e9a235c025052208bc22680b10b72009428885d308d625bc2eb841d089a057c7e486ab0cb21a2c27a87130c6e2e545d18bb118662e12389cb9f17022e446198bac8c6f1aa47498877241d127624e8b9e89eb34a422f83a909ea44ec874449d941e2eb424e8bca89eb34a4474922f163d11ae05885b908d62e345b98b8688d708bc01280b1083a16e4288832108562e645048a7316f60c24740884b03b63942215cfa506164362058c22f05420c140128ef9016214448ef87b70a7e0c5c6cf8361083f4ca4235869f000107c60f882a909e908be064842b083e18dc152840d045d18de215841f035610341f0460d855641da215c0250522107c0128ef90856174c986455585520ac44f6442b883e009477c8c74883f009414886cf0192155420f842b05620a947118391121e425a215c55508550de620c85b906f20c141588fa511a5155601282910aa9127624e839d230115562aa841f05621c822aac555004a3be43a54555883e0ac40128ef91d221aac34586790b72144430685550b72199431b45558aaa28ba306cef903e5107e01282910d9e0094148841f1c460f841c681aa883f107c2dc80250a223be430681a70152097c2d285d50ebe1aac18287c90cb21c4c0148b89174a0e345bb47c9834e02a412f85a10a7e16b48274713972e2e1c1c68b748c1b16e428885d50d52107c01287130c4e1d743d3839d0c1a127437b8b1e8f4f4414502475d8a7e16b440447139df21c4a20fc0c90a221e9c2dc85d50d5619e420f8bf30eb91e9e0128ef9085716e4288842a8d2f057c34b478f8b364cbc7d085fe8f0f057c510476f889a174c4b747578dee295c1ca8a1e8e97067429b85270bea1b62390c2a91f3a27c22aac5b915aa33942aa471f80ca08e20c9c1930f811bce24d84b1237e18320fcc30503f10efe1df900f034e215c7969305063e2f7a215c5d50d5619e41f08d370b01107e6a98b98860f0b1484c41f192aa25fa064c291004901ae1d192e50e6900960358025108e01ac0f88837004a0ffc06482b50fb907c61838025082601ac20f81f0860f01ac012840b060e104c5fa4307804a104c03583ff0726047c15881f180d62dfa064c39315e101ae064806b004a07c440b8407102907c603580c9102607c415a87cc83e30324035802510260ffc1c987f681930324012841300d60c1a064c025082601ac3d3802507fe01ac2098393085501ae03580c90eae0092064c0c900d600940f887c907fe0e4c15982b10fc907c603580c90fd200941ff82b70ff60e4c3e840c980d600941ff841308221bcc154921f056203240f889e88de70094209806b12f20ab457c406b804a174c035871f0de61c8415a8c9c8e6730344244721804a1d04379c6f300d61c840d389ad0f0e215c0f08d430ea11c86390871f00d616e428887330bae1aac33c82a1060a40ac3ec47338e421c7c2dc85110e951c8638f806b004a1ccc15a87d7081a1f4a38fc025082601ac3c746f38e3e01ac37982b505621f2a38fc025082601ac1f0460f85420c14815877a854b0ad48aa41aba2a62352035c5b9004a0ffc28885d3054a16c41c9860f0bae1aa474987210e3e1134035853f12de1d1c3b78407109221ec426406b8e3e1c8430785b90a22175c3548e930d5619e42e9802507fe0a941c985b103562b54203899900d61dbe431887b10bd1c7e01283ff0e3e0a92390c60f0b7214442eb86a91d26174c01283ff054a0e4c2d8841308161dbc22687210a7e1d1c4b78bf710f62fea3b7c02507fe1c7e1c9871e8c1f00941ff82a507261d02152c025054a1dbc30787cf10de20023e7c2b105491e1640084031005183e2dc85110bae1aa474985d30b5e1e14158860f100a14fc4a78747101621ec407460f8a22183a3c2c2b10ee3479c401476f804a104c7bc42a5854a1b2a3a5c60f10691cce419840d105d0a96012840b054a1c4e3898a02854b009420884130ba616e428885af0e4214fc5bc8747129e175c2dc86a91d262e041528f6317091c86012870588262b52313c23d0e65183e1538fa48b6f114c4b7456d94760e5450b455f884a4a0a298c0b50146304a22dcdd117c61d3a0cbc49d1b1901b651d8665145900960368197154622bc03681970a62144455185db0d523a4c2e9845b004a2ba42af895d15de2a8c46b8af3252e2a322afc5b715de14442ed86ab0cf22b8c7e68305158e2b243328ac11ba22572298c06d032e2a8c2e9853112ba1bdc55a829c8a6301b40cb8aa315c625740368197154622bc119806d032e14442e9845b004a) (ReplayFast.packedGroup 6 0xf0e37e86f1050e219c28b830d0786197432f866f0d6617542be84b090bf217c4318c6290cf1bc4203828690c70c241868c4a90bf0c2c1868c3a8f470f8c3d142a3988a0a8a42dcacf1fad215e19e8e7290ab00944424851804a1bc2425c3771dd61eba424c5e3155920de154882a906b2d44157891c905f01bc11c481792720abc5b848158b36169c0a68ddc90271afc2b68c1507f91fde4da8bef0b9a07060e087ba8fe71bb4489435994360d64370460d8c1a27323f5d17704091f6662285b70fb11f7e68a83f88fbb26fc1568b5a8d1f1a3c39147d995ba32546498c9718b2323a072c41505420bc407247d7937e14544e647d3996a2d6a34bc5e70bc6179400093430d2d1dee3bd83f68d1f1a3c19347d187c644ec56947cf9dd64a0c00f91f68f9b447c00f83608f933704212889904bd1f0627286f887df0fbc24947b7885238523dac6f901f11e1e3448b3f0e471e1c1a687228f5f1c846fa47ad993a1024209890c8eeb0c843ba478fa17a0fd401146c98d92388471f47878e460d2470447818fd626c420487f28ef701c435d4779a53603e23bac7230e951d5e0a68d8a8e972b5415147239c0a0d2c70c4721867a37da38dc71b10ce0e3c428435986b201d2313ca770409123e313848e8e370e341ca88548e27311462b838d19291bae01d83268d7b0c8404c469786fe0d7a347c2f10d1102f600f800d01791a06037816685b7088416d465b9bde0cf46f846278f5e189a297ce151bd614bc70e463799b20cf466e46338a7a34822b5c56b1cd9189e8618c308c1f24941578b5a8c1b0ab45b645b7871a315a2d9c935055e2db22b6c0731e8d12ce10a8562893b453c7e6448f8f5a30b2235c50709323c22215c4690f01107e6098ad11d710de61ce9000854b172c86d41f38cf21a2c815922124f506ae1d1806b05e610f20d3cf8d0d723082064c53b019105ce3b58311041e45da092c003144d032611981c30a421af410640b18556047a053c21f0bfd00960648025014e0aa415889ce8153307c6c9402d93ae27642bf89d4804b00b44c2802d004a352204ec3a90b924272012c025052202740168af0813b00b401280a9013a1a5c89a409d805a02a42268025083a34345ea809d17a216e428880b10bae1aa474986f7179221dc86740b1805a009477c8b9d171e2f04148830f005a16e4288811f0bae1aac33c80ad8d024c22054c02d0a2202745e880251df22e745db84030b7217543558391171e150402c8d830b662f041ce849d1755027601685b9004a14442e9853b1df22e7404e81f308d62e3c5e08b7f080e199204ec02d004a3be45ce853b0eea16e428885d3176e100c2ea86ab0cf202745c780590b6e360c5e08583073a2eac50d8745142a1dac0c384b2813b16e401685d30a22009477c8b9d176e100c2ea86ab0cb219945e08b7f12de0c242238029175500b601282910d9e009414880a9005a069c04e85b9016214442eb86a91d2602b40b98124815b0ac484b82a5072a0f82054c1a7005a00940d580a9015906ae058802d004a069c3bc809d035610ac15882a913f227c41ca8f78835716e428885d70d560ac43548e930cb206ac0af81731f0e023c1bc8a47242a290a1bcc41f242a289c1bc8a52883f293c1bc8a2283570ac40d582b1083e119c3ab441f8a82296c8898a4e835715b452141258562425c90a9094813b0274085802d083e06aa04ec025005a02c42dc85110bae1aac32c81ab091e174c2db8fad015a0494203809c891f1de42e985b71a1d07e6027804b041506ae0d3810b034e06ac6ab8b128357009477c86eb034f00b40588511004a069c1488fac834f16e40d5829109e102b60d3854104be123c2d291f8813b023c056809d03f20f0a247c1a7201e097c3e085a521250ed62228e268163009414880b0845f09143c741ab8bae1aac345867909e902c636781ab004a00b411780b10a220ed420e81730b72123c2eb449d88a612721dac02d08a608bc1da849d8bc63ce21dac511004a00b4058822f076a1de437b849c876b1de45cf84670dee2e6a117c02d004a14441da85b90f6e3e94182822f0aab1064391448f91d218dc38a43b5804a00b428885b9076a123a27ac49b1f4a31947fb449d8b72175c3548541093a119c5d4911317690ed62dc85d70d561a2c31384f109363e9464283b50c65123e2eb86ab0cf23be44458b98883f174c2db40b18d9e243c05841ab8c1a22dc4f340b183561444012802d016216e43db822f912233941f041ab8a22009401680b10a7210641d0844f07a60c1411781ab083e1ed48c341ab8b7206aa117c44f07420f4c18285b91b3e06ae0d587b707c210347a040b18b723be40f980b10a72175c355822f17662e9c8898b98845f1a2c2e991ed190907ce20e87868163286c1d38745142a1dac0c385b90bae1aac33c8ff709e100b6012822f016207cc085841d02be11340548d3f026600b408181430857107457641f381621944012822f016207cc0af844d208210742dc8511131645d431b85d683e702c4328822f0162009420e85b90a22057c2269041091e11540f985d70d523a4c6e6898a83e7174c0af844d208201a477c85b9246a10ac4c040b1804a0a440f985b9016214442eb86a91d261aac3458025045e107427a8555056a0ac47119097242a425438d889306a21bdc80988d88aab))) (q (q (ReplayFast.packedGroup 6 0xa4c01286f101de32b424280bd03d6317c0f28dfe81df00fc1468293004a1bdc38440bd851a0a4c012810f007e0a341698293004a1bc41118485195a07ac29f80bd0436422c360868b01de143c73d81e11ac207a48f18154817b009405e4223807e0a4c14686f710a9086e01282b5125907c61548b5a83d7009438440bd817a2c2a0e0c30f073a439c830418397a605561548b68821f2dc41548bda8217210403a40b381660aa405ec2af11bd02ce46582b5161502a615482b5119500fe149828d007e12c2049d2ff026500fe1488293051a00fc0f281e303be009416982690de203a40188e69069638d201fc10f052216c4049803f01520664059825f0b4e16842cd8173127a0c82059c0a9033200fc04985b104b202dc05986eb0642008400d84a500b220743c740a9821e024c7d1803f05260a3401286f105a6335c05485cd182102a62d8810f012600fc05e828d0526009437882d319ae0c8422691d301520a442d3859b048e042c5ef804703820372085c44d006e1b747d98d28817b02a401f80930522097405b80b301421bac1e487c2815300fc087809305220a340f081db03a602a412f8fa30b3616842d382d30b620c841cf82470b4a166c2d3844d23a602f402385030d2203644e9872709a902f622691d31f8e00dc92292ff0dba055465d8075044613a439340a98b62096405b80b301421bac00d8cd507e900fe0498293051a16c4563803f033202a412f82d304d2169c2d0859b004a05cc08540a981260a4c14685b104b2009405482d304d21d9c05e40a981260a3401f802503322b1c14981e10ed60b4c0858268807f00fc1468025052616c416982690de2215c39185cd07be37f465181eb0fa500fe049810f01520a3414981db03a616c412f85a1004a1bc413482d3089a474c3d784e9248e00fc60140a981260a341498259015200942d882d304d20f0c05ec6f119ae30ac05e40a981260a341498ac7021e0a440f080a101660964012844d0b620b4c13486f119ae1ebc27681831a2a0ce45be87c102560d8c1bb80a883073b6c3e083ee81530b4c054810b8de20cfa054c2d30152219c14340a99bf61d0415987808127043c04980a91ff61124148828d079e1c3a054c10f0542024e14682d305260a44085821b012602a4149828d1bfa060c8d641eb99ae0e7c3eb81eb1bc9060e28a85b282170a3401240bd8f6a1c8a054c0a9017a3fec08740a9851a0a4c14881db03a6060c05e802504be1694134809305a60ffc282810b22621c842a280930c1e343c0548f3d102e16f416a410b851a0a4c148810f03b602f4012825f048e091419c833703e20c8435780370216150454a41f184d2024c169810b067e15045a48b6500ae008a05ec183021e0a341498291082a09642d880bd05a609a40498cd70f89060e0e981db03c2043c14682930522060c804826905a6024c0f88321004a0cfe42f8df483e3097c12281f1021607b42a0820d265e015c601418383b60784087829105260a3412c8183127a0b4c01286f119ae306c0f8c04f03da0f0a0c1c5b1017a0b4c1348093004a060c42f8e6483070b4c134809319ae02f419f84e509da060c01992a904d2024c16980bd0dde450c425410f8526043c14684b0821f0a44149828d021e07940ec81d103e209a40f1869504be3c1c1c980250e250e4e022869102d507c614682930522043c0f281df03b207440f882d303c6405c34a825f0b4e091406e80250de2216c011803107b217b4106810a83e305b413482d30e4a10940498e48821f0a4c14682910b6207c41c982d30b8e02dc563818508a207bc2e680250de2335c2f7810f230a2b5c2a18fe90eda183409b813920164a9c09d8e448c1b066414880531b1e008c5aa81c0821f11442d8828d19ae17bc14885cd03de061456380b71d162c5c1b986db008a043c0b545c7851a0a4c3fb839305260a343bb439383e20a4c14682910b621c94212877519c60b4c13483930a3a00943ee86f10c1a14542e343938e4a109413482d3012637ea0f8c293051a0a440f081db03e20e4c392842505a600943788e6687271ddc82e83930ed61bf23bbc44f05a6042c3bb885119ad1bf61e187c883e307841468293052207c4392842506420a3c143c2d31bf60a1c37e830d1cd507c60ed850505260a34148901703e220fc05b905d030a11446b68393060a166c13487d9008e1f4402986dc8fb300942288dd3155611543ec483f85260a343fbc269004a311474747c58f821eba0f8c28d052607c2384c7c50e1107c61348889072a07c23e3c1d70af51a36472868d11d51b4e41f86d3108502f605e86ea8e1f3cac0b28494867f37d419f8dfa8963121401282d3096118d697f83e70e690f0e012806500ce1c3a19fc33f1bed024e31a828701260f0a2e3c4250e4a39e2258c6f10961024e04983468a9f46e42a785c71b8d1f1615682b316151d9e0338065004a15943b3470f8aca1c3a3e1c01b066e1fda3b3c00f00a2013c16987c30de2396a387c04f05a61f0c38787670f8e1f143788e5c910b4aec5b8486d90da4304863487b83322c5242bc857068a0d2c738485790ae39d243ccbd705522db243bc21504711886006802100a2351c1af40df8d66188406f486d98e631ac637486990d20d341a483431cfd21a6743834b068a39f2431c371152912c629683ed1f7d) (ReplayFast.packedGroup 6 0xf6a258c51108d600fc252c3db08f60aac15b893b24e625c223dc11f244624ea235c76f050d10b6228875f0a6246821f8c2ab12d10f0e53581f4877f0aac4b841979486293c4fc8a6d073a065a1ddc943055a27aa1d9ca432446291a1c5c75912910de615c82ab11450d8e4ec89e1072227520c7c5c9031d03163c880c4850f0a4401f85d305aa14fc84f8cb10dee08c469c861b03ce0a54293838b017e0a1c392842506c60ecc6d4428787160a4416a853f213e34e411886f71962186c0f38527052a00fc28885ad10920de41d982870aa21754355865907760ae43f9890a8777290c3768a4e86f300fc14882d519621bdc1c5829503d2174c1bc88471e420efc15c87ad07750efe4378a3e86f300fc16a86f7052232c40f4853f052a0e2c2d688490a22176c355865906f2047c790866b147e1bb4525438b87160a4416a853f213e34e411886f71962186c0f38527073f00fc464438b85220b5429f909f1a7208c437b8cb10c36079c293833f007e0d8e0f4836303d20de615582b91faa3c844624363823e3c8452b839114610cfe11886f70a7e16b47ba8849201a4be42428d6e85270a4c44742d5807e176215fd273023d0ad627c88fe85270aec4d14029871e30f41ca802918690a4601f8f82850f1ccc606840b17ed0a066308bfb0816213212cc4070051095e2058664833f1a9c0cf424789de03e2122c9ff1d8d07be2e5827d07ce18020d0c5e119e1067e0bc8d2282ab1724989847302a9066620892f281a72a1454081a101a62a320c7c5e10302192a0c1c2c9210905fe205882282931c5c2088662826316e4120817e81df2d3c5968b590afe2ce2070c5110df5034e1a88d9a81730b2c08a40a997da0b9a046c68105cd011e0148c3e807f0a4c1408291007e178402385cd051a16c404683a91fc211cc05480b904b230242d491a3085a0afc65480e101a61aea05cc08d007e0a3405480b9084a060a05cc28d007e023405484731fc20ea402385cd08863cfc7998ad3056a18d40cc83fd0f920ce46e340a999ee450c0a2869e811b00fc2f080470b9a03bc14685b1011a02a4098825901720ad437b80b3100e374412340b9807e011c07785b10742029405c80b72346135c1f84131851a011c01f808d015203bc15a81990dee097c122839f10f6091a054d0370c2611ec78782d0811b00fc2f0828d19ee11a43cc869f027e023412e80a90b9e4bc415a89c91036082c2f6849081531d5c67b408d807e33dc146869f0292018c0a285e1008e16c4054818f033e095c046878e815300fc67b828d0d3e018c09f80470d3a15143cc927101de178412f8815066e2f7c38486f7139204c4147838b045a16cc28a80a8832700dc54a40a981522e4c5d78c0517a5011e1498046830b0ea48994047830a011c1cf8453056a066443d85410e3a1dac0058021032607845f286eb1e4506160778047073e061405b81ef0f7a20c4573819906c509c667692a30269098e07c8002848f1c4c001422f871e345a08cc54f230a0462116c85f21e907c63818caa825f25ec3854047850200fc2e48291008e11cc097931302ab44ec4a6412f808e0b54140803f05220a4c1468155030609c43a1842481c30a1c19f404781de0a4c16a8199050200fc0708291051a0f0c62f892704c604bc1238259045a0a1c02383bf03e221e441b82a916c62cbc5b48b4716761c342838378808f091c1228199007e172456384510dba014c0f18047080a2aac112897a825f0a3414883c3052603bc140803f01c20b54493819918be097c6b6812f077e023c43c883703e208bc154870c880b029c0f343bf978a20e45538bcd17262e845858baf17760c3c24c85bf04820e74202858887270eb43b4433f8b9211cc1d481830e7a18041fe81450f4504be119812e845b14ec383822d1bf109c607082810ab9029e0e28d91014d08be1c9833e81c30a0401f822f05aa03840ed81e104e204be468853b025e0832138c29304e214b21c9c2a916c62cbc2358b3a84e30a0411780e105aa078401f85e104e21d42070c2d5045e07840ed8281007e178414885b10b920e4c1df85270a76154c07043bf852614b411782d503c2206c3a84393850200fc2e482590bc216c41d091330726234458683cd0fbe264a1c9c0a5017216c412c8281007e0e848998393201e304a117c1db050200fc1df82d50e0e08bc12f42b399e60aca1facad70d4e12a21dfc1db03c20a0401f829105260a3416a825f077e1d0c12385a50b36169c296855f201e1d443c6875e877f0a4c1df852c87df0b4474643c385260e7e077828d01650e4e149852c86c70a3438442b5851a0ad219fcbc5179a2e4c2358ba085ab0a3414982b581de1c22159cf550c0101f601189b500fa0fda143c0d91eaa4d1a138c12f1e7109a61548b5e84471d94000421ba30617520f5c41d1a19068695a8a86830711cc2e4809d13721cf20aac4430f05043e77b8ad481df0a341408024817b16e433240a18a322b5201fc28d0526009438480a1007e1b8c55a40a1807e0a4c14680250de2060c38482330e0e07a405082a915222d6c5b885bd0d8a15148ca8884814300fc1468293004a1c24383817b03d208cc138819903061bc45e28aa717b62c2c2de82af0d8a237c2a2854d0bea2f3460185210b9a097c0508810807f0a4c146802510f20a34169803f0342)) (q (ReplayFast.packedGroup 6 0x15442eb86ab0cf21aa422483ff054e09447fb42a792520a9c1cb45a7821e12b42a885d70d561a2c0dd803f052a031408f85a714c228bc9098a488b4f12b401f811f021e1c342a885d70d561e6424d85a71f4915463cc91ea895b0ad414a803f077a119e81c840b0cc50ef62d1840b2061043e01f870d037615442eb86ab021e12b215ac03f0e1a06ec15a84ad077a0ae448f846712410ef65308467023d0ad638681bb077a00fc2ed86ab021e1e642ed86b10cfa1aac33c803f0c1e0ae415a8ad484a3094437942b5a3d60ad47d2898d250223f215ac38f0569183e2ed86ab0cf2047c93986f08b4f1a2c2ae85a70c1d043e33c8713057224ac08789008e2729b40878a34877b00fc0dd84df007e176c35586590e260ae41559039077a22ea389d0310cb20ef42ae470f845618f403a470d85aa269c6aa853b046e1c06380932e87174bdc1c5435980360d620d5c443035501ae221806a8e17007c6d044cd801613321d2c3a521111c262f18eeb1e7600042f08387182a179c7b54707807e3a9a1e3c0a3078d1c0e01f89508407080c6c746ff842a37ca37ec03f15351bee2d78f7a8403172410044cd80321332377c6790de20adc37746f1947229c477b81248ddf27144cf8ef713551bae8159061195d1b8e37181348dcf172492746e3827201fc97e46dba2c217f2362cc8919360e4462346c196961a7e5ac8391164d171e2e38a3488c30ae415588cc82173fc4230810a8cd70aac59244e993761aac056811985562cca062c4490746031408c84e8815b19e40564663857241a2325c2ab1185191e6aa8545252918d65158613a2d6419a12bca3b04ae200a1b3c679023e40ac24d868b25020d9c51145c794b615fc52145a78d1623241b3c54906cd168e3e582af0ff1157644782af13d5154e16f820485eb0adc17a43bd861e0ef433242f5936e26ac2bf89b2815b0c3c05642d78fea257c4d589b3081602f2138c30f096d01062e98fa9056e0102111c5530a6907ee9b28aca80a30134028843a837700a437b85c682bf481c28f81c30396470c144831f10ee35e2023cbe31a3500a62d380290bc2171c7f985a70b8e14fc0af80470ba606ec3af85a3094207e417a8279181d06ee2d385c70a7e00a40af80470b5a174c8ff81f9152a014c13c832305e217842e58d1123fe09bc6a240298b4e0a1c02385d300d200a4228848505ae14fc7f9875d03f2088c97c859d0b42000421683cf096206cc68f827103f606ea16bc5d30b4e057c034855c8447114429f8ff30eba4be40008d1f1b0a0b5a014c2870ba6057c2d38069008e00fc28882230e4a10942ed86ab0cb21b3c29f875d23aa23a47bc8029060a133c17a85a30942303a2e7c5d31599088e144804682bf169c226815f0bc23ce42e3415f808e169c0af82870b9e14fc0fc842d062e0c7c1d085d10dce10549758c0f0445173e02385a70b9e057c77c82870ba20a843738ffb14ea10544fa83172372028c111801900ca3fbc16b80e904723624000826f1d7212ec13a81e684470c5c111841e85eb14fc309415f808e169c2268287007e1b3c0af875f0b3a3ce20afc53f0eba4be422691ff1dda057c98786dd00a60c8c17a82f114c6088c79c415f8a7e16b40af80d1083a3f2c4c48eaf152a014c6a246138ebe128c60980531529183e9a98a708c1b113479c45cf8ede169a2e3c28709d916f61548a0087870e8420c8cb281e7112407983c28b670ae445d43638ba211041b186ff114d169e14382908a63168c29893368b370c7c18b841e8b13114400480b50db9157e22891928aa74bf402fc05f22350efe1df811e8a6b0584226901c87670ecc08f453385c200047f944e9818a3cca235c78f0046169c19b83fc837706ec8e8436987423b54017836887873fec53a83a1082a0da63c88c0f01750d8e2208fec867f16b442442878506011a069cef90ee1011e143803f0ba6011c0698025129e154c19f899107860aac5408391150d0cfe4a7833e81a7011c143803f08d60da42a9875d13221bdc1b182ab01a62a2a1e1c9d5072227621b4c287004a174c8ae8553134e0f0c0344197807e15ba023c287007e14442d685d30b7211ac2a9853f004a13a40238451129e3b8c2eb86ab0c8e1bdc658873f03d210b4182819706d23c842cd8a3105562ca21b4c11f0b120aac59541978b72175c3548e93032e0da41558a7b217e3a621b4cb61168a2d3c5b7854d20cd065e08f82ab16cd011e27480250aa614fc23585b9007e144437b8cb1140e07a42de8a6b0bae1aac3458197008e1d7c24b83691e4214cc29a85b306a2320a1b4c11f0efe0aac7508b37073a2d0a023c6f70a220c1435586590c8e0da402341978a2216e42eb86ab0dee00fc2af82ab032e047a2dec1f523fe47a21b4cf210b660da41a8839118f116ce6288c43186e100c939459b86d20d441c78c00808f1dfc2c48047187116262b491c52421157e5968b1d071a2d3a274c4e90aa711ac012803f140e154a2aec03f0aa70f6c2a782ab056e4bdc1c889648a9f0e2c1c883ba8a1f0adc1c7927489db00fc36744b1a00e1eaa235c28708d60ffc394802488d711ac143844d0b5a12c429f874709da009497c85ef00020b6c11881b289db12c4274c75d050d12c6143802502c213a425843bf856e0efa274c44d1831139615689ee89af05843ce44d5807e) (q (ReplayFast.packedGroup 6 0x1642a0816101a70a547cb909e8117022c06982b7055625c42ae897681a712ac0458fb5023e35441d9408b829200b40b0863b0a7208dc8b887611ec900b6045802d02920a541ff872909560d9a03dc2ab033205fc599402d805a022c10e814900f621f433582ab09562cb41ca800280f700b4045821d0bb61aac03680d307220aac3558679095601ec5a640d38cf20aac2558b6700f74a04001406d90fa0522016c08b0bb61aac33c8149005a01b4118811f09363fdc81580d313aa16e4182802b030e07dc22885af0d5218fc35589eb048236341cd82ed07b2038417382bd0262099c03d860681c329dc0c7820481a7022c2ed86ab0cf2047c2f884ab25020492036c3bb043a01b44a880d307222522069c21d00da2544156839113e101b60458799005b022c2f884ab029208742ed86ab10fa00b42dc806d0b8e0e4451490210249022e069808b01c228e2045c21d0116034c07782170722087404580d30eaa03ba10bc2ab16dd03be52f839114f503861558b3081a7034c07084ab072a2b52070c21d01c228d41558b2c81c3034c25583bc81a70384115808b01de034c0a484ab07fe2b5410b841301564d42069c14904a2036c06940ef8116088c335821d0116088c47780ef2231088e045821d057e296a077c9bb0d561a2c2da931e81c3088c10e808b052a038412b841108060aac41040e18b6a12ac15580ef24e6038212bc4e90cd5088e10e808b052a16d4111825708221e1212bc5c70b6a088c4dd86ab09560e442d38a288457022c115425189561c14401422b89562b541c5838d04560adc93a422b88c20ab44a1422384ae28b2045c08b0292042e20a87288117052404582311eca0a54085410f8c461584099410b89562b5415e81491b661154244828104a2176c355901f05562cf2045c21d0956150c0a4808b08661b5c6d9922900020534111408b82923fc46d98455021e08ac29a82a70116042c02f410f82920a547b290bb021d0a9e0a3875280bf14d402f8f16821f043c128421d843a18f4614421d843a052411b82a7121214ec17f92df000215b468f81b30aa2159a153c93b09560a9c11b8ad508de15bc74c8545232a3a64155811f055a3d2a237c9bb0d5619e423082b712e24a044b2446193e20e344f542a782920a5411b821d1eca0a9c17f85f5036615b407492e908bf148467442a7843a052411b8f650a6a05143528222843b0a9c0a482950ba610942558321043a17d429d823515aa15ec07485211aaa02640ed83890362269a153c21d029208d47b282950ada0a9c17ac1db0fb50a9e11a8f6502c211344d392f1141a48fa10ec295046e087415384ab15aa174c39289bb0ade1aac22f8e990a8a465417a445f8b6a12ac0708c5b1f490bd633c901f0a361534237421d82920a5411b844d1fe23d9417a856d0a6a0514111807504420874230852108be207a230d1eb08c10bd60a482371eca0af48db8488854f0bd4153446189561bbc140907a885f2b7c2068abc86c727c420189ec829300fc7c181490527145c2558ad4829300fc1b18149089e16bc21785d90a823b8c230829286f315140f941498292428421784ab06f240e46bb8460829342842558149206216e44ad842f0525169e80f8ad4885f00fc2d382d513761ac41b1842f1192150411a86468b4f00fc850455da44625ca256c2b7023e488c4a8414986f205221b1c4ab007e0d8a233c30d04b10d8e256846706c512b62ae84678a22119c15c84ad08ce0abc05081870b4e175c3558679096e0c2c09245a78b72273a2a8c5210fb5119e28880a1030e15441bc85b908cd154628888870b7202840c3846788ce175a256c0a1030e26ec233c6ab0cf212dc1858ad48783206c54a439f861e0f02050c03f1f0606ec05082dc86cf2c240014149939e0abc44340a1852a00fc0508149209a104433185a2829314440a4803f0376000c2ed90a10d56126c33c8e590aba0d8e15585b285bb00fc26f4149829200fc0dd84de8293052416e840d03760d8c1428ad486c7052416e84110cc60d8a16ec36301420b7415c889486c7052401f8363081a3c721b1c03f014241320a4c511029211840a4803f0527228415789fc8293028416e829305560ae444a814911760e441cf414981420b7414982b9112a0adc81186a91d26052411b8467110214ec484861311f10a4e01f855d0526408c355803f06cd0a4e81186a91d26052401f80a1046e119c1498a2d0a760d8a233c03f014206ec141904d077b0e3456a4363921218d20a4c29502910a9e52f8a470afe28e20a4c2830a220a9c05082dd057222542e98149007e06ec2ed86ab0cb20d8c81d890711f642b4184868c86c7174c05082b902920b7444a81bb05720d8c47b838d11c90d8e2ed86ab0e56407c34642a78a2200fc7da803f014206ec1538a55145e0e3450e42a7807e0a9a0c4c1891c650b5e437885c856b214c42c83091085031642786d2817b34a47af836281430a0c01f80c50e1a06ec05e864b01422992062c0bd0376342205ec0bd084602f406281bb127902f614a80bc854f0ef481886650ab902f601f81bb09be0a9c15582b906f2119c81c80bd11750a9e01f855d0b46199c8184251901e291c3338a38821f0adc16b40c5856a0a5401f81bb021e12b406285510bae1aac34585a705720944490891f11f6484c48842518572) (ReplayFast.packedGroup 6 0x2fa20d7c86102c6435204bd1871fa2123422684410bda15ec282852b0a42025c19081af03ca02620d7c48d0bda15ec22691870c2a003402e848d0bda0834246844d0481025e5128c1d17d223cc5fc8c07184a025c0e0418990d231745128c1d133a08b40c440c3800e005c37a879b0e5e1e8406180970d91034e231844b0b22162c21c90db0c02051411080d283330f3c98740a7807e06640538714833314442da803f014e06bc2eb86b10cfa0094237803f0a12282a053c1cd0392074c0d7803f052a0a5c14181990082255c0dc85110052029c18e8a07023e0b5c53d8a6d0436375a0ccc297007e063414b803f14de0a0c4f185bf0c3607340e481af134e32c40f68a79037228dc08f84990332151c27186830cf23bdc51241b985060a5c0e881d3007e298453389db08c211dc53281c50372087c53485c91d1a0b846e744778506186c0e4803f134e01044394461807e0a0c0208460843f4c8c4f941c5808229840d781c51b22087c6d28a6913761ac433e846f9bae047a18ec03f0c3606ec658802926720c7416b83c9038a364437f85d91eca10942b540a7837600a499c853d0792132c2cb80a688c32f9c530405f80be176222fc0b5119d090612091a4885f16b42f083988823187c58e440b88a21b4212bc231033a095a201c14f20210efe24f851f1aca06ea1dec51124450eee6c08ace876733bc1678ef100e90e6e51382ab164106a60d4819500450dfe2cb85a526050de60bb8dba86ef04e409a807f0c99064e01e819286a714840e1914d05e2116448b835318410cce2d6833286df04fc0a0906c858721ac40c82c310650d9e6fe834b1be90d8e1a28df686c304e48bf8136866714f474f402980520c1e18c9338860708c40ce876a85db1ce401442e58142063a171c44909210a9e1d5830307fa0e0c23e42a38a7e304c25e8c7084e73d8401181a904e50a4e29f84a3032a133a133c8e10409095e3b581ba845708ac85789fa84a3302c2984247897614c2120ccbf22d108ae15482ab1421088e3c88830843b2b2c1b0421788a202d47e3933684030c3451441f3a1ca0e7a0d0c4c31f99066653c850714dd063e74e89fb0572232a0c6c18d12a60ab44fd418d856e25d20bac2a3192a16dc6174131830235aa097d0bf023d013e027804b0411045e6de817b229904162d085930a3903be029858881a7112c8178cbb00e902ae027833281270104012406d80b2114c7c3813500fe4c3c6e840558fc6266a002c18d0336001447040458806442c8558362808300fc008c293002100b62e483a1025d00460a4802d008216bc00890f10a8201140b0809300d901160a4802d08a601042d780110c8a06643558045060a19e48158149005a114c02085af0022150402c8055026e041408b85ee80ab023c2a08059023e43f42c24045829200b46e88011808205240168055008a14e455f8ea900220b84172800121624d0a008c453002204ac92c4045829201540b0804480ab01040a4810b00a901b694580e901a64a2c0748ce880ab0104016814900aa011477c8093157e03a422f4045808a01b40cc4055829201040168ef901260114055830500aa2afc0748ce901a7078466a405580aa3a940cc40ab829201040168ef9012602ac55f80e9046e3352055c04523d6052401684530082342c03685d4812702d4922406d877e24ec256920d0a923e6a02ad06120561bac25689c0808b052402085af005a18f422981a10bc2174c255804502ba01542e483a11b4a180474586fd12f6060c29686fe80ab0524022815d02a601042d7863d09560b245f685c912f613bc0988aaa808b00b40a480410b5e114c0d0804505ce17246d29347042a4cc42ad870e808b0524020802d08a604842e984ab059601540498ad5008a18146934045874204841658055059216bc22981a1040214b4055806d25fa028c02240ab88a604d44a0837303c6091a036c45306e646aa02ac4530156157c0998373262e0042020c149005a010402a84530a82009c7ee817505c6034a02ac06d029201540ae80ef0082063c2e4860108aa07cc2dc856e83e719c41c5418f85c20152098c0d9010e07ca054c4770ab640d202ac05505be02a2049c6bf012502a60208055059605240168453052a063c2f480a906de349c09881490956085c919904903e5085e25592fd1f2207ce302839282630d9416486e08153114c14a83650596011409a807f261e3c5c09880a8831f01b42e98725029200b4020805506ca114c01385db0d56063c2a281f3077d063e23c85fc80ab01040368149005a12ac17381e1052a077c0c780550ba62b54212868e831f0b9c14a8453008a04d403f930f268e1c3c78b813186ae0dda020c149005a01b4020813102ba150402c909f030e06640c786aa833326ec2ed85d70b7210ba0c7c6791fee047c2c282ab104e2cda098c149005a0104069c05908a615040694125a61e0dfa020c04100da05240ae83bf01de049449d83db095a1574183856e824b01b40a4815d01de00b429c806d02920efc229813123d617543558379232d01060368041024a12920bfc5db1f36152449d4125829200b40368125026314e422985d3052a148402084251afa35ec2f74125805a14e411b82e70ada4ba48b840ef8ba61ba415b80e18f0a102c2088a3a811713944a3406d80da052401684530116))))) (q (q (q (ReplayFast.packedGroup 6 0x1f6a143c2ab02290996886838b05a22974199804114aa09940ce828684cb0b448868a5d066601041328a5486670a0c88642d1852e4432132c08d0715088628882bf002104561108b51022a07b601f89f1057223040f68b0104ae0e2a014c22116a204543ad803f13e20b44132831d0052091c84142d18dee00fc7be4265833a4bda08ac03f13e204541108b51007e2d2c1418264854b0254784426593e2010408a4221852e2c040f6c03f056227c20a5c181041504561588b00817b152c28691bc81730e8c221843d06d606aa054c0b9007e118c05480bd00c2009205ec265007e02e405490d48173052c3ce8fc50172172c08a81ed0179045605c82a5070a34a2069c015045502e667b813f01521a7411082d0815302a43ce816105a902a62319027088202e405486748173135c05c844101a6191205cc44108c60ccc05c843706ba007c2328114817316641d880b90c010cce2318441134a10ec36d83af1d463bca18eced103750c66155803f02790c260f180f1026907f684d8ac283e714a40da413d8ffa04f40f981fd101504f617181f31016203418a88050ffa04f42d141f383e60c2440241f383e6243c3f24309862a0c244064315862a0104365431585061b2a184c7f905520a5c3fd42e3852e1b2a0fec38f0ffd04f628c842f101e488c08f40358a6e0cfc01a4061a04e3e0a01ac5270069016e3d28800806b448c01a830900c2016c8148315006a00fc29b85730af604f4171806100b640a418484910892218405f81fd1b4d04f629b92f9237204f218ac03f062a0c6427c8351057228da18cc2b914a10c56499891506a2240a184c035037606740fe85ad0a6e1444674928b05a90b8e20e805b00c2124a0fec52700b600d403085370f8e132c90284a100620b8c191405b95fe0c242348069121e0c5201ac52700c200d42258efb0c763f6c29b88e2806b0c240348035011a32dc02d4035806a018431d8537240e112c1bd83830a4e1e4a01ac0610c76112c29b85ad109217bc1aa810503fa00d42bd40618a4e14dc2bd81d500c1071e01c80ba80c314dc01f852722ca01840e34315807e08dc32840618916121c03043098a4a448a181c5ad1b3900d62629259006a016a15dc3a50bed06a622985410351060e0ad818319de01d2151cd4d06320214298429990c221c213cc1e306ed09de1b18dfc824b004c092401184ee00440dd819d12a109de464801100262542120c2830125087e10f8a350482296c1c6841084e7047c2888fa484830904008ca6500220a0c4744011802223a2120c21f03761cb4464824122ea06541508415098212c2120c25712a1087e4648241043e29ea120c8c90b5e178428e8950843f14444dd86ab0d1619e42da811f043e299427a8702843f004c1ed421b81b2021c1c94215806601fc09480ba842314e42bb41f3855a1fe208cc03f023228ea0f6c98f08c6436c110860083bb11e439b41d7842a08420e9c2b70f01071601f80ba838300fc05f41b99a0e34142f741a980b24062092c19d037502ce3b58299202102362d6853f020a067404693391ec2218c2f7408d8026041409280b306660232059c013035214a405941a9824a128c294819d0dee0414009853f066618cc0fc82a3011a009413c870a811b128c1188cb125e207d414a808c824b0674082853f0b5a1d7c09285ef06e208320a8c1050665049611880130521041629f859f0bc216542ce85a10bc61bdc487819d269a12140618027000210d404dc1e10419009e0f081b2802714fc2d6845300b2004c28e8eab020a009c2ce83dd033a030a009c53f024a054404d819d08a6016409b8ff506221dac009835720b62a5204dc1250a7e374418a84531ff2026c0d4876b03c209ca0d7c19d152904960928021003e003422d4125807e0674092801d00b216b440e8398824b016429f8ff5035e421c22981b906ae374418c8ed7024a416c09b41b98a7e16b44048d40835f0c0c95380590b5a147469286968313438c78c40eb96c60aac075415993fe32e2075c03f14dd030e2d684cf0bca16a204bc421091a112c7c084930bce140404b844d20da18c48e586bd00050186246844d230e0184050915b01d6030c3988493091a11348c3806101423f44342413d870a410c1ad90630042003433440eb891a17b4226918700c202840758fd1027a0c8401e84c50f0d04f68c3848d0bda113403080a101d6076c39140c39fa21234249844d027a223450b80c310fd04f62268d4f089a2b84061c16307c1018603080c30a5612342f681d50af503ae0eb81dc818703ac7e89187018612ac1168061030e1234220844d0bda124c0d7813d22923d4415c8914827b197433784b70a0a15ec86a8235048103ae0618061030e12342208fd1230e294451b8a4501d60e740f9811e81870184246844d0186299c44f82bb033a254a075cfd1091a11340d784928187123422680c3091a11347e89149091a113407582b911e503ae8c3848d01d6113418482b9120503ae030848d089a3f4424990d52292090415c81630fb61f8447980bf10c213146ed40c38572249204bc6150b8a007c1d583f701d604f413b80d880c312342f680610a4e481426589a915264372030c0970ae2448c246844d230e025c11980610ae23f441908441045a06241c48eb7018611640ac80bf10c2390c72086c9069a) (ReplayFast.packedGroup 6 0x11c003803d0542006c1258249048616942e880390d36114405a8bf100460d3405e81d502d201bc0df80e901ba09bc14181af150601f478283e304a901f629d85d11e2e0a9c11f832d01a601f20d7c01b0072114402380b50492092c121869b004602f40b48007037e0a0c06e8187007a0a841a6808f04760fb422d821f045505a600d803908a2011c05a824904861a6c05e803d17e2001c15085a1074216bc56282490496090c34d802306b203a40ea8df9026a08241b487891e2e0d7429d8335066e09ec34882831ef20f841b340bd808e00e405a82490496090c00d869b0046001c0978169046208941ac80bc82d303a413681e6825f14ec11980e9130502f601c85a10742114402380b50492092c121801b0d36008c00380bd086609b410140bd8486092c09a83691cbe0cdc1f6822b11d21c5405e91bd0fc604ba01cc0470486092c12480bb04b600e41724047807a090c1d093370381001e01e824b0492090c2d085d1074216bc14481db000e00e470b81730175001e0f081db01560a0c0238249000e14ec4b1820680fb08ac2ed86b10cfa13c438a8f790b6a01f43f189cb0a9a377a03ec265023e0e3494a854d1461001e12182490a5a0cdc56880070fa203bc7c14047848600f400d828303ca11fc7bc403d850600f4124824b02d2012c01182f10fde0c4c2d0859b0486174402383d10575011e121824b0b4205a4025859b008e0a2c11981af007a092401182f10fde078c1898be3060a006c2d285d1074216bc0f8844308ea286c5c1923108e20ffc03a8353037e09ac03e81e70a0a08ac2ed86ab0cf208541cb84f0842b085481582691791085619f8c89071a311a03ec28b03b601f46e741f1807a092412581690096008c178801b07420da457e82431f05011e1218f83035e00f4124824b02d2012c01182f10fde0e842d78451008e035c50d92ab1a8a1e241e791f0808f05a4228803d0492092c0258023062616842cd81af05e21fbc5f182430b4a17441d085af0786085478b83d503e22e0c023835907fe11540df85ef040614b40ba87b10e290f0e228803d0492092c0b4804b00460c4c17887ef0b42166c00d82430ba204cc15dcdaf01cd06be01e8249049605a40258023062616842cd85d1082a11240734169807a092c12485d1074205a40d7802305e238ba0d7c1af0492092c0b482bb1d6106be124853f035d0aee1d0844f0a823fe415d41698492006c1e783cb02720ffc20b824302d2061c0ce8243031e090c00a84df249242820b4ca950a820b9201ec01b0492090c01c803b007a00dc0c980070bda105c09c82e48037092400d8039078600dc0b443c38492006c01c8007083229d41e1858914360a0c0b540398742150402b87bd00722a521e1c249003605a401e8007082e090c1724169803629d41248007082e090c20c83a102d210441ec416988a20a0c0b64007801a001c1d0802f0bda11440c983c31dca096c1e0401b849616842e8860b003605a420a82a10892166c07341698492092c00d85a10c16090c2d285d10b5e0a0c0b485ed0a7614fc3b9816d081609bc07380fd083a3af40a0869106ae0fb42968e1d11d21c542a490cb056204ba1f0c53b0a7e14b41f683ff07c2387220ec24900360a0c0b485ed0ee6429c953807487c3090c65687150be60f8213dc24b049216942d085d10bfa18042b1827b06ad05a6141801b0b4210cc0b68ebb02d2286476143bb8a5a080a00dc01b05060eea00dc01b0b42182c7fd82a108923ce456142558506076c07c8f78843f176c355863904aa09948f2821e882300e405a82e486d3092c3c492ab1e2d07c62e883a1082e38ba0e0c2831f0501f600a80eb03e23662028c02323aa02ea00ec4af067d005e1448017079e070200bc28300a2005c06a824b0ba2442200bc28900a203542e8931d0e160024240803f017e005c00f83ad003a01f41c3824b029a245c18186fd0c164612028c289007e02fc1e783d106d20a0c02891850822077c0f187b90ca11046125803f017e16bc1b480d50ba24c741d6801f0506005c004801d00fa0e1c0e1827d029a245c76d81e71c8a19421fdc47312c24a7a1f0c5db0d6619cc241828722190f5e1558255128a025418a43b780821c4206cc33b1dca021e04383e1230a2b5c06c433b86760f5a1cfc7bf0b060e7a043c3a125060fe404383b681b3036496c43b7875a007c00483b71dc90f861d08f151dc90cee3c880bf06762bdc1d0877a81b3002400692c501b10f5e1d180be876f225c25d83d6876317e410243af83b607542bc41f18a0a142c0f8827687470e846ca436f86de05aa1cec53b0a5644f21ccc11f0a223fda1c9d10114cd0e0e00183ed091e121429683b685c700fc1718314853b00fc14e4315905600fc1c183151049033e0678e6f0ab201d21c1c82b007e04f415b86cb0cc6095c3f34381855620921a3c13d055620a2162c2c50b56112c2a091231dc643b4145829703ca0d1c4d042c585620a5c3f4425d858a47d20e3c25d038d0dde32984e08313178c0c44089811209321b5c01d09990d8e0088a7886bb05147c8435b85f20e047b4869286af1734235435589ee1c1a1a8c3ab0fbd057e00983fa80a31bdc0af404780a2011a1a6cd0b0e4902360ce808d03750cfe19f8b7b051a22e219fc03f0c910cce2938f61020e4cbc52642d18a4e)) (q (ReplayFast.packedGroup 6 0x67c1508b1b038e0f640ec816d03aa076c6e785ed006715ec1f64027807e03cc0b681d9199100760ec8ce88037005c0cd801b0c160e8400385af00363e342e88017051200f41458a7f064a00741ec834d004e28cc0e2828306f9009e01e800700363ae424b8017030e0a2c05280a30506435400a86290b010076228801722b6005c2f683a1000e16bc00d8f8d038617440bc81d5009e3ffc01980228037005c00d859d0ba207240ed84fe8037178c00b8eeb03b21b3200bc01d002e006c20c8ef901a2001c2e883a10b5e3b941e980af0bda179c0fc8d6b06a2060404f401d802e006c76187ef070e1064068803d000e0e8456b91851d620bc43b9809f00462bdc2f686fb006e00c4198820d0426040a00bc01b083203441d085410aaa320418d80f5002d006e141801d007a0a2c003801b04be3fec1d085af004e17942f685411f1a0f641928037008d009e1d0801b004e0a2c99b800704be385c05e4027803a006c7fd828b004e113c22880a1019205d2013c027113a00f42d7803903c60db402485ee8073009c00e803d0b5e17bc105820f0bc6207408b8ad71dd60dea013c01d003600f41d080390bca179c1ec809b00a217841b680010eca009c99a869080a31794118820d03c6335201cc0390bda1504141801b07420f64003801d0b5e3e3401e8325006e097c7fd828b008f0d8405e403980720784103403b87724cda01cc1f9003a001c75c84e7074216bc76d8a410066252c0f0800700363fec14585d1041a078c01b805300ae0284978827d25ce11fc19740338ba20354978827c803b001c00d803d05160e8400e852d0a7608cc103820d0066179c1ec828306da00047888026806717441d085af1d720604254800d0d4e20c499b805c803b00cc305801b074200cc3de803d051604bc00e4033800e006c12f828b074200cc01d853b0faa00e201dc0330a76006c01e828b000e2b5c01d801d032604ba01dc5d10b5e0fd475c4039a66e02f2019c01b1ff600f414580070ba20e842d783ed003a3ae41fa9337014205d200ec3a10bce33a43a483d8803700f414580070ba20e842d7801b0bca14ec75c801d006605f401c852d09521a9c1c181d101f100e60e180338036150429d803d0742001c2f285af00663e34561803b003a00e427e869501f23ae401f81e7044a159403389f70cc100ee019801b0a82001c2f2828b1d72078401f80ab13ee0a0c05e40398036150401e83a1000e17942d78f8d158600742e880031de21e5434a826303c21fac351847e8067006c2a0853b006600f400180070bca1744145801d007e14b42d785ed0742080c0738daf03de03e416681df0fd500ce01e80070036179475c85d10516150429d803f1ac602d41f6852d0b5e17b404783a1090a00cc10181e701ce081407e83ff082a060472692f1091e32b413e85db0e36031c06f4033807a006c2e8828b0a8214ec00e803f0bda14b40ef80e71b5e03e41c1401d807e16bc1d085d1000e00f400d85e51d7200ac145801d00663b6c10140338a760eea015cd1502fa13cc254401d87421744003828b007a006c2f285410a763ae407285ed0b5e345456183d307d600ac89d826103ee09f400e84a7030235d429683ed040a077c023401d803a014405180bc805716bc68a800b034a02d401984a9014213cc13e90d5003b4bc42a9401b81a600e4015801d01d2005c01d8079000e3ae401e84a906720e842d781f90046028c03f85d100360e842278db506ea0f8c3a64079803a001c0158eb9007216bc25390511325011e6f58de10a5e18b201dc01d0ba200ac1d085af20a20fe201cc007005600742e885af20a20d42015c01d01d2005c1308ccb19b2330c015803900420ba454a8f59198a032c03c86190c1205bc0b88ccf02f6334201cc5e300723b4c000814d0c5d00e62f185d107420ff477586cc802f07e401e80070ba20e841e783f90daa0bc422a838715ee0c9400b85e10bc61c249778687040e086460a814d0489005e1d085af1d72069c4fb8016803b07e401e80070ba20e842d780d5003a0f3c01d80470d4e0c940118181062200fc01c40478bc6043417991f6803b00f414583a1008e007403e85e707a60fac098800b18fe0f02098c59d01d233a413a914d025d01f600e80d50ba20e842d7801b00fa071200dc01b0781007602380d50742411c05a83e7026200740868432825f04bc1f6410d9eaa000200ec0e90742411c1f582a1007a001c2e885af021a016410e86371996336400e8ce8821b114406b820d0286043409a4131816a114406b80d5007a001c2e883a10b5e178c3728b7d086e1cd48a587630295011e0f08047016a03a466a8432808f011c069c00b00662a5205ec0a121a901f62278c7e808f03540e2403d800e14fc0828eb9094206740fc804701aa107c2cd84d1007a00cc0f0934e807b001c0828eb9007a067429f81f9008e03542cd84a1083e29d412880d709460e84181828b1dca0bb41f58a95065e078c0b3847e808f001c0828eb9033a128c1d083030516220c20a80471e260bb403e92f1149a05d203ec0070a7e041475c803d033a01f418f80e909760dfc4c1407d800e0e840828303033a011c1768f2d0a7e07e4145842d05064352023c007020a3ae444183cd1e7100f60688419110500e600b80ba8037002c09840078b4a00f477f828b0512) (q (ReplayFast.packedGroup 6 0x1449d406180920014030803f0715018600a85db081a0124002803f1de9012600a85db00920a0c01f85ce8093026c234803f002a176c1ff804900c1027e2068118813700542ed89bb05120a0204bcb0f015a2c42047c63b11ce0842045d1e5251d02265e38513174501fe63d830b040101f60a2814720d901e620d8469012e1a7203bc03f222901ae5a3803f1bc5013e027808a80bb29241558b4080af00fc3d34051812a161a027c2b707e101262268d0c808f01647ad403d86320c5201dc31905c500e60ce85d880670dcc7f2813900fe0662016c391022900ae01f8a28805300fc854401d850e099200bc2f11585002e0028ef9002e0a7414680290b9a002c228801d026e016409983a1266e085c77c80050b5e1a8437b836d0002372a014c00b08a2007409b80591df20e8481e8217266e03a40998ffb002e006400285af035646e401c828d0d4214cc00082ff007610cc242852d07da1d2c17d82031c3a09dc0ba8dcb0082029c1f287ed26c2415c155845716b9007677c8017000a0a7401583a10052411c77c800b042e03a400e80b7002e00142d7802d21360c5c17885cd051e14b4344402d800a00a439f800b0742411c00e80b70146085c2d78023005a28cc0c08173196207f2016c01d08a200b479c882d14fd00b601583a10016085c051800500521cfc0119047002e00b40718032805b00ac1d0800b042e028c014873f0046411c00b802d02a600ce11f8ad7032a00ca016c3a10016085c05180290e7e008c823802d00d61d1405c8059044e006a016c3a10016085c05180290e7e008c823801d007a073c016403d8742002c10b80a300521cfc0119047003a3b4c016c74f1fe62b5a015c01d05fd00a620a83ff003a02dc00b8019000a00b416982ff0056150429f8175008200f4155869f005100f61108a68805b0f3c77c800b0742085c074801d016e028c00b80050b5e00e417f802b0a7e0a3c11882e702561cfc01e802d01f20ec41f48d97146500f600283a10b5e17344a5824d26ca0604133402b803a002c1d08217016e028c0158047046200f2023c73f0d7100ae00e82ff079e002c77c83a1042e03a405b80a3002e00142d7873f005a011c2d2859718260a3c07c8d97005628cc8974047800a1cfc00e82ff079e005c023828f003a0bfc1e7800b1df20e8410b80e9016e028c00b80050b5e00b407c83e91b2e008c519817d225d011e00e80b70146005c1d0800b042e00142d782930992008c1269257005900f600283a10b5e1734194824d02ee2aba01ccef9002e001414e401d80163be42288019000a0e8400e8415079e00742f18595061200e440980011ba21f3201cccd9198a178c08e832d07d60f8c7758f4f19863ad4084862502360baa00ec5e30b2a36543e780010d7e1a541fb870919a9005e77c8451003200141d085af082e171492082971b2a005c2d082d3036a0d6c000401788a20072005c451001604a4091801723760f7400e402d8caa14b200bcef9000a0a740858ef9000a0a74005812908ba08c400b80b70246028c0268019005a40441338209040a00842f281c903b2076c06e808907da00e41e782f10d121d2a01cc485074216bc8238e4d0ef2123a016cef9000a0a740058231024600646a582e6802f08cc00580a3002e14ec094800504123e2c21981890001002e016800b003e00e400bc909046a005a01cc3a1266e002c18b8831005a11449208ffb000a1d2c0ba8041045e32341c68c4880170e8499b845124823fec01c800b064a25bc0ce8033837605d2005c005005a00e411883a1266e40f41ff845124823fec00c800b00a6451418f803101de08a4102828f03ea01cc1d891c70a0a10dc22a81750126176c3598673006612242418ad8807300b411883a11d1601642a0804d00320014808801b1a96008c089860b223a0002019cc4d071a3242016c00508a2490477c829c803317840028019082e1404305801d08a214a420b85010b9200fc14d852301b100763058f390da100662f0801d0c160064050819d000a007400c809305b900662f08005003a00943058ef902aa00b40778018805b001400e80250bc23fcc541860b024207fc0168699006500b604987991df22b540128153005a1ea41c68796805b024c3cc8ad5004a17242d781dd0d6e1b1410d802d17fa11544e3822f1919006600c85e11fe63be454185c9000a08c4055803302a6077407486b70a5a101200cc5e11fe6182c2e483a10b5e00640bc818115ae4cdc118862700673be422882e7021e0b9c0168bec803b00742d784510c8a1e645418174805b01cc016401d807e063a00dcd3b0419005e9888db6800f010426f40058506009c00d8017007a0a2c00385d1074216bc0ed803303aa00140cf85e5003a0f741f6836d256d001600b828b007a006c01f81db000a00e400e4005804e11442e88007051600f400b828903b600cc01f869b000a0a841a681d9030e16bc75c8d15092e03e419f804700ed00ce00d8017007a0a2c00385d1074216bc024819f0bca00740ea80328093009c228801b0512005c01e828b000e17441d085af05424cdc6c090a7254e04ac00281d5009e12e468a8048809f2b2c18084030c4101260ec826301f2159c1d78382808f00543144039802a03ac1c9850b00ed009e14182890b5e0e842e88007007a005c00d828b004e) (ReplayFast.packedGroup 6 0x10e0278043007e4454502404fa20e010e01f804300ba0904035404380d6010c12b803f009d01ee28a800280eb0e3c0014065861a000a021c03f00860aac8754043917e0ae44f74031807e29a2007c07503ca00c403a858f0b16003c0e884fa801f00c400785e90aee16b42d583ed1abd00c603a803101ea003c67f807500620404021807a8063019401880750bd616ac2d785b103c609e414c406580ea03ec0f18064806301d401880fb03c607942888cfa80f7003c6ae40318a2201ec021803108aa16bc01a854500ea1b0c048810103ca35ea048c0750bd616bc2d88279012101ee03a85eb0bd201ec07a851103ca06e203dc075001e17ac2d785b104f201ec67f40318062027c2d780750bd6162c2d88591016602a413c407b80ea16bc2d880f5017d00c604f85af00ea16b42c58591000601ec05980af1ad200c435783f2816701d42d585af02021092057c5af0b5a16c46998119061a10c2054c0ed07ed027e2f58490813b0d24001408b8686000a03fc33d000501d60078cd280cb33d4007c06505060734007858f0b160274032870f00ca0a540ef85ab0b5e01d4392842519c101d603285eb02b64b02032c5b100ca08cc367406583c20194007871f105e08e42c7858b00e6075a032c00f00ea01941e2807f027e077c663407f844a391430282d880eb003c2c7858b03c207340ea928509fe01fc19c8e45268e1a42032c06501ae01c4031800f0bd6162c2c985ab0b5e16440e1828926b2084c0a683f709221092032c00f0b1e162c03a806500e607840eb4075801e17ac2c7858b0b5e16c404581c3051205949378075013b0ce4643408b801e070c14485eb0b1e162c2d585af0116109424883e3190d022e2f584950b5616bc3928d30801f16b42d5800f0a5a003c2d685ab07da022a04bc3950005022e0ef8ce6801f077c0f08ce7039a333411b808b0b56078404b800f01d624bc26d84d9013a035c22c8cdb071233aa04ec5ab012e03ac26c84db039a022c11b81e1001e24bc2c5859304fa02746b988e70c2d02760f085e90ae608dc04581e1012e003c49780cf0bd20e243c94097846e022c497801503c2339a045c237051208cc2d585b1004a462a007c2330b5a16ac2d8800f0aea4cb469e407f8bd207e438f400380fe0a5c001407f807e3de2001c03f000601fc3304003811612ac001803f073501fe04b808b0316024c02486ab0cf2144404e902b0b6a1a2c01f8ef509ea002c03f40978116062c04980490d5619e4288809d0b6a1a2c01f82ab1dea13d40058096813b00fc890811e811700fc330818b007e3bd4092833e80cf022c132405f820a183201ac05f00ce049401a80930096018601f84f0808b00fc0304035806a0494033403580ce00d4025803f013a011203dc407013d011685488e9008a01ea04ec067006a012c01f864f003a13c400a90a90afe018203dc015215213c4356872b060a3744030c06105622bea01ac05f00ce01ec2f0844d1e7200d4001407b80be113402585d303d60a7201ac09d00be00fc03385e1089a3ce40548035036e0c8498780590db900d601a85e100be11340338f390ba600fc03d80a9076614b423489bd1a1a13bc07c90b903c603dc36e409d889a07aa03dc44d1f9649ba033c04b09d900d602680670ab20b3c2e486b5006a00fc1d3807480cf00fc0d6842b00bf012c148404d804a012e025808d009600fc026842f0bb10136026809d007e019c038805e80cf012c0268035137a012c24f8067009a06ec2e4851f05aa07246d985fb09f5019e025804d006a019c31e81bb0b9200fc2ff807b0306477203dc4b31eca1762033c7b3009b00fc2ec82950b92012c0dd81910346019c163836500f6061c503804c80f716b401f85e10242114446784c7097e0f6495492b0809b144401f804d0bb61aac03d854f002101ee31c85d307ae08f42b74067809606ec0c885c9013a180422a829524521cfc033812108a2131c25f8dab08a201ec22f83d280f70f8c1e340678a2200fc026878b04ca0aac0f6404d80f60382025c04b05964d1a025c283008202bc05a8283008202dc04e803f00961444033815d009a36942e4860108aa22d4005878b0f5202cc63e90108167099463b8c4110ca322c177811880cf370c025c04b05063ebc05b815d059200fc0338ab717da27fc7ff80cb24dd019e05b8283016a012c0ae803f1f5e010404e80670192032c06386e701660aac05e40cb801602da026c00b076d012e05a8283008202dc01f804b009a016406480bd05561b02064c5571aa902f605e8264818f2a244f98b41166a20942dc90f6817b2bac008404d816e027437182310bda0b247ff8d5b0419012e026804b1fc604d205ac0b71fe2058405a80bd1b6611b41138e0f05cd02f61658db0816b0a0c05a40b980820b7205bc03f0506001a04ec4730b92409c020809d007e18042fe84df088e02dc8018bec816f0e1423840b5808202be01f8872813b02742d6867b1a3a395416580b5015e11142178783093e387a05ac5c926263f7c1fd8d2d05fa0612057c5c90b5a00fc2f081fb1de502762d6803f0cf6347404e847312c202bc0dd904306f20612057c42f076902ae31981ba814f02ac11b80a68157149419540a7866613b2052c4570229028e3808ab881370e5408c40618b7a27aa024c04900c21e6400a89bb007e)))) (q (q (ReplayFast.packedGroup 6 0x10943928015003601440398321046a39aa00ac28d052a0004392842505a214ec03580bf1a06009400a8e4106420dc465c81d91b5100561468003000e0c3402782b9002900060228027008a24241468fc1046a14ec00c8cbd052a00040d982e111ce18ec051400180024b7c858822325dd006614a802b05c200c417a8cb903c61f6c2828521046a14ec2bb854503d20b440038011224a0c1401e8019036100f611a853b0aee000c1c4847e80630bd44d3402b808a4c6c01582950d0200c201ac1db134d00c698d829505ea3b840ac402ba636055c01e8141008a24240218003046a14ec01a80a9005600c42f086030c16028a015c2af005500c62078053055e00c2029c4570d8d00d61468053057200d2003c007013502a600388348143001c6c34093800e08aa046c00703190226003818e80e7001c116406b800e2182030c007146d014e00389fa809f001c522404b800e2dc2024c007165d00e60038b6c806b001c4654031800e24e2015c00711650056003890c8023001c5b4803f0161001e0088007024a014c276400780a60054003803f0095004616a800700720014003c02b011a0184003802b011a004415882ab002a0a54581402b805609840088035007e0aac49d8049077a013c1ed402b802234d40cb4011802200ac01f801509bd00ae04682d5002300fc01a80110062049449d401180560042034c09704c9018600a8060806300d401580150062004601f8011077a047a015c02b00a70a54003c283000d00ae01f8035002a014c01589f280a700fc00a82a914120494156893e8093047c15b89708057174c0344015802a014c005802a808b006c17f402b829200540028052802b024c00a802b01120114333828905c5011602480730089012601580490d56196433c801500d60e7c18787bf04e215f4129827f04e501ae044806b00e6014c0548015006a02840238e3b16562cb49398b30815301cc00a80490d5619e404481871fee2caa044c02b00d601243548e930d561a2c03980a9011216d405580ad05522e447b1829f16a502b61548b8e815701243558015061e02b401f8272811302a401a808905522f52044c0a900e600d400a80490d5619e4255902b05520222054c0a904fe02c2054c02b00921aac33c902d000500ae054807316460aac01540a980d600fc4b38053015242a40238391023102a601f904480d700fc00a80490d5619e403581871fee0a0c89a406b850601243558659000601ac0218467005101ae029807300d60282039c00300e6024c02486ab002a014c05580af0556002c0548b37061a21d2057c0ab1faa01ca055c0730572024c02486ab0d16126c02980150cf23fdc0c3902b060a0444001902d0156001445e40ab855601ca054c1870ed608c4321409f83ca3302039c241007e024c02486ab0cf20e640c3868b023e014c24d801520560c140888f8280bf10dc0214053848213b200dc0470bca17842f185e70086006c118876b040e014c0ae828505ce15b46a58c1506be04cc07a8eb480a7006c2f28231041a014c074823119a9006e0ec85e3033a017c0008eeb0006006c1b68636803708c400085e30bca006c104814f223a01cc6118dd106bd017e16f8cd4808f017c0058295089a0584118803f008e000c19082790e5236cc1f1865a81372d6c155809a80d714ec035409b807e299a04cc54108960092048cdb90852380a042c099000501ee1c6800280ef01ec0d4400f801e0d5a035c00f10110176007835480b3003c37c4057801e426a028c00f0a3901360078d10804b003c2f740078072009401f80070ba6000c02682d7033a074a026c039006a00940c3804f007e001c2e98003009a146402b8362809b00e40128187007e001c026819d128a00d402885b50b721902028c2ab0ba6014418a405795ea06744d78051056e1fc2026c007004a0674027803f0072174c1b1803508f500e6003804d004a00fc01c404d800e049477c8003007e1444026805900ae047c09e841302fd015e02c800300ae143a02cc04f09a9015e00382a303b6009600381bb00ae009418e8307010a091a012c0070376015c009804f007e000c012838b072a0f6a012c00f004a01340dd853d0a224a2c0b088490b3e16542ce85a10086030c18283dd00b210d46d9872900021df41f182db138621b47a6850280b3101c308825880af001c02b831d0b3a02aa02bc007009e015c0dd803f000601642ec8151013501662e990d306c5015e0038003009e00fc02683bf23d6144420385d50d561a2c01285d300ae0d8c36f82b9196224c4495893703d247ca02bc3bf004a06ec2ec8151196207a402b811f05720e5448d4057880e337c1ca8918809f001c5038024800f024c003404b80162602020c00f228a1bf2003c061051a0104439828d000e015c02c8041052a44a402582ab022a3c043548e930006013c4ac40598172144402e844d02c208c47b282bd0f3e1222023c00f02c21504023851d00b208fc79a8f5723ba2a5202ec0570097012c020884480af0104025828d000629a402b8a650a320afc209840d080e04f413284231479015e14680410c56000c1468041046e276c00380570016057c5174057801e14ec14a8809027a010c2098e910d5619640058c331479013e00782350a76184c40480438086013c02b4043852e010a027c2b100ed) (ReplayFast.packedGroup 6 0x20f2003c00704ca00040634007802e009c0034017819e006c0014013814e00d4001c049007600fc00280130146000a009c0c30025001e04b8006802701a4003c8f50135000e0618003000e004c01f80410095005600280288027001406d801300c6001c01f8265007a0054036809720e50056003803f00cd004e003803f007a036c00a8017000a019c6e88013194d005e6808007007e005401e805100cd005600280db017e029471e400fa21e027a003c2b1000e01041558070800f0ac400380c3000601fc04b8076800f001401480070cae026400280290186036c12786ed20aa019400780970039003e002824f1192018400a40078186093c06782b10556093c06a80d101ca19b474980070a92483c029805700c2115402f834f1e7249ec0374003809200fc06a8005000602ec02085e10166005c02787190056003c26e8005008202cc01585e11e7200fc0609200801f001405d801907c601040598003002e013c38c802b0bda114c36c81d9001d00660028003002e013c38c8041016600ac017801f0bc200642298eed009a2cfc159873a803f000401f83ab075a020c0668022803302cc00180170176013c2f08737007e04cc002930f222e011c6ba907e802f000400c80170012038c03e80410166035a00cc07d008202cc00c80c8802f02ec001803f0bc2005c002807d00063bb4035401788a600cc01240038006005c0f1804f0071005e01f800303b2078c0ef801f040a033a001c0bb000613bc1ef83e30042005c17c874c802f005c0214021808202cc03e80c8803f178405d82fd00b20f8c7d08d58802301ec05880750101003e0508dce801b00fc006854d023d0036158854d0a961514048824f0196033a004c00b00f203fc00480b90149002603c80b9000a00240068079064203fc30e80bd01c600b405b400d80f203fc00681410189003603c80ff017a00fc006845300c2049c0968073002e077c0ec8e77019d003601f807901fe02f400880cd001a003c09d80c4801f00fc00880bd1f720172006c0410042007c00680dd0f76163400781cd09d50176055801703c604da008c005017a004488b8fb9015600440788016801301e407f804f00f202e403c80ff01c602f40318005093e029c05a91e10aca0f7c19b84fb25de072402e81cb00123dca016c02d1e6e4d0a001c0850112000a05bc0510079028e04a802880f7025c03d80ae81270ac4051404b809627940494079816a02da017c035032200ba01ec03f019d005601e8014800301e400040e5807a44d2053c0a7000101f603e800081c700f4853404f807a013c0004055807a0152070c2c50001037e6f3800080b700f402d40d9807a0b0a06bc03d07dd033601e80cc81ab00f47c140d3807a13c2068c03d11d1033e01e86ce8197041c00040c9807a1cf2063c03d0e29031601e816a8187448c00040bd807a4a9a05dc501000102e620d8000816f177c00040b58b860002059c5c1000102c601e8b8a815f00f45c840ad807a2372054c03d05a5029601e816c814700f441d409f807a282a04dc03d141d024e01e8a12812300f45e8408d807a2f2a044c5dd0001021e01e8986810300f45dc407f807a2f6203bc03d177901c601e8a7c80df00f45814011807a0042031c03d1a49012e01e82c12521012614d8000808f06646d78081060501061458000805300a401ec297000100e67148e2b013638c201bc065093900d62948000805f0f241b54003805e027c0018e00805f382403f8e10805b33a404f8cd8802f028c00b809f0121005e04f8e06802b0004864917505622f0c83a8e2d00260bdc1918fe7006e0d82008c12302d9002e2918001807e0234000800a800f152412e80a5241d000612780890002005c12785e100a20232000c001002a00bc02382ab000e004c0164007805e0aac0038001002a011c0164007800e00bc155804b000201dc008402f849e0232016c1150722012200bc017055600fc0188035007e024c01f80a9005a02b4132402d8556005e0548015015e0124018802d0071002e01f803c800b00fc002808d00160224002c29b000a06d42918086800b07cc2e28417000a0a6c1d18041005e005a020c29b007e171420b800523763ba419d402f8742105c227802f074a36d400285c505360e8c01f926d03e60a5c05883f71b461afc35d80bb00c601bc038800b17c208e40748eaf25de01040de852303cd02c620b83a5000a171414d83a321c22bda043c41720d63b940da81f30b8a021c002c03f051600140464035806a0d8a057c03f052e02b60238088808b011415a40ab80ae017a054c03f0119028e70d87b71b7d02860018dc8800300fc0004003868a000a04fc34b0005026e1a0800281331024001408f8802000a039c42706bd01ae2138f16808710fc0214061888e010a02bc3a90085014e2f18042809f01e41b7400180020282007c6b9001d011625580c4807b00f40008362807b0224049804700d100d61c88060805700fc2f0802a806300c4276801b873a006a018c297003500ae02b8326804f14ac00dc03f0001006623980428003024c000808c802b00fc0494001846a3f0400a801900020b840474001802a006404c87db008e0004146931b02c601ac05f809e80330b4400080730fb600d411a853b0aee15143ed850505a2001c0f491250021005600082d1052a)) (q (ReplayFast.packedGroup 3 0x140098049064201142428e82803b007c00a80010112079400b8ce30026001c00e85f10082012403282b70342038404b80d8803f001400a804900b5005600a8013002e001c04a803701a50076003896d00a2137a000c017000e000400980d280330ac40034001800a00a40328fcd0cfe197c82a8019012e000200cc0490125005e0138049000e005404c808f001e005c0498001809200049a84017802a0264282801300920e0400685bb00ca12647e6867701160dda007c049068d001e00b800b001e001400c80070be2005c02480410026009c09e804b013228f4521809d0341006600385f10082012c00b80890152) (q (ReplayFast.packedGroup 2 0x402a400d8002003406f800300160232006c0110036033a000c0010062000a000c0010112079400b8ce3004e001c00682b1056e0ae40438051015900360038001004e004c25a8005001a000400b80270a0a001c24c801900520a94057400d8002009c0074001802e009c04484d3000217c40068015003a) (ReplayFast.packedGroup 1 0x7e001c15880d50002002400180cf000a01240364003801a15a4001800b0003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31532 : (runProg 6 (evenMask 217) (s31532,get4 s31532 0) p31532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h23 h28 h30 h40 h64 h84 h92 h93 h100 h104 h107 h117 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u6 := (R u40 (R u8 (R u7 Z338 7) 8) 40)
  have u4 := (R u40 (R u8 (R u7 Z341 7) 8) 40)
  have u16 := (R u40 (R u8 (R u7 Z343 7) 8) 40)
  have u24 := (R u40 (R u8 (R u7 Z344 7) 8) 40)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s31532 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4789,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1118,Z5341,Z1118,Z1118⟩,⟨Z2253,(R Z5682 u100 100),Z2253,Z2253⟩,⟨(R Z3260 u128 128),(R Z6856 u4 4),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4926,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5420 u93 93),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u40 Z2459 40),Z5829,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3784,Z7813,Z3784,Z3784⟩⟩,⟨⟨(R u92 Z592 92),Z5009,(R u92 Z592 92),(R u92 Z592 92)⟩,⟨(R u65 Z1704 65),(R Z5514 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2664,Z6136,Z2664,Z2664⟩,Z4216⟩,⟨⟨(R u65 Z854 65),Z5241,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2016 71),(R Z5595 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),Z6708,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4816 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1175 71),(R (R Z5359 u100 100) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2280,(R (R Z5698 u100 100) u117 117),Z2280,Z2280⟩,⟨Z3437,(R Z6893 u6 6),Z3437,Z3437⟩⟩,⟨⟨Z472,Z4951,Z472,Z472⟩,⟨(R u30 Z1450 30),Z5438,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u121 Z2541 121),(R Z5857 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3837⟩,⟨⟨(R (R (R Z674 u6 6) u16 16) u46 46),(R Z5043 u117 117),(R (R (R Z674 u6 6) u16 16) u46 46),(R (R (R Z674 u6 6) u16 16) u46 46)⟩,⟨(R Z1759 u100 100),(R (R Z5531 u93 93) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u84 Z2699 84),Z6288,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z4284⟩,⟨⟨(R u84 Z905 84),Z5261,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5615,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2960 121),(R (R Z6737 u4 4) u24 24),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4584⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4842 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5378 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2377 126),Z5732,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3579,Z7148,Z3579,Z3579⟩⟩,⟨⟨Z490,(R Z4972 u93 93),Z490,Z490⟩,⟨Z1557,(R Z5460 u117 117),Z1557,Z1557⟩,⟨Z2596,(R Z5960 u4 4),Z2596,Z2596⟩,Z3882⟩,⟨⟨(R u71 Z740 71),(R Z5196 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1821,(R Z5560 u93 93),Z1821,Z1821⟩,⟨(R u126 Z2818 126),Z6404,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4352⟩,⟨⟨(R u84 Z950 84),(R Z5303 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5639 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),(R (R Z6780 u4 4) u16 16),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4708⟩⟩,⟨⟨⟨(R Z297 u72 72),Z4866,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1341,Z5403,Z1341,Z1341⟩,⟨Z2429,Z5776,Z2429,Z2429⟩,⟨Z3733,Z7672,Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z572 u4 4) u16 16) u28 28),Z4990,(R (R (R Z572 u4 4) u16 16) u28 28),(R (R (R Z572 u4 4) u16 16) u28 28)⟩,⟨(R u92 Z1638 92),Z5494,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2634,(R Z6014 u4 4),Z2634,Z2634⟩,Z4024⟩,⟨⟨Z800,(R Z5222 u93 93),Z800,Z800⟩,⟨(R Z1922 u117 117),(R Z5578 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2873 u117 117),(R Z6528 u24 24),(R Z2873 u117 117),(R Z2873 u117 117)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u92 (R u84 Z1014 84) 92),Z5324,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u107 Z2219 107),(R Z5657 u100 100),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6816 u4 4),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4795 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1126 u94 94),Z5346,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2257,(R Z5686 u100 100),Z2257,Z2257⟩,⟨Z3319,(R Z6861 u4 4),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),(R Z4938 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5425 u93 93),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2487,Z5838,Z2487,Z2487⟩,⟨Z3801,Z7852,Z3801,Z3801⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5016,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1723,(R Z5518 u93 93),Z1723,Z1723⟩,⟨Z2668,(R Z6176 u16 16),Z2668,Z2668⟩,Z4236⟩,⟨⟨Z882,Z5245,Z882,Z882⟩,⟨(R u71 Z2022 71),Z5600,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6715 u4 4) u6 6),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4823 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1212,Z5363,Z1212,Z1212⟩,⟨Z2310,(R (R Z5702 u100 100) u117 117),Z2310,Z2310⟩,⟨Z3488,(R (R Z6938 u6 6) u16 16),Z3488,Z3488⟩⟩,⟨⟨Z478,Z4956,Z478,Z478⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5442,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2556 u117 117),Z5861,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3858⟩,⟨⟨Z683,(R Z5047 u117 117),Z683,Z683⟩,⟨Z1763,(R Z5537 u93 93),Z1763,Z1763⟩,⟨(R u84 Z2707 84),(R (R Z6308 u16 16) u24 24),(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R Z4298 u117 117)⟩,⟨⟨Z909,Z5266,Z909,Z909⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5627,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2964 121),(R Z6744 u4 4),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4652⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R Z4846 u100 100),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u121 Z1276 121),Z5391,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),Z5740,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3644,(R Z7457 u16 16),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),(R Z4976 u93 93),(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨Z1588,(R Z5469 u117 117),Z1588,Z1588⟩,⟨Z2607,(R (R Z5972 u4 4) u16 16),Z2607,Z2607⟩,Z3976⟩,⟨⟨(R u71 Z748 71),Z5201,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u40 Z1829 40),(R Z5565 u93 93),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2827,Z6440,Z2827,Z2827⟩,Z4364⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R Z5308 u117 117),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z2171,(R Z5643 u117 117),Z2171,Z2171⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z6786 u4 4) u16 16),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,Z4734⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4887,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1364 u28 28),Z5407,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2433 107),Z5780,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3752,(R Z7703 u24 24),Z3752,Z3752⟩⟩,⟨⟨Z577,(R Z4995 u100 100),Z577,Z577⟩,⟨Z1659,(R Z5499 u117 117),Z1659,Z1659⟩,⟨Z2645,(R Z6024 u4 4),Z2645,Z2645⟩,Z4072⟩,⟨⟨(R Z808 u72 72),(R Z5227 u93 93),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R (R (R Z1949 u6 6) u46 46) u54 54),(R (R Z5582 u93 93) u117 117),(R (R (R Z1949 u6 6) u46 46) u54 54),(R (R (R Z1949 u6 6) u46 46) u54 54)⟩,⟨Z2878,Z6614,Z2878,Z2878⟩,(R Z4420 u93 93)⟩,⟨⟨Z1023,(R (R Z5328 u93 93) u100 100),Z1023,Z1023⟩,⟨(R u107 Z2223 107),(R Z5661 u100 100),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3204 126),(R Z6822 u4 4),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4799 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1161 71),Z5350,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2261,(R Z5690 u100 100),Z2261,Z2261⟩,⟨Z3337,(R Z6867 u4 4),Z3337,Z3337⟩⟩,⟨⟨Z452,Z4942,Z452,Z452⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5429 u93 93),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R (R Z2504 u104 104) u128 128),Z5842,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3821⟩,⟨⟨Z629,Z5030,Z629,Z629⟩,⟨Z1731,(R (R Z5522 u93 93) u100 100),Z1731,Z1731⟩,⟨Z2674,Z6224,Z2674,Z2674⟩,Z4252⟩,⟨⟨(R u84 Z894 84),(R Z5250 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u40 Z2044 40),Z5605,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u121 Z2952 121),(R (R (R Z6720 u4 4) u6 6) u24 24),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4504 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4828,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1219 84),Z5368,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5706 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3503,(R (R Z6944 u6 6) u16 16),Z3503,Z3503⟩⟩,⟨⟨Z482,Z4963,Z482,Z482⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5447 u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5866,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3862⟩,⟨⟨(R Z699 u94 94),(R Z5051 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5541 u93 93),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6334 u16 16),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4316 u93 93)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5275,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u121 Z2128 121),Z5631,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6749 u4 4) u16 16),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4670⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4852,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1293 30),Z5395,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u126 Z2393 126),Z5746,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3663,Z7542,Z3663,Z3663⟩⟩,⟨⟨(R u107 Z529 107),Z4980,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1600 u93 93),Z5483,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2612,(R Z5984 u4 4),Z2612,Z2612⟩,Z3990⟩,⟨⟨Z785,Z5205,Z785,Z785⟩,⟨Z1879,(R Z5570 u93 93),Z1879,Z1879⟩,⟨Z2856,Z6460,Z2856,Z2856⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),Z5314,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z2180,(R Z5647 u117 117),Z2180,Z2180⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6799 u4 4),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4738⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4893,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u92 Z1372 92),Z5411,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u107 Z2438 107),Z5786,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3760,Z7769,Z3760,Z3760⟩⟩,⟨⟨Z583,(R Z4999 u100 100),Z583,Z583⟩,⟨(R u65 Z1689 65),(R Z5504 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,(R Z6040 u6 6),Z2652,Z2652⟩,Z4100⟩,⟨⟨(R u1 Z817 1),(R (R Z5231 u93 93) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1968,(R Z5586 u93 93),Z1968,Z1968⟩,⟨Z2911,Z6648,Z2911,Z2911⟩,Z4448⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5333 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u107 Z2233 107),(R Z5666 u100 100),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3211,(R (R Z6832 u4 4) u24 24),Z3211,Z3211⟩,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4806,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1169 71),(R Z5355 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2272 107),(R (R Z5694 u100 100) u117 117),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3424,(R Z6879 u4 4),Z3424,Z3424⟩⟩,⟨⟨Z462,Z4947,Z462,Z462⟩,⟨(R u92 Z1439 92),Z5433,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u57 Z2509 57),(R Z5853 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3829⟩,⟨⟨(R Z650 u93 93),Z5037,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1755,(R (R Z5527 u93 93) u100 100),Z1755,Z1755⟩,⟨Z2683,(R Z6252 u24 24),Z2683,Z2683⟩,(R Z4266 u100 100)⟩,⟨⟨(R u84 Z901 84),(R (R Z5254 u100 100) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u40 (R u8 Z2049 8) 40),Z5611,(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨(R u121 Z2956 121),(R (R Z6725 u4 4) u6 6),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4542⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4836,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1232 u72 72),Z5372,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2344,(R Z5713 u117 117),Z2344,Z2344⟩,⟨Z3564,(R Z7036 u6 6),Z3564,Z3564⟩⟩,⟨⟨Z486,(R (R Z4967 u93 93) u100 100),Z486,Z486⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5451 u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2587,(R Z5871 u117 117),Z2587,Z2587⟩,Z3868⟩,⟨⟨(R Z704 u94 94),Z5056,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u107 Z1808 107),(R Z5548 u93 93),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2812 126),Z6356,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4330⟩,⟨⟨(R u84 Z944 84),Z5298,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z2145,Z5635,Z2145,Z2145⟩,⟨(R u57 Z3022 57),(R Z6771 u4 4),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4688⟩⟩,⟨⟨⟨Z293,Z4862,Z293,Z293⟩,⟨(R u92 Z1317 92),(R Z5399 u117 117),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R (R (R Z2423 u15 15) u39 39) u43 43),Z5768,(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R (R Z2423 u15 15) u39 39) u43 43)⟩,⟨Z3708,Z7622,Z3708,Z3708⟩⟩,⟨⟨Z540,Z4986,Z540,Z540⟩,⟨Z1604,Z5488,Z1604,Z1604⟩,⟨Z2620,(R Z6000 u4 4),Z2620,Z2620⟩,(R Z4004 u100 100)⟩,⟨⟨Z791,Z5209,Z791,Z791⟩,⟨Z1908,(R Z5574 u93 93),Z1908,Z1908⟩,⟨Z2860,Z6492,Z2860,Z2860⟩,(R Z4392 u93 93)⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),Z5320,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z2187,Z5651,Z2187,Z2187⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6811 u4 4),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4745⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4922,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,Z5415,Z1379,Z1379⟩,⟨(R u107 Z2444 107),Z5818,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3776,Z7792,Z3776,Z3776⟩⟩,⟨⟨(R u92 Z588 92),Z5004,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u65 Z1698 65),(R (R Z5509 u93 93) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,(R Z6068 u6 6),Z2660,Z2660⟩,Z4196⟩,⟨⟨(R u65 Z847 65),(R Z5235 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1973 u104 104),(R Z5591 u100 100),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6672,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩,Z4460⟩,⟨⟨(R u30 Z1081 30),(R Z5337 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u107 Z2239 107),(R Z5670 u100 100),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6850 u4 4),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4785 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4792,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1121,Z5342,Z1121,Z1121⟩,⟨Z2254,(R (R Z5683 u100 100) u117 117),Z2254,Z2254⟩,⟨(R Z3261 u128 128),(R Z6857 u4 4),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4934,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5421 u93 93),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5831,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3786,Z7814,Z3786,Z3786⟩⟩,⟨⟨Z594,Z5010,Z594,Z594⟩,⟨Z1706,(R Z5515 u93 93),Z1706,Z1706⟩,⟨Z2665,Z6156,Z2665,Z2665⟩,Z4224⟩,⟨⟨(R u65 Z856 65),Z5242,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2018 71),(R Z5596 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),Z6712,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4819 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1177,(R Z5360 u100 100),Z1177,Z1177⟩,⟨Z2281,(R Z5699 u100 100),Z2281,Z2281⟩,⟨Z3443,(R Z6895 u6 6),Z3443,Z3443⟩⟩,⟨⟨Z473,(R Z4952 u93 93),Z473,Z473⟩,⟨(R u30 Z1453 30),(R Z5439 u117 117),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u121 Z2542 121),(R Z5858 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3839⟩,⟨⟨Z679,Z5044,Z679,Z679⟩,⟨(R Z1760 u100 100),(R Z5532 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u84 Z2701 84),Z6292,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4286⟩,⟨⟨(R u84 Z906 84),Z5262,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u121 Z2115 121),Z5616,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),(R Z6740 u4 4),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4586⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4843 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1265 121),Z5379,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2380 126),Z5733,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3591,Z7150,Z3591,Z3591⟩⟩,⟨⟨Z491,(R Z4973 u93 93),Z491,Z491⟩,⟨Z1560,Z5461,Z1560,Z1560⟩,⟨Z2598,(R Z5964 u4 4),Z2598,Z2598⟩,Z3883⟩,⟨⟨(R u71 Z742 71),Z5197,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u40 Z1823 40),(R (R Z5562 u93 93) u117 117),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2821 u117 117),(R Z6408 u24 24),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4356 u117 117)⟩,⟨⟨(R u84 Z952 84),Z5304,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5640,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R (R (R Z6782 u4 4) u16 16) u24 24),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z4867,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,(R Z5404 u117 117),Z1358,Z1358⟩,⟨Z2430,Z5777,Z2430,Z2430⟩,⟨Z3735,Z7683,Z3735,Z3735⟩⟩,⟨⟨Z573,(R Z4991 u100 100),Z573,Z573⟩,⟨Z1640,(R Z5495 u117 117),Z1640,Z1640⟩,⟨Z2635,(R Z6016 u4 4),Z2635,Z2635⟩,Z4056⟩,⟨⟨Z803,(R (R Z5223 u93 93) u100 100),Z803,Z803⟩,⟨(R Z1923 u117 117),(R Z5579 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2874 u117 117),(R Z6532 u24 24),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4410 u93 93)⟩,⟨⟨(R u84 Z1015 84),Z5325,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u107 Z2220 107),(R Z5658 u100 100),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6817 u4 4),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4796,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1127 u94 94),Z5347,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2258,(R Z5687 u100 100),Z2258,Z2258⟩,⟨Z3322,(R Z6862 u4 4),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),Z4939,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5426 u93 93),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2493,(R Z5839 u117 117),Z2493,Z2493⟩,Z3803⟩,⟨⟨(R (R Z623 u5 5) u15 15),Z5018,(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨Z1724,(R Z5519 u93 93),Z1724,Z1724⟩,⟨Z2669,Z6188,Z2669,Z2669⟩,(R Z4240 u117 117)⟩,⟨⟨(R Z885 u20 20),Z5246,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u71 Z2023 71),Z5601,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2949 121),(R (R (R Z6716 u4 4) u6 6) u16 16),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4824 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1213 84),Z5365,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5703 u100 100) u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3491,(R (R Z6939 u6 6) u16 16),Z3491,Z3491⟩⟩,⟨⟨Z479,Z4960,Z479,Z479⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5443 u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2560,Z5862,Z2560,Z2560⟩,Z3859⟩,⟨⟨Z689,Z5048,Z689,Z689⟩,⟨(R Z1764 u100 100),(R (R Z5538 u93 93) u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u84 Z2710 84),(R Z6316 u16 16),(R u84 Z2710 84),(R u84 Z2710 84)⟩,(R Z4300 u117 117)⟩,⟨⟨Z910,Z5267,Z910,Z910⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5628 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6745 u4 4),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4847 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),Z5392,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2388 126),Z5741,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3645,(R Z7484 u16 16),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R Z4977 u93 93),(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨Z1589,Z5470,Z1589,Z1589⟩,⟨Z2608,(R Z5976 u4 4),Z2608,Z2608⟩,Z3984⟩,⟨⟨(R u71 Z749 71),Z5202,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u40 Z1830 40),(R Z5566 u93 93),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2830,Z6444,Z2830,Z2830⟩,Z4366⟩,⟨⟨(R u84 Z999 84),(R Z5309 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2173,Z5644,Z2173,Z2173⟩,⟨(R u121 Z3057 121),(R (R Z6789 u4 4) u16 16),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4735⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4888,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u92 Z1368 92),(R Z5408 u117 117),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u107 Z2434 107),Z5782,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3753,(R Z7708 u24 24),Z3753,Z3753⟩⟩,⟨⟨(R u92 Z578 92),(R Z4996 u100 100),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u1 Z1666 1),Z5500,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2646,(R Z6026 u4 4),Z2646,Z2646⟩,(R Z4076 u100 100)⟩,⟨⟨(R Z809 u72 72),(R Z5228 u93 93),(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1956,(R (R Z5583 u93 93) u117 117),Z1956,Z1956⟩,⟨(R u40 Z2884 40),Z6618,(R u40 Z2884 40),(R u40 Z2884 40)⟩,(R Z4422 u100 100)⟩,⟨⟨Z1032,(R Z5329 u93 93),Z1032,Z1032⟩,⟨(R u107 Z2224 107),(R Z5662 u100 100),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u126 Z3205 126),(R Z6827 u4 4),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4772 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1163 71),Z5351,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2262,(R Z5691 u100 100),Z2262,Z2262⟩,⟨Z3339,(R Z6868 u4 4),Z3339,Z3339⟩⟩,⟨⟨Z453,Z4944,Z453,Z453⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5430 u93 93),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z5848 u117 117),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3823⟩,⟨⟨Z632,Z5033,Z632,Z632⟩,⟨Z1743,(R (R Z5524 u93 93) u100 100),Z1743,Z1743⟩,⟨Z2677,Z6232,Z2677,Z2677⟩,Z4256⟩,⟨⟨Z895,(R Z5251 u100 100),Z895,Z895⟩,⟨(R u40 (R u8 Z2045 8) 40),Z5606,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨(R u121 Z2953 121),(R (R Z6722 u4 4) u6 6),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4831,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1221 84),(R Z5369 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2332,(R Z5707 u100 100),Z2332,Z2332⟩,⟨Z3505,(R Z6951 u6 6),Z3505,Z3505⟩⟩,⟨⟨Z483,Z4964,Z483,Z483⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5448 u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5868,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3863⟩,⟨⟨(R Z701 u94 94),(R Z5052 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),(R Z5544 u93 93),(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6338 u16 16),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4320⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5276,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z2136,Z5632,Z2136,Z2136⟩,⟨Z3018,(R Z6757 u4 4),Z3018,Z3018⟩,Z4676⟩⟩,⟨⟨⟨Z290,Z4853,Z290,Z290⟩,⟨(R u30 Z1305 30),Z5396,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2394 126),(R Z5747 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3670,Z7562,Z3670,Z3670⟩⟩,⟨⟨(R u107 Z532 107),Z4981,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1601 u93 93),(R Z5484 u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2613,(R (R Z5986 u4 4) u24 24),Z2613,Z2613⟩,(R Z3996 u93 93)⟩,⟨⟨Z787,Z5206,Z787,Z787⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5571 u93 93),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z2857,Z6468,Z2857,Z2857⟩,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),(R Z5315 u100 100),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z2183,(R Z5648 u117 117),Z2183,Z2183⟩,⟨Z3071,(R Z6806 u4 4),Z3071,Z3071⟩,(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4895,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u92 Z1373 92),(R Z5412 u117 117),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u107 Z2439 107),Z5787,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3762,Z7774,Z3762,Z3762⟩⟩,⟨⟨(R u92 Z584 92),(R Z5000 u100 100),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u65 Z1692 65),(R Z5505 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,(R Z6056 u6 6),Z2655,Z2655⟩,Z4112⟩,⟨⟨(R u1 Z823 1),(R Z5232 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1969,(R Z5587 u100 100),Z1969,Z1969⟩,⟨(R (R Z2925 u104 104) u128 128),Z6650,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩,Z4452⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5334 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u107 Z2236 107),(R Z5667 u100 100),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3231,(R (R Z6835 u4 4) u24 24),Z3231,Z3231⟩,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4812,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1171 71),(R Z5356 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2274 107),(R Z5695 u100 100),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3427,(R Z6881 u4 4),Z3427,Z3427⟩⟩,⟨⟨Z467,(R Z4948 u117 117),Z467,Z467⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5435,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u57 Z2512 57),Z5854,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3830⟩,⟨⟨(R Z651 u93 93),(R Z5038 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1756,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1756,Z1756⟩,⟨Z2693,Z6260,Z2693,Z2693⟩,(R Z4268 u100 100)⟩,⟨⟨(R u84 Z902 84),(R Z5255 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2083,Z5612,Z2083,Z2083⟩,⟨(R u121 Z2957 121),(R (R Z6729 u4 4) u6 6),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4548⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4837,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,Z5375,Z1235,Z1235⟩,⟨Z2345,Z5715,Z2345,Z2345⟩,⟨Z3568,(R Z7053 u16 16),Z3568,Z3568⟩⟩,⟨⟨Z487,(R Z4968 u93 93),Z487,Z487⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5452 u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2589,Z5872,Z2589,Z2589⟩,Z3875⟩,⟨⟨(R u71 Z733 71),Z5193,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1814 u100 100),(R Z5549 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2813 126),(R Z6360 u24 24),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4338⟩,⟨⟨(R u84 Z945 84),(R Z5299 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2151,Z5636,Z2151,Z2151⟩,⟨(R u57 Z3029 57),(R Z6772 u4 4),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4863,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1322,Z5400,Z1322,Z1322⟩,⟨(R (R (R Z2426 u15 15) u39 39) u43 43),(R Z5770 u117 117),(R (R (R Z2426 u15 15) u39 39) u43 43),(R (R (R Z2426 u15 15) u39 39) u43 43)⟩,⟨Z3710,Z7658,Z3710,Z3710⟩⟩,⟨⟨Z546,(R Z4987 u117 117),Z546,Z546⟩,⟨(R Z1605 u93 93),(R Z5490 u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2623,(R Z6002 u4 4),Z2623,Z2623⟩,Z4010⟩,⟨⟨Z794,(R Z5210 u100 100),Z794,Z794⟩,⟨Z1919,(R Z5575 u93 93),Z1919,Z1919⟩,⟨Z2868,(R Z6500 u24 24),Z2868,Z2868⟩,(R Z4396 u93 93)⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),Z5321,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z2188,Z5652,Z2188,Z2188⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6812 u4 4),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4746⟩⟩,⟨⟨⟨(R u1 Z402 1),(R Z4923 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1386,Z5416,Z1386,Z1386⟩,⟨(R u107 Z2446 107),Z5823,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3778,Z7796,Z3778,Z3778⟩⟩,⟨⟨(R u92 Z589 92),Z5006,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u65 Z1700 65),(R Z5510 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,(R Z6094 u6 6),Z2661,Z2661⟩,(R Z4200 u93 93)⟩,⟨⟨(R u65 Z849 65),Z5236,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1974 u104 104),(R Z5592 u100 100),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2930 u104 104) u128 128),Z6694,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩,Z4464⟩,⟨⟨Z1105,(R Z5338 u93 93),Z1105,Z1105⟩,⟨(R u107 Z2240 107),(R Z5671 u100 100),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3257,(R Z6852 u4 4),Z3257,Z3257⟩,Z4786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4793,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1123 u94 94),Z5344,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2255,(R Z5684 u100 100),Z2255,Z2255⟩,⟨Z3263,(R Z6859 u4 4),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z424 65),Z4935,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 Z1426 92),(R Z5423 u93 93),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2481,(R Z5832 u117 117),Z2481,Z2481⟩,⟨Z3787,Z7822,Z3787,Z3787⟩⟩,⟨⟨Z599,Z5014,Z599,Z599⟩,⟨Z1712,(R Z5516 u93 93),Z1712,Z1712⟩,⟨Z2666,Z6162,Z2666,Z2666⟩,Z4228⟩,⟨⟨Z859,(R Z5243 u117 117),Z859,Z859⟩,⟨(R u71 Z2019 71),(R Z5597 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),(R (R Z6713 u4 4) u6 6),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨Z35,(R Z4820 u93 93),Z35,Z35⟩,⟨(R u84 Z1209 84),(R Z5361 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2294 u100 100),(R Z5700 u100 100),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3449,(R (R Z6934 u6 6) u16 16),Z3449,Z3449⟩⟩,⟨⟨Z476,Z4953,Z476,Z476⟩,⟨Z1461,Z5440,Z1461,Z1461⟩,⟨(R u121 Z2547 121),(R Z5859 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3840⟩,⟨⟨Z680,Z5045,Z680,Z680⟩,⟨(R Z1761 u100 100),(R Z5535 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2703,(R Z6300 u16 16),Z2703,Z2703⟩,Z4292⟩,⟨⟨Z907,Z5263,Z907,Z907⟩,⟨(R u121 Z2117 121),Z5625,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R Z6741 u4 4),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4646⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4844 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1270 121),Z5380,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2382 126),Z5736,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3613,Z7270,Z3613,Z3613⟩⟩,⟨⟨Z492,(R Z4974 u93 93),Z492,Z492⟩,⟨Z1566,Z5463,Z1566,Z1566⟩,⟨Z2602,(R Z5968 u4 4),Z2602,Z2602⟩,Z3884⟩,⟨⟨(R u71 Z745 71),Z5198,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u40 Z1824 40),(R Z5563 u93 93),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2825,Z6424,Z2825,Z2825⟩,Z4358⟩,⟨⟨Z969,Z5306,Z969,Z969⟩,⟨Z2164,Z5641,Z2164,Z2164⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6784 u4 4) u16 16),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4724⟩⟩,⟨⟨⟨(R u71 Z325 71),Z4883,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1361,Z5405,Z1361,Z1361⟩,⟨Z2431,Z5778,Z2431,Z2431⟩,⟨Z3737,(R Z7697 u24 24),Z3737,Z3737⟩⟩,⟨⟨Z574,(R Z4992 u100 100),Z574,Z574⟩,⟨(R u92 Z1649 92),Z5496,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2642,(R Z6020 u4 4),Z2642,Z2642⟩,Z4060⟩,⟨⟨(R Z805 u72 72),(R Z5224 u93 93),(R Z805 u72 72),(R Z805 u72 72)⟩,⟨Z1924,(R Z5580 u93 93),Z1924,Z1924⟩,⟨(R Z2875 u117 117),Z6576,(R Z2875 u117 117),(R Z2875 u117 117)⟩,(R Z4412 u93 93)⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),Z5326,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u107 Z2221 107),(R (R Z5659 u100 100) u117 117),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3197 126),(R Z6820 u4 4),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4797,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1128 u94 94),(R Z5348 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2259,(R Z5688 u100 100),Z2259,Z2259⟩,⟨Z3327,(R Z6865 u4 4),Z3327,Z3327⟩⟩,⟨⟨Z436,(R Z4940 u100 100),Z436,Z436⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5427 u93 93) u117 117),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R Z2501 u104 104) u128 128),Z5840,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3805⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z5019,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1726,(R Z5520 u93 93),Z1726,Z1726⟩,⟨Z2671,Z6208,Z2671,Z2671⟩,Z4244⟩,⟨⟨(R u84 Z891 84),(R Z5247 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u40 Z2041 40),Z5602,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u121 Z2950 121),(R (R Z6718 u4 4) u6 6),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4496 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4825 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1215 84),Z5366,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5704 u100 100) u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3500,(R (R Z6940 u6 6) u16 16),Z3500,Z3500⟩⟩,⟨⟨Z480,Z4961,Z480,Z480⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5444 u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2570,(R Z5864 u117 117),Z2570,Z2570⟩,Z3860⟩,⟨⟨Z693,Z5049,Z693,Z693⟩,⟨Z1765,(R Z5539 u93 93),Z1765,Z1765⟩,⟨(R Z2713 u100 100),(R Z6324 u16 16),(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z4304⟩,⟨⟨Z915,Z5270,Z915,Z915⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5629,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6746 u4 4),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4662⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4848 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1282 u93 93),(R Z5393 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2390 126),Z5742,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3649,(R Z7488 u16 16),Z3649,Z3649⟩⟩,⟨⟨(R u107 Z523 107),(R Z4978 u93 93),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1597,Z5471,Z1597,Z1597⟩,⟨Z2610,(R Z5978 u4 4),Z2610,Z2610⟩,Z3986⟩,⟨⟨(R u71 Z751 71),Z5203,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u40 Z1835 40),(R (R Z5568 u93 93) u117 117),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2836,Z6448,Z2836,Z2836⟩,Z4368⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),Z5310,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z2175,Z5645,Z2175,Z2175⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6790 u4 4) u16 16),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4736⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4891,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u92 Z1369 92),Z5409,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2435,(R Z5783 u117 117),Z2435,Z2435⟩,⟨Z3756,(R Z7728 u24 24),Z3756,Z3756⟩⟩,⟨⟨(R u92 Z580 92),(R Z4997 u100 100),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u1 Z1668 1),Z5502,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2647,(R Z6028 u4 4),Z2647,Z2647⟩,Z4084⟩,⟨⟨(R Z810 u72 72),(R Z5229 u93 93),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1957,(R Z5584 u93 93),Z1957,Z1957⟩,⟨(R (R (R Z2900 u24 24) u54 54) u64 64),Z6632,(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R (R Z2900 u24 24) u54 54) u64 64)⟩,(R Z4424 u100 100)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5330 u93 93),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u107 Z2225 107),(R Z5664 u100 100),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3207 126),(R Z6828 u4 4),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4801 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1165 71),(R Z5352 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2269 107),(R Z5692 u100 100),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3341,(R Z6872 u4 4),Z3341,Z3341⟩⟩,⟨⟨Z456,Z4945,Z456,Z456⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5431 u100 100),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R (R Z2506 u104 104) u128 128),Z5850,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3824⟩,⟨⟨(R Z646 u93 93),Z5034,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1744,(R (R Z5525 u93 93) u100 100),Z1744,Z1744⟩,⟨Z2678,(R Z6236 u16 16),Z2678,Z2678⟩,(R Z4260 u93 93)⟩,⟨⟨Z897,(R Z5252 u100 100),Z897,Z897⟩,⟨(R u40 Z2047 40),Z5607,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u121 Z2954 121),(R (R Z6723 u4 4) u6 6),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4832,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1223,Z5370,Z1223,Z1223⟩,⟨Z2334,Z5710,Z2334,Z2334⟩,⟨Z3519,(R Z7001 u6 6),Z3519,Z3519⟩⟩,⟨⟨Z484,Z4965,Z484,Z484⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5449 u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5869 u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3864⟩,⟨⟨(R Z702 u94 94),Z5054,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u107 Z1802 107),(R Z5545 u93 93),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6340 u16 16),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4322 u100 100)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5296,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z2138,Z5633,Z2138,Z2138⟩,⟨(R u57 Z3019 57),(R Z6758 u4 4),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4684⟩⟩,⟨⟨⟨Z291,Z4856,Z291,Z291⟩,⟨(R (R Z1312 u28 28) u58 58),Z5397,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2401,(R Z5749 u117 117),Z2401,Z2401⟩,⟨Z3672,Z7577,Z3672,Z3672⟩⟩,⟨⟨(R u107 Z535 107),Z4984,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1602 u93 93),Z5485,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2618,(R (R Z5988 u4 4) u24 24),Z2618,Z2618⟩,Z3998⟩,⟨⟨Z788,Z5207,Z788,Z788⟩,⟨Z1898,(R Z5572 u93 93),Z1898,Z1898⟩,⟨Z2858,Z6472,Z2858,Z2858⟩,(R Z4380 u93 93)⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),Z5316,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z2185,(R Z5649 u117 117),Z2185,Z2185⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6809 u4 4),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4741⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),Z4901,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u92 Z1375 92),(R Z5413 u117 117),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u107 Z2440 107),Z5788,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3763,Z7780,Z3763,Z3763⟩⟩,⟨⟨(R u92 Z586 92),(R Z5001 u100 100),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u65 Z1694 65),Z5507,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,(R (R Z6058 u6 6) u24 24),Z2656,Z2656⟩,Z4116⟩,⟨⟨(R u65 Z843 65),(R Z5233 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1971 u104 104),(R Z5588 u100 100),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2926 u128 128),Z6652,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R Z4456 u117 117)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5335 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u107 Z2237 107),(R (R Z5668 u100 100) u117 117),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6848 u4 4),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4813 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1172 71),(R Z5357 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2275 107),(R Z5696 u100 100),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3428,(R Z6883 u4 4),Z3428,Z3428⟩⟩,⟨⟨Z469,Z4949,Z469,Z469⟩,⟨(R u92 Z1443 92),Z5436,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u57 Z2518 57),Z5855,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3833⟩,⟨⟨Z652,Z5040,Z652,Z652⟩,⟨Z1757,(R (R Z5529 u93 93) u100 100),Z1757,Z1757⟩,⟨Z2694,Z6262,Z2694,Z2694⟩,Z4272⟩,⟨⟨(R u84 Z903 84),(R Z5256 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u57 Z2089 57),(R Z5613 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2958 121),(R (R Z6730 u4 4) u6 6),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4562⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4838 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1239 57),Z5376,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2346,Z5725,Z2346,Z2346⟩,⟨Z3570,(R Z7073 u16 16),Z3570,Z3570⟩⟩,⟨⟨Z488,(R Z4969 u93 93),Z488,Z488⟩,⟨Z1553,(R Z5453 u100 100),Z1553,Z1553⟩,⟨Z2590,(R (R Z5956 u4 4) u6 6),Z2590,Z2590⟩,Z3880⟩,⟨⟨(R u71 Z736 71),(R Z5194 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u40 Z1819 40),(R Z5550 u93 93),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u126 Z2815 126),Z6394,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4340⟩,⟨⟨(R u84 Z947 84),Z5300,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5637,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),(R Z6773 u4 4),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4700⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z4864 u117 117),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u92 Z1328 92),Z5401,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R (R (R Z2427 u15 15) u39 39) u43 43),Z5772,(R (R (R Z2427 u15 15) u39 39) u43 43),(R (R (R Z2427 u15 15) u39 39) u43 43)⟩,⟨Z3712,Z7659,Z3712,Z3712⟩⟩,⟨⟨Z550,Z4988,Z550,Z550⟩,⟨Z1606,Z5492,Z1606,Z1606⟩,⟨Z2632,(R Z6004 u4 4),Z2632,Z2632⟩,Z4012⟩,⟨⟨Z796,(R Z5218 u117 117),Z796,Z796⟩,⟨(R Z1920 u117 117),(R Z5576 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2869,(R Z6518 u24 24),Z2869,Z2869⟩,(R Z4400 u93 93)⟩,⟨⟨(R u84 Z1012 84),Z5322,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u107 Z2216 107),(R Z5653 u100 100),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u92 Z3117 92),(R Z6814 u4 4),(R u92 Z3117 92),(R u92 Z3117 92)⟩,(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z4924,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z5418 u93 93),Z1393,Z1393⟩,⟨Z2451,(R Z5824 u117 117),Z2451,Z2451⟩,⟨Z3780,Z7799,Z3780,Z3780⟩⟩,⟨⟨Z590,Z5007,Z590,Z590⟩,⟨(R u65 Z1701 65),(R Z5511 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2662,(R Z6100 u6 6),Z2662,Z2662⟩,Z4204⟩,⟨⟨(R u65 Z851 65),Z5237,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1975,(R Z5593 u100 100),Z1975,Z1975⟩,⟨(R u57 Z2939 57),Z6696,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4468⟩,⟨⟨Z1114,(R Z5339 u93 93),Z1114,Z1114⟩,⟨(R u107 Z2241 107),(R Z5680 u100 100),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3258 u128 128),(R Z6854 u4 4),(R Z3258 u128 128),(R Z3258 u128 128)⟩,(R Z4787 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4794,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1124 u94 94),Z5345,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2256,(R Z5685 u100 100),Z2256,Z2256⟩,⟨Z3317,(R Z6860 u4 4),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z427 65),Z4937,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1427 92),(R Z5424 u93 93),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2484,Z5836,Z2484,Z2484⟩,⟨Z3789,Z7828,Z3789,Z3789⟩⟩,⟨⟨Z609,Z5015,Z609,Z609⟩,⟨Z1718,(R (R Z5517 u93 93) u117 117),Z1718,Z1718⟩,⟨Z2667,Z6164,Z2667,Z2667⟩,Z4232⟩,⟨⟨Z864,Z5244,Z864,Z864⟩,⟨(R u71 Z2021 71),Z5598,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),(R (R Z6714 u4 4) u6 6),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4488 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4822 u93 93) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1210,(R Z5362 u100 100),Z1210,Z1210⟩,⟨Z2295,(R Z5701 u100 100),Z2295,Z2295⟩,⟨Z3452,(R (R Z6937 u6 6) u16 16),Z3452,Z3452⟩⟩,⟨⟨Z477,(R Z4954 u100 100),Z477,Z477⟩,⟨(R Z1473 u61 61),Z5441,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2548 121),Z5860,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩,⟨⟨Z682,Z5046,Z682,Z682⟩,⟨(R Z1762 u100 100),(R Z5536 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u84 Z2705 84),(R Z6304 u16 16),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z4296⟩,⟨⟨Z908,Z5265,Z908,Z908⟩,⟨(R u121 Z2119 121),Z5626,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),(R Z6742 u4 4),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4650⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4845 u100 100) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1271 121),Z5381,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2384 126),Z5738,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3620,Z7375,Z3620,Z3620⟩⟩,⟨⟨Z493,(R (R Z4975 u93 93) u117 117),Z493,Z493⟩,⟨Z1586,Z5466,Z1586,Z1586⟩,⟨Z2605,(R (R Z5970 u4 4) u16 16),Z2605,Z2605⟩,Z3885⟩,⟨⟨(R u71 Z746 71),Z5200,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1826,(R Z5564 u93 93),Z1826,Z1826⟩,⟨Z2826,Z6428,Z2826,Z2826⟩,Z4360⟩,⟨⟨(R u84 Z997 84),(R Z5307 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2166,Z5642,Z2166,Z2166⟩,⟨(R u121 Z3055 121),(R (R Z6785 u4 4) u16 16),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4732⟩⟩,⟨⟨⟨(R u71 Z326 71),Z4886,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),Z5406,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2432 107),(R Z5779 u117 117),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3738,(R Z7701 u24 24),Z3738,Z3738⟩⟩,⟨⟨(R u92 Z575 92),(R Z4994 u100 100),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5498,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2643,(R Z6022 u4 4),Z2643,Z2643⟩,(R Z4068 u93 93)⟩,⟨⟨(R Z806 u72 72),(R Z5225 u93 93),(R Z806 u72 72),(R Z806 u72 72)⟩,⟨(R u40 Z1925 40),(R (R Z5581 u93 93) u117 117),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2877 u117 117),Z6596,(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4416 u93 93)⟩,⟨⟨(R u84 Z1019 84),(R Z5327 u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u107 Z2222 107),(R Z5660 u100 100),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3198 126),(R Z6821 u4 4),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4770 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4798,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1158 71),Z5349,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2260,(R (R Z5689 u100 100) u117 117),Z2260,Z2260⟩,⟨Z3335,(R Z6866 u4 4),Z3335,Z3335⟩⟩,⟨⟨Z440,Z4941,Z440,Z440⟩,⟨(R u92 Z1432 92),(R Z5428 u93 93),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R Z2503 u128 128),Z5841,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3806⟩,⟨⟨Z626,Z5020,Z626,Z626⟩,⟨Z1729,(R (R Z5521 u93 93) u100 100),Z1729,Z1729⟩,⟨Z2672,Z6212,Z2672,Z2672⟩,Z4248⟩,⟨⟨(R u84 Z892 84),(R Z5248 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u40 Z2042 40),(R Z5604 u117 117),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u121 Z2951 121),(R (R Z6719 u4 4) u6 6),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4500 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4826 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1217,Z5367,Z1217,Z1217⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5705 u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3501,(R (R Z6942 u6 6) u16 16),Z3501,Z3501⟩⟩,⟨⟨Z481,(R Z4962 u117 117),Z481,Z481⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5446 u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2576,(R Z5865 u117 117),Z2576,Z2576⟩,Z3861⟩,⟨⟨Z696,Z5050,Z696,Z696⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),(R Z5540 u93 93),(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨Z2735,(R Z6328 u16 16),Z2735,Z2735⟩,Z4308⟩,⟨⟨Z917,Z5274,Z917,Z917⟩,⟨(R u121 Z2126 121),Z5630,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6748 u4 4),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4666⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4849,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1288,Z5394,Z1288,Z1288⟩,⟨(R u126 Z2391 126),(R Z5743 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3651,Z7537,Z3651,Z3651⟩⟩,⟨⟨(R u107 Z526 107),(R Z4979 u100 100),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1598,Z5472,Z1598,Z1598⟩,⟨Z2611,(R Z5980 u4 4),Z2611,Z2611⟩,Z3988⟩,⟨⟨Z754,(R Z5204 u117 117),Z754,Z754⟩,⟨Z1871,(R Z5569 u93 93),Z1871,Z1871⟩,⟨(R (R Z2848 u23 23) u39 39),(R Z6452 u24 24),(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,(R Z4372 u93 93)⟩,⟨⟨(R u84 Z1002 84),(R Z5313 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2177,Z5646,Z2177,Z2177⟩,⟨(R u121 Z3059 121),(R (R Z6791 u4 4) u16 16),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4737 u93 93)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4892,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u92 Z1370 92),Z5410,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2437,(R Z5785 u117 117),Z2437,Z2437⟩,⟨Z3757,(R Z7729 u24 24),Z3757,Z3757⟩⟩,⟨⟨(R u92 Z582 92),(R (R Z4998 u100 100) u117 117),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u1 Z1672 1),(R Z5503 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,(R Z6036 u6 6),Z2651,Z2651⟩,Z4094⟩,⟨⟨(R u1 Z814 1),(R Z5230 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1960,(R Z5585 u93 93),Z1960,Z1960⟩,⟨Z2908,Z6644,Z2908,Z2908⟩,Z4432⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5332 u93 93),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u107 Z2226 107),(R Z5665 u100 100),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z6831 u4 4) u24 24),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4803,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1167 71),(R Z5353 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2271 107),(R Z5693 u100 100),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3413,(R Z6878 u4 4),Z3413,Z3413⟩⟩,⟨⟨Z459,Z4946,Z459,Z459⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5432,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2507,Z5852,Z2507,Z2507⟩,Z3827⟩,⟨⟨(R Z649 u93 93),Z5036,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1746,(R (R Z5526 u93 93) u100 100),Z1746,Z1746⟩,⟨Z2680,Z6248,Z2680,Z2680⟩,Z4264⟩,⟨⟨Z899,(R Z5253 u100 100),Z899,Z899⟩,⟨(R u40 (R u8 Z2048 8) 40),Z5610,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨(R u121 Z2955 121),(R (R Z6724 u4 4) u6 6),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4532⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4834 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1226 84),Z5371,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2342,Z5712,Z2342,Z2342⟩,⟨Z3521,(R Z7032 u6 6),Z3521,Z3521⟩⟩,⟨⟨Z485,(R Z4966 u93 93),Z485,Z485⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5450 u100 100) u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5870 u117 117),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3866⟩,⟨⟨(R Z703 u94 94),Z5055,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u107 Z1805 107),(R (R Z5547 u93 93) u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2809 126),(R Z6348 u16 16),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4328⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5297,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z2140,(R Z5634 u117 117),Z2140,Z2140⟩,⟨(R u57 Z3020 57),(R Z6766 u4 4),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4686⟩⟩,⟨⟨⟨Z292,Z4861,Z292,Z292⟩,⟨(R u92 Z1316 92),Z5398,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2404,Z5750,Z2404,Z2404⟩,⟨Z3707,Z7612,Z3707,Z3707⟩⟩,⟨⟨(R u107 Z538 107),Z4985,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1603 u93 93),Z5487,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2619,(R Z5996 u4 4),Z2619,Z2619⟩,(R Z4002 u100 100)⟩,⟨⟨Z790,(R Z5208 u93 93),Z790,Z790⟩,⟨Z1899,(R (R Z5573 u93 93) u117 117),Z1899,Z1899⟩,⟨Z2859,Z6484,Z2859,Z2859⟩,(R Z4384 u93 93)⟩,⟨⟨(R u84 Z1008 84),Z5317,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2186,Z5650,Z2186,Z2186⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6810 u4 4),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4744⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4921,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u92 Z1377 92),(R Z5414 u117 117),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2441,Z5817,Z2441,Z2441⟩,⟨Z3775,Z7785,Z3775,Z3775⟩⟩,⟨⟨Z587,Z5002,Z587,Z587⟩,⟨(R u65 Z1695 65),Z5508,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,(R (R Z6060 u6 6) u24 24),Z2659,Z2659⟩,Z4192⟩,⟨⟨(R u65 Z845 65),(R Z5234 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1972 u104 104),(R Z5590 u100 100),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6664,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,Z4458⟩,⟨⟨Z1076,(R (R Z5336 u93 93) u117 117),Z1076,Z1076⟩,⟨(R u107 Z2238 107),(R Z5669 u100 100),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6849 u4 4),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4814 u93 93) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1174 71),(R Z5358 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2278 107),(R Z5697 u100 100),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3430,(R (R Z6890 u6 6) u24 24),Z3430,Z3430⟩⟩,⟨⟨Z470,Z4950,Z470,Z470⟩,⟨(R u30 Z1449 30),Z5437,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u121 Z2535 121),Z5856,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3835⟩,⟨⟨(R u30 Z658 30),Z5042,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1758,(R (R Z5530 u93 93) u100 100),Z1758,Z1758⟩,⟨(R u84 Z2696 84),Z6272,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z4276⟩,⟨⟨(R u84 Z904 84),(R Z5257 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u57 Z2102 57),Z5614,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2959 121),(R (R Z6733 u4 4) u16 16),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4582⟩⟩,⟨⟨⟨Z87,(R Z4839 u100 100),Z87,Z87⟩,⟨(R u57 Z1242 57),Z5377,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2347,(R Z5728 u117 117),Z2347,Z2347⟩,⟨Z3572,Z7146,Z3572,Z3572⟩⟩,⟨⟨Z489,(R Z4971 u93 93),Z489,Z489⟩,⟨Z1554,Z5459,Z1554,Z1554⟩,⟨Z2593,(R Z5958 u4 4),Z2593,Z2593⟩,Z3881⟩,⟨⟨(R u71 Z739 71),Z5195,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1820,(R Z5559 u93 93),Z1820,Z1820⟩,⟨(R u126 Z2816 126),Z6396,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4348⟩,⟨⟨(R u84 Z948 84),Z5301,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5638,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),(R Z6777 u4 4),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4704⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4865,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1339 u94 94),Z5402,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u107 Z2428 107),Z5773,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3713,Z7661,Z3713,Z3713⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z4989,(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R u92 Z1637 92),Z5493,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2633,(R Z6008 u4 4),Z2633,Z2633⟩,Z4022⟩,⟨⟨Z797,Z5221,Z797,Z797⟩,⟨(R Z1921 u117 117),(R (R Z5577 u93 93) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2872 u117 117),(R Z6526 u24 24),(R Z2872 u117 117),(R Z2872 u117 117)⟩,(R Z4404 u93 93)⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),(R Z5323 u117 117),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u107 Z2217 107),(R Z5655 u100 100),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R Z3118 u128 128),(R Z6815 u4 4),(R Z3118 u128 128),(R Z3118 u128 128)⟩,Z4748⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z4925 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 Z1421 92),(R (R Z5419 u93 93) u100 100),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2454,Z5827,Z2454,Z2454⟩,⟨Z3782,Z7801,Z3782,Z3782⟩⟩,⟨⟨(R u92 Z591 92),(R Z5008 u117 117),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u65 Z1703 65),(R Z5513 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,(R Z6126 u24 24),Z2663,Z2663⟩,(R Z4208 u100 100)⟩,⟨⟨(R u65 Z853 65),Z5240,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1976 u104 104),(R (R Z5594 u100 100) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2940 57),Z6704,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4474 u100 100)⟩,⟨⟨Z1115,(R Z5340 u100 100),Z1115,Z1115⟩,⟨Z2242,(R Z5681 u100 100),Z2242,Z2242⟩,⟨(R Z3259 u128 128),(R Z6855 u4 4),(R Z3259 u128 128),(R Z3259 u128 128)⟩,Z4788⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31532 ok31532)
