import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s26448 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6863008545114027376684) (lf 155653) (lf 155653)) (node (lf 102266125508770) (lf 630578715964833800) (lf 102266125508770) (lf 102266125508770)) (lf 136903762043093) (lf 3326231)) (node (node (lf 5436088337) (lf 7527109351664846848054) (lf 5436088337) (lf 5436088337)) (node (lf 12349513892) (lf 972867688861040652) (lf 12349513892) (lf 12349513892)) (lf 15772459235) (lf 3473755)) (node (node (lf 102814874558611) (lf 8855401027962940342330) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161600707) (lf 972868789714862112) (lf 14161600707) (lf 14161600707)) (lf 62129856929839) (lf 12482723851)) (node (node (lf 10773348927599370608644) (lf 139654620758136) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1712209) (lf 127557845778480) (lf 1712209) (lf 1712209)) (lf 2039929) (lf 9150503878454858579992))) (node (node (node (lf 872488965) (lf 9372062976718496792620) (lf 872488965) (lf 872488965)) (node (lf 792728653582860428) (lf 828750301493461000) (lf 792728653582860428) (lf 792728653582860428)) (lf 1558297154224275482) (lf 3162407)) (node (node (lf 29138736029701) (lf 8855355989767643299894) (lf 29138736029701) (lf 29138736029701)) (node (lf 9076653869361651826838) (lf 936836688792256532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15638241445) (lf 3408231)) (node (node (lf 87971467575436) (lf 128656551526476) (lf 87971467575436) (lf 87971467575436)) (node (lf 1630279) (lf 8191291205416773091360) (lf 1630279) (lf 1630279)) (lf 202317723713616) (lf 16107044875)) (node (node (lf 125906229436549) (lf 8634040113371674230868) (lf 125906229436549) (lf 125906229436549)) (node (lf 5839167571) (lf 1071971072872398928) (lf 5839167571) (lf 5839167571)) (lf 1720444884563640382) (lf 9150593950447406153752))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (node (lf 62125695672337) (lf 1071957875511640072) (lf 62125695672337) (lf 62125695672337)) (lf 12913153249393756520526) (lf 3424567)) (node (node (lf 12282175639) (lf 8855464076158700388406) (lf 12282175639) (lf 12282175639)) (node (lf 105015911276715) (lf 127556636950548) (lf 105015911276715) (lf 105015911276715)) (lf 9076870068535266394310) (lf 3359091)) (node (node (lf 53328528777241) (lf 126458199326806) (lf 53328528777241) (lf 53328528777241)) (node (lf 99740291179273090748661770) (lf 127557845680164) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 811091) (lf 94568200896536)) (node (node (lf 11208532105) (lf 8855446079352376918102) (lf 11208532105) (lf 11208532105)) (node (lf 22817710162) (lf 127557845893182) (lf 22817710162) (lf 22817710162)) (lf 139654621692128) (lf 100066027552796))) (node (node (node (lf 112711552835717) (lf 9371900851529957670964) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550856883) (lf 747674506507747340) (lf 12550856883) (lf 12550856883)) (lf 15101321433) (lf 3391821)) (node (node (lf 101715094462601) (lf 128655343566906) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216705591) (lf 118759605059606) (lf 69823216705591) (lf 69823216705591)) (lf 61030076801099) (lf 3359103)) (node (node (lf 11208532131) (lf 136354475212896) (lf 11208532131) (lf 11208532131)) (node (lf 182524299550732) (lf 972886382303821862) (lf 182524299550732) (lf 182524299550732)) (lf 8523800663) (lf 9371783742546483036184)) (node (node (lf 15637815433) (lf 8634112177562782056544) (lf 15637815433) (lf 15637815433)) (node (lf 119311441748167) (lf 127558248759390) (lf 119311441748167) (lf 119311441748167)) (lf 3195149) (lf 8412670146501176623132)))) (node (node (node (node (lf 286731) (lf 112161729380396) (lf 286731) (lf 286731)) (node (lf 128655344099490) (lf 1044912088490803208) (lf 128655344099490) (lf 128655344099490)) (lf 123709622493337) (lf 3277083)) (node (node (lf 1812111379) (lf 112162400469046) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 891813890684928012) (lf 34638307581975) (lf 34638307581975)) (lf 15504007363) (lf 3342687)) (node (node (lf 14698111123) (lf 8855419042361449857082) (lf 14698111123) (lf 14698111123)) (node (lf 14295867587) (lf 8781442900588476366880) (lf 14295867587) (lf 14295867587)) (lf 110620845065368920025317422) (lf 14227767307)) (node (node (lf 99517413499043) (lf 8412679180088710447180) (lf 99517413499043) (lf 99517413499043)) (node (lf 62128917192781) (lf 1071961177267748926) (lf 62128917192781) (lf 62128917192781)) (lf 3080313) (lf 8634031073187070640152))) (node (node (node (lf 2483134469) (lf 7896026217641687826484) (lf 2483134469) (lf 2483134469)) (node (lf 96768634421388) (lf 828753600028393480) (lf 96768634421388) (lf 96768634421388)) (lf 122060489244874) (lf 3309863)) (node (node (lf 83417800140907063963435012) (lf 8412679167994082541622) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136901614297269) (lf 118758261948436) (lf 136901614297269) (lf 136901614297269)) (lf 13208400242012121219142) (lf 3441003)) (node (node (lf 10738704524) (lf 117661971955796) (lf 10738704524) (lf 10738704524)) (node (lf 127008023044291) (lf 972868789983297572) (lf 127008023044291) (lf 127008023044291)) (lf 16175194345) (lf 6346382606463792283672)) (node (node (lf 10846928735012479320070) (lf 9150566961834990714964) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5839151171) (lf 127558248497246) (lf 5839151171) (lf 5839151171)) (lf 17114718431) (lf 9150666008041444212760))) (node (node (node (lf 10201669764) (lf 139650057355316) (lf 10201669764) (lf 10201669764)) (node (lf 11216124826914795126800) (lf 1044939576281907208) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15101321431) (lf 3277117)) (node (node (lf 118209782145171) (lf 9371981917422762115126) (lf 118209782145171) (lf 118209782145171)) (node (lf 104466155454634) (lf 828750302432985110) (lf 104466155454634) (lf 104466155454634)) (lf 9076870068535266164902) (lf 3506547)) (node (node (lf 1297089471455658000) (lf 139652339056726) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 129207314784459) (lf 828759099599880230) (lf 129207314784459) (lf 129207314784459)) (lf 2023635) (lf 8043591147639215128600)) (node (node (lf 15637815463) (lf 9150639020528540401750) (lf 15637815463) (lf 15637815463)) (node (lf 14564368595) (lf 1044946177512521798) (lf 14564368595) (lf 14564368595)) (lf 3318163) (lf 112160655638556))) (node (node (node (lf 112161729912964) (lf 9150548929844295155764) (lf 112161729912964) (lf 112161729912964)) (node (lf 12550824083) (lf 891789696731086860) (lf 12550824083) (lf 12550824083)) (lf 123709622460577) (lf 3342673)) (node (node (lf 119309428072601) (lf 7822338323837052616762) (lf 119309428072601) (lf 119309428072601)) (node (lf 12819325111) (lf 7674701301061115166742) (lf 12819325111) (lf 12819325111)) (lf 1630363545429098538) (lf 3473791)) (node (node (lf 11476983971) (lf 131956697071716) (lf 11476983971) (lf 11476983971)) (node (lf 14027432077) (lf 972874287944171562) (lf 14027432077) (lf 14027432077)) (lf 7986667575) (lf 119856968712216)) (node (node (lf 1044931881714614408) (lf 9150639026026098540640) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 122610110881943) (lf 3211535) (lf 9371900838335818137628)))) (node (node (node (node (lf 1204357) (lf 123156845821996) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 118756382769160) (lf 26941055131661) (lf 26941055131661)) (lf 1008925627905638552) (lf 3211553)) (node (node (lf 14161207443) (lf 123157516910646) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 1044939576550342668) (lf 101717107957911) (lf 101717107957911)) (lf 8634112179769926238370) (lf 3490145)) (node (node (lf 1286173) (lf 9372026955618059157562) (lf 1286173) (lf 1286173)) (node (lf 14295867525) (lf 999900283084193824) (lf 14295867525) (lf 14295867525)) (lf 140203773485287) (lf 15033171975)) (node (node (lf 11611185285) (lf 9150593979034708475980) (lf 11611185285) (lf 11611185285)) (node (lf 101553901350691461298487312) (lf 127556637884486) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16712016089) (lf 8043744270026546003992))) (node (node (node (lf 1122437) (lf 7822257255745224917044) (lf 1122437) (lf 1122437)) (node (lf 7449485359) (lf 828759097586614280) (lf 7449485359) (lf 7449485359)) (lf 1826911) (lf 3244331)) (node (node (lf 47832447000599) (lf 9150548930943806783542) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622745) (lf 108863999754260) (lf 12416622745) (lf 12416622745)) (lf 128108608643239) (lf 3309935)) (node (node (lf 1826977) (lf 126458065109076) (lf 1826977) (lf 1826977)) (node (lf 15436792007) (lf 891813892295540772) (lf 15436792007) (lf 15436792007)) (lf 16175194289) (lf 8264843990133075312664)) (node (node (lf 88859811120685952352403462) (lf 9371972926716181774420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916691) (lf 8191246185913173721150) (lf 14295916691) (lf 14295916691)) (lf 140204310257855) (lf 7822194192156302082076))) (node (node (node (lf 614411) (lf 8412634130898297126964) (lf 614411) (lf 614411)) (node (lf 1466419) (lf 999917873659625480) (lf 1466419) (lf 1466419)) (lf 17114587351) (lf 3408201)) (node (node (lf 18143619768341) (lf 9372062982216054931510) (lf 18143619768341) (lf 18143619768341)) (node (lf 483381) (lf 6493992586751244533782) (lf 483381) (lf 483381)) (lf 15638257893) (lf 3424633)) (node (node (lf 123705863938201) (lf 128657491050586) (lf 123705863938201) (lf 123705863938201)) (node (lf 128657491853515) (lf 909828290939273254) (lf 128657491853515) (lf 128657491853515)) (lf 1728691) (lf 9150395792063801491480)) (node (node (lf 12416589989) (lf 8412724223781565628506) (lf 12416589989) (lf 12416589989)) (node (lf 47834326425623) (lf 1044957172628963398) (lf 47834326425623) (lf 47834326425623)) (lf 3547567) (lf 123155772080156))) (node (node (node (lf 1140957193) (lf 8855419039062914973748) (lf 1140957193) (lf 1140957193)) (node (lf 3557187605) (lf 999876089398591500) (lf 3557187605) (lf 3557187605)) (lf 1859683) (lf 3473749)) (node (node (lf 972878685320454294) (lf 8633995063081749282874) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 139650796044470) (lf 1044957169407737878) (lf 139650796044470) (lf 139650796044470)) (lf 129207851638955) (lf 10469212167)) (node (node (lf 15235113123) (lf 131956831289446) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 891813893100847152) (lf 6376005711) (lf 6376005711)) (lf 16712130743) (lf 128653061865496)) (node (node (lf 1400875) (lf 9371999957110039068772) (lf 1400875) (lf 1400875)) (lf 118211661586583) (lf 3326223) (lf 8265123215508996046876)))) (node (node (node (node (lf 1597587) (lf 131952938975276) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 1044917586049024008) (lf 26941055082509) (lf 26941055082509)) (lf 1117015867454554264) (lf 3178789)) (node (node (lf 29138736029715) (lf 131953610063926) (lf 29138736029715) (lf 29138736029715)) (node (lf 7010591510958326464662) (lf 936831191234035732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 195719848542244) (lf 3424613)) (node (node (lf 15944730714125) (lf 119860458373196) (lf 15944730714125) (lf 15944730714125)) (node (lf 116561924341892) (lf 1044939577892519968) (lf 116561924341892) (lf 116561924341892)) (lf 139654084813030) (lf 15435874315)) (node (node (lf 15369281669) (lf 9150666036628746534988) (lf 15369281669) (lf 15369281669)) (node (lf 16107839692) (lf 127556906319946) (lf 16107839692) (lf 16107839692)) (lf 1121531562716496056) (lf 8265123213309972791320))) (node (node (node (lf 73735) (lf 117659824472116) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 936849886690279432) (lf 4228243495) (lf 4228243495)) (lf 53332690001999) (lf 3260721)) (node (node (lf 10256777044238822162438) (lf 8855446061760190873654) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1116994424628740248) (lf 15570763796) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 131407143526599) (lf 3441009)) (node (node (lf 1564823) (lf 139652204838996) (lf 1564823) (lf 1564823)) (node (lf 22012362760) (lf 1071957877390688292) (lf 22012362760) (lf 22012362760)) (lf 16174948529) (lf 8855139800492854706200)) (node (node (lf 127005875298467) (lf 9150666041026793046100) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698569923) (lf 8191291221909447508030) (lf 14698569923) (lf 14698569923)) (lf 2089185) (lf 8486313007608072929308))) (node (node (node (lf 81000833945388945089052676) (lf 8412670159695316156468) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282405043) (lf 675616911396077580) (lf 12282405043) (lf 12282405043)) (lf 193520556818512) (lf 3260747)) (node (node (lf 1261021641035644936) (lf 119859250413626) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 434205) (lf 6494019608349008805910) (lf 434205) (lf 434205)) (lf 16712016101) (lf 3539321)) (node (node (lf 2885984291) (lf 125359358771296) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 127555698212902) (lf 44535388921869) (lf 44535388921869)) (lf 8121147495) (lf 8043600154838469885976)) (node (node (lf 15637880997) (lf 9150639022727563657306) (lf 15637880997) (lf 15637880997)) (node (lf 12618104422856248672278) (lf 127557845991498) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3227913) (lf 131951865233436))) (node (node (node (lf 2214731785) (lf 8855464075059188760628) (lf 2214731785) (lf 2214731785)) (node (lf 101167217918116) (lf 6272568601973985820684) (lf 101167217918116) (lf 101167217918116)) (lf 7181492323) (lf 3490135)) (node (node (lf 10404368996933625331722) (lf 8265096210403906191418) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1663171) (lf 1044939577489866778) (lf 1663171) (lf 1663171)) (lf 1957999) (lf 12080021515)) (node (node (lf 55528894341157) (lf 136355146301546) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731147) (lf 1071957878195994672) (lf 7449731147) (lf 7449731147)) (lf 16577781975) (lf 8265060162915189489688)) (node (node (lf 102815948431523) (lf 9372063008604333998182) (lf 102815948431523) (lf 102815948431523)) (lf 9076770979996205891734) (lf 3211543) (lf 9372062967922403770396))))) (node (node (node (node (node (lf 286725) (lf 100067101294636) (lf 286725) (lf 286725)) (node (lf 128654404575394) (lf 5682227753418909384712) (lf 128654404575394) (lf 128654404575394)) (lf 119311441764505) (lf 3490073)) (node (node (lf 5436219409) (lf 8264979114614571089974) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 828753600296828940) (lf 1499191) (lf 1499191)) (lf 15369789635) (lf 3490139)) (node (node (lf 120407060603027) (lf 9150548933142830039098) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 7010555469509138186272) (lf 15235342531) (lf 15235342531)) (lf 69826572574823) (lf 13690830855)) (node (node (lf 11611185315) (lf 8412670172889455689804) (lf 11611185315) (lf 11611185315)) (node (lf 7583965263) (lf 118760007991358) (lf 7583965263) (lf 7583965263)) (lf 25233924214) (lf 8043735262827291246616))) (node (node (node (lf 1409359877) (lf 6863008549512073887796) (lf 1409359877) (lf 1409359877)) (node (lf 96768634470564) (lf 972865489569316872) (lf 96768634470564) (lf 96768634470564)) (lf 1558297154224209946) (lf 3211559)) (node (node (lf 46730922074117) (lf 8634031089679745056822) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653868811560468630) (lf 118757993480212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 127558718603428) (lf 3457383)) (node (node (lf 10738704538) (lf 131955086458956) (lf 10738704538) (lf 10738704538)) (node (lf 5839052867) (lf 1044949473497317408) (lf 5839052867) (lf 5839052867)) (lf 202317723713584) (lf 16643981323)) (node (node (lf 8412526040113556504708) (lf 9150548947436481200212) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107603027) (lf 122060287705182) (lf 6107603027) (lf 6107603027)) (lf 1720444884563509310) (lf 9371954879332323426328))) (node (node (node (lf 1677860873) (lf 128654940913716) (lf 1677860873) (lf 1677860873)) (node (lf 1369121227842879504) (lf 7674701293364533772296) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 12913288357932669026382) (lf 3522871)) (node (node (lf 118209782161559) (lf 9371972910223507357750) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015911276699) (lf 127557308121108) (lf 105015911276699) (lf 105015911276699)) (lf 9076870068535266394278) (lf 3391859)) (node (node (lf 53328528744465) (lf 128657222615126) (lf 53328528744465) (lf 53328528744465)) (node (lf 99740291233316286277107722) (lf 1071975469576732708) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 679987) (lf 7822194189957278826520)) (node (node (lf 15637733541) (lf 9150593984532266614870) (lf 15637733541) (lf 15637733541)) (node (lf 186922681647124) (lf 1071984267414585406) (lf 186922681647124) (lf 186922681647124)) (lf 3195139) (lf 9150404801462079504412))) (node (node (node (lf 112711552966797) (lf 8043744285419708792884) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 792710503452540940) (lf 12282388643) (lf 12282388643)) (lf 123710025179297) (lf 3440973)) (node (node (lf 119307280507017) (lf 131953878499386) (lf 119307280507017) (lf 119307280507017)) (node (lf 69823216672815) (lf 999900282413105174) (lf 69823216672815) (lf 69823216672815)) (lf 61030076801067) (lf 3383707)) (node (node (lf 11476967587) (lf 139653010145376) (lf 11476967587) (lf 11476967587)) (node (lf 14027432139) (lf 972891879862042662) (lf 14027432139) (lf 14027432139)) (lf 8523800631) (lf 112160387203096)) (node (node (lf 15637880969) (lf 8855473106447699329120) (lf 15637880969) (lf 15637880969)) (node (lf 119311441748119) (lf 130857454731374) (lf 119311441748119) (lf 119311441748119)) (lf 3244301) (lf 8486457122796149047324)))) (node (node (node (node (lf 286739) (lf 116559775957036) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 693629111150739464) (lf 1417261) (lf 1417261)) (lf 136903762026649) (lf 3293467)) (node (node (lf 1812127763) (lf 116560447045686) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 936849886958714892) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15504007331) (lf 3375457)) (node (node (lf 14698373275) (lf 9150611983537613340730) (lf 14698373275) (lf 14698373275)) (node (lf 15369609411) (lf 891813892027105312) (lf 15369609411) (lf 15369609411)) (lf 110621361578709332299202606) (lf 14362001415)) (node (node (lf 125905692565667) (lf 8634040108973627719756) (lf 125905692565667) (lf 125905692565667)) (node (lf 53331750395921) (lf 909835988728627270) (lf 53331750395921) (lf 53331750395921)) (lf 16712130793) (lf 8855392002071987912728))) (node (node (node (lf 2483200005) (lf 8264961099116549947444) (lf 2483200005) (lf 2483200005)) (node (lf 3288719403) (lf 972868788104249352) (lf 3288719403) (lf 3288719403)) (lf 122060489244826) (lf 3326247)) (node (node (lf 83418980732527781374738436) (lf 8486466144289054965814) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416639129) (lf 101166210138132) (lf 12416639129) (lf 12416639129)) (lf 13208400242012121219110) (lf 3457387)) (node (node (lf 1319067) (lf 119860995244116) (lf 1319067) (lf 1319067)) (node (lf 14362927298) (lf 972870989006585892) (lf 14362927298) (lf 14362927298)) (lf 132507192074449) (lf 85772107743256)) (node (node (lf 10847144907794593103878) (lf 9371927890719907987540) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430150867) (lf 1071978769453793374) (lf 14430150867) (lf 14430150867)) (lf 17114718399) (lf 9372062965723380514840))) (node (node (node (lf 106507) (lf 7822338320538517733428) (lf 106507) (lf 106507)) (node (lf 1369155862660497424) (lf 8781505937789120135176) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 140202699612375) (lf 3309887)) (node (node (lf 14429905047) (lf 8855491097756464660534) (lf 14429905047) (lf 14429905047)) (node (lf 104466155454618) (lf 972865490508840982) (lf 104466155454618) (lf 104466155454618)) (lf 9076870067985174806694) (lf 3252619)) (node (node (lf 1297089471455625232) (lf 123159932829786) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 129207314768067) (lf 1044931881713664038) (lf 129207314768067) (lf 129207314768067)) (lf 2023603) (lf 8412526029114077249560)) (node (node (lf 12416508041) (lf 9150666042126304673878) (lf 12416508041) (lf 12416508041)) (node (lf 14497259730) (lf 972891882009526342) (lf 14497259730) (lf 14497259730)) (lf 3449251) (lf 116558702215196))) (node (node (node (lf 918828892453707908) (lf 9371909858729212428340) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6863008549520194945170) (lf 909804095509004300) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15101272225) (lf 3375445)) (node (node (lf 119309428007049) (lf 7896125300132025040954) (lf 119309428007049) (lf 119309428007049)) (node (lf 140200551866551) (lf 1044939577221431318) (lf 140200551866551) (lf 140200551866551)) (lf 1630363545428901930) (lf 3506559)) (node (node (lf 12013854883) (lf 136354743648356) (lf 12013854883) (lf 12013854883)) (node (lf 114362968260748) (lf 118759605223466) (lf 114362968260748) (lf 114362968260748)) (lf 17114800375) (lf 123155503644696)) (node (node (lf 1044936279761125512) (lf 9150666047623862812768) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 135804250415303) (lf 3244303) (lf 8265105201110486532124)))) (node (node (node (node (lf 1335429) (lf 125355869110316) (lf 1335429) (lf 1335429)) (node (lf 3020251173) (lf 127552475791368) (lf 3020251173) (lf 3020251173)) (lf 9150593986187843240088) (lf 3244321)) (node (node (lf 12013756563) (lf 125356540198966) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 1044949472155140108) (lf 105015777091735) (lf 105015777091735)) (lf 1876069) (lf 3514795)) (node (node (lf 18143888236565) (lf 9372062984415078187066) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369609349) (lf 127555698163744) (lf 15369609349) (lf 15369609349)) (lf 1144046262788374758) (lf 15033171979)) (node (node (lf 15369347237) (lf 9371954907919625748556) (lf 15369347237) (lf 15369347237)) (node (lf 132506252353741) (lf 1071965575314260038) (lf 132506252353741) (lf 132506252353741)) (lf 16712016057) (lf 8265105198911463276568))) (node (node (node (lf 11074117765) (lf 9150422829054728552500) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 7010555456314998652936) (lf 3154468903) (lf 3154468903)) (lf 53332690034775) (lf 3178801)) (node (node (lf 10256632912558071889926) (lf 9371909859828724056118) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16711622837) (lf 114361557975060) (lf 16711622837) (lf 16711622837)) (lf 135805726957799) (lf 3342703)) (node (node (lf 1269911) (lf 128657088397396) (lf 1269911) (lf 1269911)) (node (lf 126458200121538) (lf 936849888569327652) (lf 126458200121538) (lf 126458200121538)) (lf 132507191877809) (lf 8412417942723020161048)) (node (node (lf 12282290339) (lf 9150621005030519259220) (lf 12282290339) (lf 12282290339)) (node (lf 14698602707) (lf 1044943977952362558) (lf 14698602707) (lf 14698602707)) (lf 1148553160883421374) (lf 98966515908636))) (node (node (node (lf 1155085) (lf 8855355988668131672116) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 127557845450760) (lf 3691421747) (lf 3691421747)) (lf 1144037465621479638) (lf 3457353)) (node (node (lf 13745439023113) (lf 112162668904506) (lf 13745439023113) (lf 13745439023113)) (node (lf 483373) (lf 828752501456273430) (lf 483373) (lf 483373)) (lf 16175145191) (lf 3449251)) (node (node (lf 123156108116120) (lf 131956025983066) (lf 123156108116120) (lf 123156108116120)) (node (lf 1053962173263995074) (lf 936849888703545382) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 135255098540210) (lf 9371756720948718764056)) (node (node (lf 11879620745) (lf 8855446081551400173658) (lf 11879620745) (lf 11879620745)) (node (lf 52232641372183) (lf 972891882277961802) (lf 52232641372183) (lf 52232641372183)) (lf 3383707) (lf 125354795368476))) (node (node (node (lf 2214731789) (lf 9371927873127721943092) (lf 2214731789) (lf 2214731789)) (node (lf 3557072917) (lf 127552744226828) (lf 3557072917) (lf 3557072917)) (lf 6913040483) (lf 3490133)) (node (node (lf 972878684850667656) (lf 8855355991966666555450) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1597507) (lf 1071984264730230806) (lf 1597507) (lf 1597507)) (lf 130857656139978) (lf 10469212171)) (node (node (lf 8338730055520019054755) (lf 136354877866086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449747535) (lf 936849889374634032) (lf 7449747535) (lf 7449747535)) (lf 17114783975) (lf 131951596797976)) (node (node (lf 58827831877675) (lf 9372063007504822370404) (lf 58827831877675) (lf 58827831877675)) (lf 9076798002144061571270) (lf 3195157) (lf 9150593952646429409308)))) (node (node (node (node (lf 1597603) (lf 136350985551916) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 5903651732698609958920) (lf 97318390292645) (lf 97318390292645)) (lf 1794139) (lf 3195173)) (node (node (lf 46730922074131) (lf 136351656640566) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651925158) (lf 118757322309652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 23891583012) (lf 3457381)) (node (node (lf 18143888187405) (lf 123158993305676) (lf 18143888187405) (lf 18143888187405)) (node (lf 125358017364100) (lf 972886381901168672) (lf 125358017364100) (lf 125358017364100)) (lf 139654017663206) (lf 15704342535)) (node (node (lf 99517413499013) (lf 9372062994310682837068) (lf 99517413499013) (lf 99517413499013)) (node (lf 131956429430988) (lf 118761215950928) (lf 131956429430988) (lf 131956429430988)) (lf 2089087) (lf 9150566928849641881624))) (node (node (node (lf 188423) (lf 119858847760436) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 118759604944904) (lf 7449468967) (lf 7449468967)) (lf 69825498701911) (lf 3309873)) (node (node (lf 10268893331) (lf 9150593966940080570422) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 130854232637460) (lf 1531963) (lf 1531963)) (lf 127008828350631) (lf 3457393)) (node (node (lf 1826967) (lf 119861129461846) (lf 1826967) (lf 1826967)) (node (lf 1663051) (lf 8781505953182282924068) (lf 1663051) (lf 1663051)) (lf 1085498367650955440) (lf 9150287705672744402968)) (node (node (lf 126456052375714) (lf 8412697199984778100822) (lf 126456052375714) (lf 126456052375714)) (node (lf 14698569875) (lf 1044949475510583358) (lf 14698569875) (lf 14698569875)) (lf 2040049) (lf 8855247889082935050268))) (node (node (node (lf 81000834017446539126980612) (lf 8486457135990288580660) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550840499) (lf 693631310173995020) (lf 12550840499) (lf 12550840499)) (lf 193520556818464) (lf 3293515)) (node (node (lf 88520954929289) (lf 123157785346106) (lf 88520954929289) (lf 88520954929289)) (node (lf 368669) (lf 855785094336987158) (lf 368669) (lf 368669)) (lf 16712081641) (lf 3187075)) (node (node (lf 2886000675) (lf 126458870415456) (lf 2886000675) (lf 2886000675)) (node (lf 182524299550794) (lf 1071957877524906022) (lf 182524299550794) (lf 182524299550794)) (lf 8121147479) (lf 9150404799263056248856)) (node (node (lf 15637717129) (lf 9150666044325327929434) (lf 15637717129) (lf 15637717129)) (node (lf 12618104419007622332438) (lf 999917878491463760) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3260681) (lf 136349911810076))) (node (node (node (lf 3288473609) (lf 8855473082258443518004) (lf 3288473609) (lf 3288473609)) (node (lf 12349513906) (lf 6493929530858903093260) (lf 12349513906) (lf 12349513906)) (lf 7181459523) (lf 3359067)) (node (node (lf 10537361555) (lf 8634031091878768312378) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 127557845598234) (lf 1728707) (lf 1728707)) (lf 62129856929895) (lf 12214255623)) (node (node (lf 10773132750418740527108) (lf 139653681234026) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6375989319) (lf 7305766433879904206896) (lf 6375989319) (lf 6375989319)) (lf 16577781943) (lf 8412634115505134338072)) (node (node (lf 129204227498147) (lf 9150666053121420951658) (lf 129204227498147) (lf 129204227498147)) (lf 9076798002144061472918) (lf 3227927) (lf 6715425585324827770924))))) (node (node (node (node (node (lf 548869) (lf 102266124582956) (lf 548869) (lf 548869)) (node (lf 128655344107691) (lf 5903588682303826657288) (lf 128655344107691) (lf 128655344107691)) (lf 123709622509721) (lf 3195163)) (node (node (lf 1204243) (lf 9150422830154240180278) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 972870987395973132) (lf 34638307680295) (lf 34638307680295)) (lf 15369789603) (lf 3277151)) (node (node (lf 120409073885339) (lf 9371909862027747311674) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161633475) (lf 7674638256163890004000) (lf 14161633475) (lf 14161633475)) (lf 69826438324327) (lf 13690830859)) (node (node (lf 12148056227) (lf 9150539935839179931724) (lf 12148056227) (lf 12148056227)) (node (lf 6510223437) (lf 999903583229689918) (lf 6510223437) (lf 6510223437)) (lf 25233924214) (lf 8412670144302153367576))) (node (node (node (lf 2483101701) (lf 100067638165556) (lf 2483101701) (lf 2483101701)) (node (lf 96768634470540) (lf 1044923083607244808) (lf 96768634470540) (lf 96768634470540)) (lf 1558295504352788506) (lf 3227943)) (node (node (lf 46732801155093) (lf 8855392018564662329398) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 127554086502420) (lf 12416639157) (lf 12416639157)) (lf 1892455) (lf 3359083)) (node (node (lf 87971467575436) (lf 136353133035596) (lf 87971467575436) (lf 87971467575436)) (node (lf 6912925767) (lf 127557845647392) (lf 6912925767) (lf 6912925767)) (lf 1657386792661942320) (lf 17046683659)) (node (node (lf 1368103) (lf 9371909876321398472788) (lf 1368103) (lf 1368103)) (node (lf 5704933443) (lf 15571026104) (lf 5704933443) (lf 5704933443)) (lf 17114783983) (lf 9150620972045170425880))) (node (node (node (lf 9739988966106397196292) (lf 131953475846196) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1369155862660497452) (lf 972881982243979272) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 123710025195735) (lf 3391803)) (node (node (lf 12282159251) (lf 8634112154473037873206) (lf 12282159251) (lf 12282159251)) (node (lf 105015911211163) (lf 15571025940) (lf 105015911211163) (lf 105015911211163)) (lf 8781695141208057757862) (lf 3424627)) (node (node (lf 1297054836503805968) (lf 131955757547606) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 120410282221763) (lf 828755801064947750) (lf 120410282221763) (lf 120410282221763)) (lf 1666396739890462770) (lf 8412490000317058220056)) (node (node (lf 12416589991) (lf 8634103164865969160278) (lf 12416589991) (lf 12416589991)) (node (lf 186922681647124) (lf 7674755370644922777670) (lf 186922681647124) (lf 186922681647124)) (lf 3227907) (lf 102265050841116))) (node (node (node (lf 94568470126724) (lf 8265105214304626065460) (lf 94568470126724) (lf 94568470126724)) (node (lf 12282388627) (lf 101164465160204) (lf 12282388627) (lf 12282388627)) (lf 15101321377) (lf 3457357)) (node (node (lf 119309428007063) (lf 136351925076026) (lf 119309428007063) (lf 119309428007063)) (node (lf 1432179320012849198) (lf 127555698081814) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 61030076604459) (lf 3408255)) (node (node (lf 12013838499) (lf 126459138850916) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082829) (lf 127557845696550) (lf 114912724082829) (lf 114912724082829)) (lf 7986798679) (lf 116558433779736)) (node (node (lf 828759099600830600) (lf 9371981940512506298464) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 122610110881991) (lf 1071984269562069086) (lf 122610110881991) (lf 122610110881991)) (lf 3260685) (lf 8855392004271011168284)))) (node (node (node (node (lf 548899) (lf 117659287601196) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 720650709317615624) (lf 26941055131685) (lf 26941055131685)) (lf 136904298930329) (lf 3326235)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 118759604977676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15772442819) (lf 3408225)) (node (node (lf 120409073868947) (lf 8855473085556978401338) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369674947) (lf 936849888300892192) (lf 15369674947) (lf 15369674947)) (lf 110621361574202983892762670) (lf 14362001419)) (node (node (lf 125906229436579) (lf 9150548943038434689100) (lf 125906229436579) (lf 125906229436579)) (node (lf 7584096337) (lf 118760544862278) (lf 7584096337) (lf 7584096337)) (lf 16712130777) (lf 9150539907251877609496))) (node (node (node (lf 9463472261) (lf 9371765743541136310324) (lf 9463472261) (lf 9463472261)) (node (lf 3288719399) (lf 1044926382142177288) (lf 3288719399) (lf 3288719399)) (lf 122060489179290) (lf 3162411)) (node (node (lf 83418980840616371656237060) (lf 8634040096878999814198) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16711622839) (lf 101166881308692) (lf 16711622839) (lf 16711622839)) (lf 13208400238163494748198) (lf 3506539)) (node (node (lf 1319063) (lf 123159530176596) (lf 1319063) (lf 1319063)) (node (lf 15436669122) (lf 7010555471708161441828) (lf 15436669122) (lf 15436669122)) (lf 132507192074417) (lf 7526974227183351070744)) (node (node (lf 10847144912192639614982) (lf 9371954912317672259668) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698586323) (lf 130857454469230) (lf 14698586323) (lf 14698586323)) (lf 17114587327) (lf 6641602571436743295004))) (node (node (node (lf 221195) (lf 7896125296833490157620) (lf 221195) (lf 221195)) (node (lf 16174686381) (lf 1044946173351772168) (lf 16174686381) (lf 16174686381)) (lf 14967070935) (lf 3350935)) (node (node (lf 963870386017198226) (lf 9371999931821271629878) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 104466155389082) (lf 1044923084546768918) (lf 104466155389082) (lf 104466155389082)) (lf 132506789404901) (lf 3375481)) (node (node (lf 10805813401) (lf 125358956118106) (lf 10805813401) (lf 10805813401)) (node (lf 119860459299010) (lf 855785095410728998) (lf 119860459299010) (lf 119860459299010)) (lf 1859795) (lf 8486313005409049673752)) (node (node (lf 15637880999) (lf 9372026971011221946454) (lf 15637880999) (lf 15637880999)) (node (lf 1761367) (lf 999917877820375110) (lf 1761367) (lf 1761367)) (lf 3482023) (lf 117658213859356))) (node (node (node (lf 385041) (lf 8265123228703135580212) (lf 385041) (lf 385041)) (node (lf 1482805) (lf 936825693675880460) (lf 1482805) (lf 1482805)) (lf 15101206689) (lf 3391829)) (node (node (lf 828750302635278472) (lf 8043699252721969889338) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 17114325179) (lf 972891878788300822) (lf 17114325179) (lf 17114325179)) (lf 1630361895557480490) (lf 702645106632753159)) (node (node (lf 15235080355) (lf 139653278580836) (lf 15235080355) (lf 15235080355)) (node (lf 5436465227) (lf 1071957877793341482) (lf 5436465227) (lf 5436465227)) (lf 16712130791) (lf 125354526933016)) (node (node (lf 1044936280432230536) (lf 9372026976508780085344) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 119311441649815) (lf 3260687) (lf 8412679153700431380508)))) (node (node (node (node (lf 1597573) (lf 126455380754476) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 828744803935240200) (lf 24741897609229) (lf 24741897609229)) (lf 1117012018962530456) (lf 3277089)) (node (node (lf 14161240211) (lf 126456051843126) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 127557845483532) (lf 100617327796375) (lf 100617327796375)) (lf 23891583074) (lf 3375461)) (node (node (lf 18143888236557) (lf 116561923440716) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369674885) (lf 7674701306558673305632) (lf 15369674885) (lf 15369674885)) (lf 131957436268774) (lf 15301640199)) (node (node (lf 12148056197) (lf 9371972922318135263308) (lf 12148056197) (lf 12148056197)) (node (lf 131956429430988) (lf 936859785516154954) (lf 131956429430988) (lf 131956429430988)) (lf 16711884985) (lf 9150548914451132366872))) (node (node (node (lf 1155205) (lf 112162266251316) (lf 1155205) (lf 1155205)) (node (lf 4228243499) (lf 855785093397463048) (lf 4228243499) (lf 4228243499)) (lf 53332690034767) (lf 3211569)) (node (node (lf 10256777027746147745798) (lf 8855419040162426601526) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 136901614280857) (lf 14497021972) (lf 136901614280857) (lf 136901614280857)) (lf 131407277777095) (lf 3375473)) (node (node (lf 1564827) (lf 131955623329876) (lf 1564827) (lf 1564827)) (node (lf 5436399625) (lf 118759605174308) (lf 5436399625) (lf 5436399625)) (lf 16175145169) (lf 8486204919017992585240)) (node (node (lf 15503515811) (lf 9150639019429028773972) (lf 15503515811) (lf 15503515811)) (node (lf 14430134467) (lf 8781541996272953114686) (lf 14430134467) (lf 14430134467)) (lf 2089209) (lf 8043591149838238384156))) (node (node (node (lf 42334217805837) (lf 8043735278220454035508) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557187619) (lf 1044957168468213768) (lf 3557187619) (lf 3557187619)) (lf 1843297) (lf 3162443)) (node (node (lf 18143619768329) (lf 116560715481146) (lf 18143619768329) (lf 18143619768329)) (node (lf 483357) (lf 972867689532129302) (lf 483357) (lf 483357)) (lf 16712016103) (lf 3473785)) (node (node (lf 1335331) (lf 136354072559706) (lf 1335331) (lf 1335331)) (node (lf 128657491845314) (lf 118759605190694) (lf 128657491845314) (lf 128657491845314)) (lf 2023543) (lf 100065759117336)) (node (node (lf 15637815461) (lf 9150593986731289870426) (lf 15637815461) (lf 15637815461)) (node (lf 65426780905495) (lf 8191291228506517274698) (lf 65426780905495) (lf 65426780905495)) (lf 3178761) (lf 126454307012636))) (node (node (node (lf 3288473613) (lf 9371954894725486215220) (lf 3288473613) (lf 3288473613)) (node (lf 1387137825643986964) (lf 1071933684510261260) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 7181475939) (lf 3359063)) (node (node (lf 1269787) (lf 9150503897146556252218) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 828753601236353050) (lf 5033746499) (lf 5033746499)) (lf 130857656139946) (lf 11543085067)) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 118759605272624) (lf 5302214727) (lf 5302214727)) (lf 17114783959) (lf 136349643374616)) (node (node (lf 90067113590792198824411146) (lf 9150639029324633423974) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 8191327264458147414166) (lf 3227925) (lf 9371954881531346681884)))) (node (node (node (node (lf 106663500726404) (lf 139649520484396) (lf 106663500726404) (lf 106663500726404)) (node (lf 97318390292621) (lf 828747002958528520) (lf 97318390292621) (lf 97318390292621)) (lf 52232909840411) (lf 3227941)) (node (node (lf 29139004497941) (lf 139650191573046) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 127553415331860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15638241507) (lf 3506533)) (node (node (lf 2214830101) (lf 125358016593996) (lf 2214830101) (lf 2214830101)) (node (lf 125358554235012) (lf 1044943975939096608) (lf 125358554235012) (lf 125358554235012)) (lf 1974385) (lf 15704342539)) (node (node (lf 125906229502117) (lf 8043744303011894837332) (lf 125906229502117) (lf 125906229502117)) (node (lf 16107962577) (lf 999913478834339920) (lf 16107962577) (lf 16107962577)) (lf 69826438225983) (lf 9371927857734559154200))) (node (node (node (lf 319495) (lf 123157382692916) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 999900281473581064) (lf 7449600047) (lf 7449600047)) (lf 69825498701903) (lf 3391797)) (node (node (lf 100615582834835) (lf 8486529194683838267446) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576050203) (lf 936853181466918932) (lf 34638576050203) (lf 34638576050203)) (lf 135805726941383) (lf 3482023)) (node (node (lf 1827007) (lf 123159664394326) (lf 1827007) (lf 1827007)) (node (lf 58829979623499) (lf 972886382169604132) (lf 58829979623499) (lf 58829979623499)) (lf 974947) (lf 9371648634557661675544)) (node (node (lf 11879637157) (lf 8855419057754612645974) (lf 11879637157) (lf 11879637157)) (node (lf 8043744303020015894674) (lf 8781587032269226901566) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2040033) (lf 9150395794262824747036))) (node (node (node (lf 95118293049477) (lf 8855392017465150701620) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170915) (lf 720652908340871180) (lf 12148170915) (lf 12148170915)) (lf 193520556703776) (lf 3342667)) (node (node (lf 101715631349911) (lf 125356808634426) (lf 101715631349911) (lf 101715631349911)) (node (lf 1423169371576303644) (lf 891813891356016662) (lf 1423169371576303644) (lf 1423169371576303644)) (lf 1117024664621465828) (lf 3219847)) (node (node (lf 3422871587) (lf 128657893703776) (lf 3422871587) (lf 3422871587)) (node (lf 1495239061920104460) (lf 972881984257245222) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 8121147447) (lf 9371765728147973521432)) (node (node (lf 12416589961) (lf 9372026973210245202010) (lf 12416589961) (lf 12416589961)) (node (lf 12618104422856248573974) (lf 127557846040656) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3293449) (lf 139648446742556))) (node (node (node (lf 5435957257) (lf 9150620987438333214772) (lf 5435957257) (lf 5435957257)) (node (lf 101167217918116) (lf 972865489837752332) (lf 101167217918116) (lf 101167217918116)) (lf 7181459491) (lf 3391835)) (node (node (lf 12550643867) (lf 8855392020763685584954) (lf 12550643867) (lf 12550643867)) (node (lf 1859779) (lf 972867690203217952) (lf 1859779) (lf 1859779)) (lf 69826572574827) (lf 12214255627)) (node (node (lf 10773348927599370608674) (lf 136355548954736) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7449731143) (lf 1044939578966261808) (lf 7449731143) (lf 7449731143)) (lf 16577650871) (lf 8633995044390051610648)) (node (node (lf 129205167038635) (lf 9372063010803357253738) (lf 129205167038635) (lf 129205167038635)) (lf 9076798001593970114710) (lf 3277079) (lf 98967589650476))))) (node (node (node (node (node (lf 155659) (lf 7822257251347178405932) (lf 155659) (lf 155659)) (node (lf 1053944578930204834) (lf 828739306377019400) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 136903762043033) (lf 3244315)) (node (node (lf 1543675923) (lf 9371783759039157452854) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 972874285930905612) (lf 30239992635415) (lf 30239992635415)) (lf 15772475619) (lf 3318163)) (node (node (lf 12550627475) (lf 8265123232001670463546) (lf 12550627475) (lf 12550627475)) (node (lf 15235375299) (lf 972874287273082912) (lf 15235375299) (lf 15235375299)) (lf 61030076833839) (lf 14227767303)) (node (node (lf 15369281699) (lf 8265105227498765598796) (lf 15369281699) (lf 15369281699)) (node (lf 7583965261) (lf 127556101013566) (lf 7583965261) (lf 7583965261)) (lf 25233924214) (lf 8486457120597125791768))) (node (node (node (lf 1409392645) (lf 7527091336166825705524) (lf 1409392645) (lf 1409392645)) (node (lf 95119165653132) (lf 972867688592605192) (lf 95119165653132) (lf 95119165653132)) (lf 120410684874907) (lf 3260711)) (node (node (lf 46732801187861) (lf 8265105215404137693238) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107974297) (lf 101166075904020) (lf 101717107974297) (lf 101717107974297)) (lf 61029808136231) (lf 3391851)) (node (node (lf 10537353356) (lf 139651667968076) (lf 10537353356) (lf 10537353356)) (node (lf 98531217821735768159698950) (lf 828753601907441700) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 202317723467824) (lf 1080987063388209159)) (node (node (lf 56628540203047) (lf 8265123246295321624660) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107619411) (lf 130856380727406) (lf 6107619411) (lf 6107619411)) (lf 17114783935) (lf 9150638986443679940632))) (node (node (node (lf 10268778629) (lf 136351522422836) (lf 10268778629) (lf 10268778629)) (node (lf 11216124826914795126800) (lf 8191210127429340741640) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15101321435) (lf 3178813)) (node (node (lf 14429642899) (lf 8855473083357955145782) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 130857453862932) (lf 102816351084699) (lf 102816351084699)) (lf 9076843046387410583718) (lf 3473779)) (node (node (lf 10625756950164750401552) (lf 136353804124246) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 129206375243971) (lf 972870989140803622) (lf 129206375243971) (lf 129206375243971)) (lf 2023651) (lf 98966247473176)) (node (node (lf 11879637129) (lf 9371981935014948159574) (lf 11879637129) (lf 11879637129)) (node (lf 22817710100) (lf 8191264204709729747014) (lf 22817710100) (lf 22817710100)) (lf 3293443) (lf 9150422815860589019164))) (node (node (node (lf 112160656171140) (lf 8412679166894570913844) (lf 112160656171140) (lf 112160656171140)) (node (lf 12550824099) (lf 855760899175251980) (lf 12550824099) (lf 12550824099)) (lf 15101272273) (lf 3490125)) (node (node (lf 119307817394313) (lf 139650460008506) (lf 119307817394313) (lf 119307817394313)) (node (lf 1432213954964668462) (lf 1071957876451164182) (lf 1432213954964668462) (lf 1432213954964668462)) (lf 1630363545429098570) (lf 3441023)) (node (node (lf 15235063971) (lf 128658162139236) (lf 15235063971) (lf 15235063971)) (node (lf 13758980237) (lf 1044957170481479718) (lf 13758980237) (lf 13758980237)) (lf 7986798647) (lf 117657945423896)) (node (node (lf 1044936280432230564) (lf 8855491120846208843872) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 135804653084887) (lf 3162383) (lf 9150539909450900865052)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119858310889516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288703019) (lf 101164196724744) (lf 3288703019) (lf 3288703019)) (lf 1117015867454570708) (lf 3178785)) (node (node (lf 12013723795) (lf 119858981978166) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 127555697999884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15772442787) (lf 3440993)) (node (node (lf 981886983818403986) (lf 9371981919621785370682) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15369674957) (lf 118759605141536) (lf 15369674957) (lf 15369674957)) (lf 132507192090855) (lf 14630469643)) (node (node (lf 12148121765) (lf 8265123241897275113548) (lf 12148121765) (lf 12148121765)) (node (lf 6510223377) (lf 999907981276201030) (lf 6510223377) (lf 6510223377)) (lf 16712130745) (lf 9371900836136794882072))) (node (node (node (lf 11074084997) (lf 102266661453876) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 972870987127537672) (lf 4228259887) (lf 4228259887)) (lf 120410617757850) (lf 3195179)) (node (node (lf 30238247673875) (lf 8855401025763917086774) (lf 30238247673875) (lf 30238247673875)) (node (lf 136901614297241) (lf 104465953177620) (lf 136901614297241) (lf 136901614297241)) (lf 131407277777123) (lf 3285391)) (node (node (lf 1564833) (lf 125358553464916) (lf 1564833) (lf 1564833)) (node (lf 126458200121538) (lf 972874287541518372) (lf 126458200121538) (lf 126458200121538)) (lf 16175194321) (lf 8043483061248158040088)) (node (node (lf 10847144912193109417990) (lf 8634103163766457532500) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14295916739) (lf 972886383914434622) (lf 14295916739) (lf 14295916739)) (lf 140204310388959) (lf 94568469331996))) (node (node (node (lf 352267) (lf 8043699249423435006004) (lf 352267) (lf 352267)) (node (lf 16107577516) (lf 1044949471886704648) (lf 16107577516) (lf 16107577516)) (lf 17114587355) (lf 3227975)) (node (node (lf 1253401) (lf 9150666024534118629430) (lf 1253401) (lf 1253401)) (node (lf 102816283967642) (lf 6272631657866327261206) (lf 102816283967642) (lf 102816283967642)) (lf 136904835916005) (lf 3408249)) (node (node (lf 15100813469) (lf 126458467762266) (lf 15100813469) (lf 15100813469)) (node (lf 128656552321218) (lf 891813892429758502) (lf 128656552321218) (lf 128656552321218)) (lf 1859763) (lf 8855247886883911794712)) (node (node (lf 15637733513) (lf 9372062999808240975958) (lf 15637733513) (lf 15637733513)) (node (lf 52232641470487) (lf 127557845958726) (lf 52232641470487) (lf 52232641470487)) (lf 3514795) (lf 119857237147676))) (node (node (node (lf 9961593105863934033926) (lf 8412697181293080428596) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 3557187621) (lf 118756651204620) (lf 3557187621) (lf 3557187621)) (lf 1013431976446263456) (lf 3424597)) (node (node (lf 972865490711134344) (lf 8486421110491804434490) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 17114325175) (lf 127557845565462) (lf 17114325175) (lf 17114325175)) (lf 131407411765419) (lf 10200743943)) (node (node (lf 12013887651) (lf 128658296356966) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 127557845729322) (lf 5436465223) (lf 5436465223)) (lf 16712130775) (lf 126454038577176)) (node (node (lf 1044936280432214152) (lf 9372063005305799114848) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 135804250415255) (lf 3293455) (lf 9150548916650155622428)))) (node (node (node (node (lf 1335443) (lf 128654404042796) (lf 1335443) (lf 1335443)) (node (lf 3288703013) (lf 972859992011096072) (lf 3288703013) (lf 3288703013)) (lf 1117015867454570648) (lf 3326241)) (node (node (lf 945853788618670227) (lf 128655075131446) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105015642742935) (lf 101165136265236) (lf 105015642742935) (lf 105015642742935)) (lf 195719848542244) (lf 3391845)) (node (node (lf 2214830107) (lf 117661435084876) (lf 2214830107) (lf 2214830107)) (node (lf 125358554316994) (lf 972881983854592032) (lf 125358554316994) (lf 125358554316994)) (lf 139654084813034) (lf 15301640203)) (node (node (lf 15369412773) (lf 9371999943915899535436) (lf 15369412773) (lf 15369412773)) (node (lf 15034097868) (lf 118760813297738) (lf 15034097868) (lf 15034097868)) (lf 136904835801273) (lf 9371909843336049639448))) (node (node (node (lf 1351813) (lf 116560312827956) (lf 1351813) (lf 1351813)) (node (lf 7449468971) (lf 891813890416492552) (lf 7449468971) (lf 7449468971)) (lf 69825498701915) (lf 3244337)) (node (node (lf 10256777044238889312262) (lf 8486511180285328752694) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16711622809) (lf 122058139484180) (lf 16711622809) (lf 16711622809)) (lf 131407277777063) (lf 3408241)) (node (node (lf 1826971) (lf 136353669906516) (lf 1826971) (lf 1826971)) (node (lf 22012362822) (lf 127555698196516) (lf 22012362822) (lf 22012362822)) (lf 132506789224625) (lf 8633778871607937433624)) (node (node (lf 15503646887) (lf 9371999948313946046548) (lf 15503646887) (lf 15503646887)) (node (lf 14430134419) (lf 972891881472655422) (lf 14430134419) (lf 14430134419)) (lf 2089201) (lf 8412526031313100505116))) (node (node (node (lf 80999653353768227677749252) (lf 8265096207105371308084) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959873587) (lf 1071984263790706696) (lf 3959873587) (lf 3959873587)) (lf 53332689952801) (lf 3195211)) (node (node (lf 18143619751945) (lf 117660227125306) (lf 18143619751945) (lf 18143619751945)) (node (lf 434221) (lf 828753600967917590) (lf 434221) (lf 434221)) (lf 16175145189) (lf 3506553)) (node (node (lf 2617548835) (lf 139652607492186) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 999900283486847014) (lf 1679437) (lf 1679437)) (lf 8523817079) (lf 7896026202248525037592)) (node (node (lf 12416491657) (lf 8855491117547673960538) (lf 12416491657) (lf 12416491657)) (node (lf 12618104422856248672326) (lf 1044949476315889738) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3211529) (lf 128653330300956))) (node (node (node (lf 5435957261) (lf 8486529193584326639668) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 6051207673089068548108) (lf 101716973740197) (lf 101716973740197)) (lf 6778806339) (lf 3424599)) (node (node (lf 10404224881745549475850) (lf 9371864826031473524794) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1630403) (lf 118759605092378) (lf 1630403) (lf 1630403)) (lf 129207784521898) (lf 12080021511)) (node (node (lf 55528894275619) (lf 131957099724906) (lf 55528894275619) (lf 55528894275619)) (node (lf 6375989323) (lf 127555698294832) (lf 6375989323) (lf 6375989323)) (lf 17114783927) (lf 139648178307096)) (node (node (lf 90068884478223274941366282) (lf 9150666050922397696102) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 9076798002144061571222) (lf 3162391) (lf 9150611967044938924060)))) (node (node (node (node (lf 1089541) (lf 9371900847131911159852) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 1044919785072312328) (lf 95119232770189) (lf 95119232770189)) (lf 1558297154224275530) (lf 3260709)) (node (node (lf 46731190542357) (lf 8633995060882726027318) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 101165807435796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15369789605) (lf 3359079)) (node (node (lf 88521223397517) (lf 126457528238156) (lf 88521223397517) (lf 88521223397517)) (node (lf 125358554316932) (lf 972891879459389472) (lf 125358554316932) (lf 125358554316932)) (lf 62129856716849) (lf 16107044871)) (node (node (lf 125905692565637) (lf 8265105231896812109908) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728595) (lf 127557308973136) (lf 1728595) (lf 1728595)) (lf 1720444884563640414) (lf 8855446045267516456984))) (node (node (node (lf 581639) (lf 125356405981236) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 127555697967112) (lf 1450033) (lf 1450033)) (lf 69825364451415) (lf 3359031)) (node (node (lf 118207768879251) (lf 8634103147273783115830) (lf 118207768879251) (lf 118207768879251)) (node (lf 11584834533905444192282) (lf 127556100014100) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 131407143297191) (lf 3506545)) (node (node (lf 1318945) (lf 125358687682646) (lf 1318945) (lf 1318945)) (node (lf 99739700883462732043010058) (lf 972891879727824932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974931) (lf 6641602569237720039448)) (node (node (lf 12416508069) (lf 9150566962934502342742) (lf 12416508069) (lf 12416508069)) (node (lf 1744981) (lf 999917877283504190) (lf 1744981) (lf 1744981)) (lf 1974497) (lf 9371756723147742019612))) (node (node (node (lf 112710479093893) (lf 9150539922645040398388) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 738667307118788620) (lf 12148170899) (lf 12148170899)) (lf 123710025179345) (lf 3375437)) (node (node (lf 119307817394327) (lf 126456320278586) (lf 119307817394327) (lf 119307817394327)) (node (lf 1564735) (lf 936849887629803542) (lf 1564735) (lf 1564735)) (lf 1925227) (lf 3416479)) (node (node (lf 6644097059) (lf 131956428636256) (lf 6644097059) (lf 6644097059)) (node (lf 182524098199564) (lf 8781505954281794551846) (lf 182524098199564) (lf 182524098199564)) (lf 8523800679) (lf 102264782405656)) (node (node (lf 15637881009) (lf 9372063002007264231514) (lf 15637881009) (lf 15637881009)) (node (lf 122610110882003) (lf 1044957173300052048) (lf 122610110882003) (lf 122610110882003)) (lf 3178765) (lf 8043735265026314502172))) (node (node (node (lf 3288604689) (lf 102266795671606) (lf 3288604689) (lf 3288604689)) (node (lf 12148162724) (lf 1044923083875680268) (lf 12148162724) (lf 12148162724)) (lf 15504023779) (lf 3440987)) (node (node (lf 14698127515) (lf 8412679170193105797178) (lf 14698127515) (lf 14698127515)) (node (lf 13624729795) (lf 828753601639006240) (lf 13624729795) (lf 13624729795)) (lf 62129856929871) (lf 12482723847)) (node (node (lf 10773348923200854310916) (lf 139654083887216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449862223) (lf 8781505959779352690736) (lf 7449862223) (lf 7449862223)) (lf 9372063017957162926262) (lf 8855355973274968883224)) (node (node (lf 129205167022243) (lf 9372063014101892137072) (lf 129205167022243) (lf 129205167022243)) (lf 123709622509781) (lf 3293463) (lf 7822230229749414133804))))))
set_option maxRecDepth 524288 in
private def p26448 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17f40594cd98d960c6266bc6990cfe107a66ac3a3083d18860ab8c750c4206a2669c25904f1334617b83ed0655333e0388021008918c615e80f683ef05640fb863102fd333628c8517090e13da324c5cd0c91332e0a380590c2317843084cc98d960c72663c48109ed33162fa85e2992f325c0a34caf85ee0f941954cad85ee0c62651c01b063531ee2f38c7a992713dc240848f03451b7610880210db9323660b81a280cb00d4032402f805e0122644c22b192607da33cc6790a8917662ec804498cf0bdc18d4bf386d201a2371c4a10dbf0bdc18e46dd83ee32b402246db8226035c0118ca28da731cc02246cb85fa0bec2a946318c3a18c2014c0750052086436346c987da0cc2150c46d07390a6614c854b05411b1e0258c888d8b00f463341af807a06ba1fac3f507ed1b06117824a8d7b08e4657405b8096016a359c2331919011601c804481ef013407b41a9807a06a20fbc04f03ed03e602680f880af012c02b434180a20d02193c03f064d06b601e81ac836300f40d840b9807602e205ac03b016902de01d80b6867f014419f434380a20d0a02cc04b00b11ac61c4835a8d5f2fcc3ec46998da61b1233bc6d30ced1a4e36986988cc31b7c33045c58d96171230ec6cb0c3917d636585f48bcf1b6c2f346558db61952348c6930d211a0e34986828cf31a4c33c46738d2619ca333c6930ccd1aae35e86aa8d471af435146658d7a1992329c6bd0ca51a6e35e869a8c8f1b8c32346a58dc61a9234fc6e30d3d193632686b28d13193434446698c9a19a2343c6870d61171e35785c68d0b1abc34246158d5e18522e1c6dd0b85186e36e861a8a8b1b242a246498d8e1512323c6c10a890b7632382dc8b8f192416e400f8b8e003a2e2c5c5001d170e2e1800e994701e401c8ca298cb00f46324cc3811602ce01d80b299830bfc1954cbf8062303a651cca3008932f6246801c990b08bc03f82428c5f32143174cbb805a012265cc52b196f11a41ce4cb5876610ba325c6870c951976326865c9967021c06880b298c300c4024406f80de147c63041ab807a06aa658c2d30f8917b62f6806e8d4312a436186a0835f06bc0374c658466319232bc6dd0cad320e0378c83016932be0268cae8c530a243144caf81160a2464a405b8042016a656c5d90c6117c62f8806e995700e406a80b48bcf179c0374c6198c2092a633cc6703551b0e36f86c30a8932a617088d898eb00e463a4c8b85ee0caa63ac025008931c606a8079045a18a235dc0390d7518a601c8c710d0e18a40d4800b000631d2638c0390bba17fc64541af98e206ba173c59d05cd329e2fd8606994b058c11245e9857a01bc2f480f69947325c0a24ca18bb2178a64fc3a7086610820fac04f03e93276095812899370b4447046458dbe191262ec3a318b9173e2e786728cfb1b7c33e46d18da61b422f7c5ef00dd19b636f866c9933158421d85a28dc31b8c3708c528c5b1b6c31646258d96189264bc6130bb31b2c2ec4c95807601bc64180b8992718bc64282468bc31b742f04c8d809e00f40ad8c8d03ee188c36e862e98e331c43124c91807a3232647c02d00c917ae2f5806e8c9f1b2c3274c8d82b606aa31dc08b0c75322e022800101650926124806e9913015c1218c878bc2321636e86348c7718ec03745fb8d9617ea641c5fb18e31b2c2f5463b8bda306c05942498bde09242e4c5c90c7517de36d85f68d77011403786bb0ba918263578608983f307c121462198e21882640c6db0c41181636e860498ff058c1044c7d80de17a630286dd0bd131ee307814698f301fc63bc14500de1aec30745fd8bfa1abc3134c7581660114639c5f718e31b6c2ea4c6f8c2217ce36e85f297ff2ffc36686e30d8131b603f8c6298d717243144c698dca1a9e36f86a698cf18a403785c90bdd31960ad81a898c7090c0378c618c661aee36d85e68b9b173435d4bfb8aae2fea62fc6e50b41190e1c68c328ba31744321416d82d605b42a94c5d8786316e33985870b9f173c36b45d38ba61b8262cc14108b5315e061829e98ab15642c14c538aae168a31ec6df0c79174e2e986cd0b0d31462b2832507ad313e12c827a989b155c2c34c4b875610041e54c498ac6168a31fc6e30c7d0ad612d82b504f5311e22c866d0dbe1a32622c3a70841310e1d58403079531061588c3f84b609ea61ec0b105191b1636285448cdf1b4c33746038b9e180a33dc66b0c831b8c33d45cb8b9619041464c3b87ae19ac33ac6e30ce930e616582cd04ce080a61bc56907b302c41ec4c358b3e148437086e30d6930ce2c18c3188b230be36886d30d1d30b61d083c09857004400c8318985305940b182ce984f0b3c612c1630405308e17f834c98430bfc1aa4c1f8c421b6c3194c1d865a15e41954c1b8d5e17f260cc25b04f1305e0b281670aa50fd62bc832d07e930562cb80e90831304e2b68598982327bc2ba89c2981f039c02443fb87f615241fa4c0b85f2302a606c2f70659302e1b1834c831b06840c6801c981305a41004c078b0a125c602c6cf0d2f1b7c34b4c038aa2152409981350539300619e842497ff11d42a24bfd8aae132c27c8bfb8b0a16843668bf98dc61b825fbc55d0b0d2fd63ec82d511c52fce16d881897e30ebc1d8801c97df05a40dd4bed88660e9c20f4beb870a2f9a5f4c387071a26425f3c325066d) (q (ReplayFast.packedGroup 6 0x396e17c834e9cb307740f1853a9caf004c1014e55820a10b2729c1051ca310ac2a882ce9c9f0e2422c4e4d85a21c02725c2d70de939260828e2a9c8f098414d4e4599ee2fb2721c54f098d39062938d7b0b1138fe2a8829e9c7b096c1654e3b8aea0ecc22583f29c73112c6aa4e3785a21d1a71ac8d505aa1f2a719c2d50f9938c61d083da9c5f15942ad856113f137be5298def179d17f62fe80b69c5b055c11c81a89c570eb42154e298aa61b2c713c48b0039385e2ab8e169c4b12d41964e2382d2080a710c48d068e13ca6bbc0231aed05860b081ba9c3f07f41114e1d8c36188a032c21d00c9372e2ac84731b9616123f0c4a70fc1386e08f80669c330e8c1e04e178ba6167a70ac11d028d332e0138cca9c2735f42c14e1198d606aa701c1df1c05383e03f8c828c2301cc30841458c2a0512706c5891c170e8c2e74c9780f2008c64b4e09872e16fc1cc4e0787a602d2702c5d7008937e610c8157045a38142f1861d0c4a05ec6fc81a89c0b086402b4e0383a2128a700c3bf063137fe08d807300b1332e08d8cca998b009c0398cc49bfb35ec2904c71851231c264bc0d5192e0112344c6d50b11180622086890c0137ee23383969bf309b414182b89bef055c0d44df58a0612a26f9ca0f15620cd45594df18aa2152c1fe45cf8b9e0f02000c07b045a179c64185d5000201126f7c33517b932461198c908dc31b846264247848e18d630d86349bdb0b7c6f5c1051b9937a658683351615057e2c186d50ca60cda0aec15f02ba191a6f3c5830c8e1b326f2c47f094518a62a6854707f1132611c8628898b13242a384c49bc7176402c4cc5823633126f0c5891bbf173c6164ddd88ea286e6e58588941b155c2cf4a0b88e21252502c34909e5280e17a833e822b280c5068a01022a282a501ca03140a046450d4a038236044c5014cc580b233140554ddb88e612525f2c33514a92946528833517992b8e0688a14952f2b8c06a80d7152d2b8e54f80d3159102e60d885fd01712ade51e8ae301a62ada5b3cb6717a2129c5f24dd9971e129c5d54dd7820a048a54ec0d501ae2a7254cc0d501ae2a626eac47f098d19e62b2867918a11a2e1d08c5108b219d43454dd3814a3582278c4ef09e213026e8c54d0aa205ca6e7c0930245373613082ca8fc308ec0d547b786ce196e17c834c8c5708c403a85ea8a130d0428486870cb5139604580b8860f0c1c2a9415b894e0144272815b0d8a06ac359862b0482193428447858d561a023a5c74b0f0a1ccc05287e08f0b027405387848e971d2c3db809f10b1372e3678dc98d2e12526e3c3ab0afa154a6e2c3af0635370e23a8494854f0a9c6274dc1876610a46a883fc9b7f150424c4dbd8cce1a726a5c4a3006e352a6ddc57d07e5353e27e84751a9e139a6dcc25f04fd36de21b841e9b6b13ec23c84e69b67018c1124db18812351a6d7c03500d536b611f85229b571a4c35c4da9831e0a026d3c3870a4136965fc85a08a8b151433983c09b470b845fd4da1867a139a6cfc33d083d36761d183c2987b15a461e44ed867a13b26cdc3ad085d12be25785528ba315746cd45cb8b961b9a146c5d10519366e14686d98b0e17462e886d89b331a643734d9798e602ca6cac03500d1364e0b781710aa536460458c8282f7055c0bd4d8f8abe16826c6c21b1b17058c10046e18dc21b326c4c49b1b0f30142c24d858766347a6c1c3ff1a55360623a84989aff2fbc0f44d7d8a4635ee2e686d49af300841ac805881ef022c07b45d98bb2178a6bbc07b008935d6043808b14b5320e01d8c829ae703dc65380b49ae300dc00e4d6f891235b62bd85528c5f08ac121862f03e9321e64382468497147c1254d6b858a08026b4c4e91acf0b7c0f882c89acb0ffc18c458d80c604a22c5c2b70b1616345d24d6388e6125a6b0c3a10785356e1d08d5a9abf10ec64c845b1abb1a443754d5b99320f0c33786e69ab3063c13c4d57856209ea6aac3b30855354e27e85a09aa30bfc1964d4f892a0c7e34986a8862f0c5c00a831e9a9b00d41b38d4b85f20c626a4c43708b5351e1d683ca9a8b0d2465e4d438cda1a5c24a8541078135061d08d3f8cda0f0269ec46b024534ee0ce827e9a73067469bc25b04fd34d60318d33820a049a696c55709020d242148d2d09e534c627c859e9a5f15f41fe46a58d4a13aa696c4f90862167a695c3ab079534a60fe82ce89d713f42754d27890213ca692c34908511a96352865e9a4719b421d8d218d1a116268fc10508553476242801c884710dc2114d1b8d9e161a68cc18f04fd345e2428483003934561c084589a270eb42144d1180a2013c2754d0f832e09e2686c1fd09e9342e24084a29a1307f41644d0784b60b22682c051009633ea681c051009e33ca680c4ed19ff160c67ec6d10d5133ee1c4835c8b6316c41654cf9993e33de33f8cf58da2161a679c47509d933c61d1842499df15d42d94611828a184402b4ced806a019a675c2f906a933a62fb85de99cf046c02b4ce5890e13ca671c02d00cd33861d9842899bf015c30881468dbb01ec119815b0db932f61d9844508513226106815919112f5603181248a6714cc1ce4bc7891e32f25e2cbc706e20dec5e24bc797aa0dbc5e344bd897212f42a94cdd894a0cc266dc4910aa50c0618183010aa517a602782350bd13196144808718ca) (ReplayFast.packedGroup 6 0x3d9c0bc8f6098430e1422c41798b6e3d8c5ff8f6705b23bdc7b985bf1ce630840bc4e738aae3d22610c47518420cec7a48e731e9a10dc7af84f91e12161436b84d30d2213145d48bd108b2072c5f24f0985ae2052603cecf03f23c5a0bcc47512c620442ab8179180d3bde23a8bff0b7e0cec79885091e121f443ee87cf1ce610dc3ea8f5f09f2134c77b4f6397fe0b647b38f751ee63d8c7994f7597fe0c3c3e94f738a123c5a7b8c2611b8d3c2e1b38f0a9edf153c1644f6d890a061c2514f6b8af2154a6e4c4751b913da62bd8e289ecf2ffc1d6810b08553cb601b8ed49d6310dc33f86e70846314e7588c5298d314147968c691b1d207e16b881e9ecb09842b885529ec70c2c1aa4f6185f20d4a618cc3118993d7e2738c691419361e6c38dc29ce739cc7964f5d9e5a31a47a94f5b874226fa7accf231e630b647984f239e461eca7abc4d309813d5605283c297ff2ffc6754f538a0a157c2cf4f27836e3c9a7a8c2d710353d3e16b88109e9b0b5c4074f4b90923d2616b881c9e3311d478c4f17849a36ca3a9c09f0ea51a7678b869c9e8f10ec2cf4f43864a3d0c2c34f458d3e1b327a1c6d50d4612a27a0c4730ab2301a72bc2530ace191a68ec4a3062634725ffcbff1cad3c963398c2c9caf395c7a08f250f653d06082842b0aa20b2c1b3812f02493cfe1308f3d8af60a7a213c4270aa53cee2dd8f3990360b5c4234bff9e4a2ffc79881050856154479bc2cb1e6b04bc0914f3385ae204a78dcf1b10913cc616b87ae9b7b0d7c6de84989e5f00cc0354e5797fe395c7298f250f660b5c72987ae860f0c1418344cd899a3c4c26281bd0a753cb623c850509cd3ca616b880a9e4f15ec7234e579e4a2ffc72b8f291e4d3cae16b88169e530b5c69987ae9e4f34cc3d94f2597fe0b64791c2db0ff93c8601980669e3f09341114f1d849a3c1a78dc50510813c6624a8c0518993c5e33983c69ceb350c73a4f1599c608a25ffcbff1cb53c4e23f84cd09453c461dd810d08553c3e02982289d370bfc1a74bff97fe394c74d4f078326088a74dc5bf1d353a761d1894c9d3716ec78385b71cce0cec74d8e7706763a6c16c8e9d0fb633dc3e74f0d859e04d41644f0b849a0892784c3650a720892783cbff02163942782c06104493c0e64d88429e0315d42a94eff8af2132a767c2f91d9d3bf621f841e9df72fc41e54ef985f20072284c50919d53bde126853a9cd339a43e94ef182720b2a284c3ad085603fc28483ad08563bc47304509875a10ac77885089deb1aa43498dc29de70e3422e4ef1868a04340fc8eef86220072776c5810b813bae00b82089a4319f46904ee9906e3b9e16888d49dcb0b4446d4ee385a22392770c2d111b13b7e2da89369dbb0b7c1454edb84a609d262ec0a518b93b662e785889daf116c09f858c9dab09341144e8387463a0a769c5cf0b093b4629e85829d073a0c1e04ec985d63b22767c01d0202049a766c6830dd6167a765c57907e5379e23c85591bcd3b262bb85b29d8f15cc23f84ca9d8b19cc34e4ec38ae6132a0b8c17102c6128a760c01b06a933fe2ac8cff1b693afe75b88469cfb3a9c73e86e69d7311fc75c4ebd8a062fea75dc54307853ae626884c09d6f0b643ed4e9f9d3e211275ac6cf0b113ace74e88489d630b7c07a82ca9d5f03d416f869904a20b2a756c6a71d571adc2904ea98b2e2882753c55f0a06167a752c17509353a8e72f88429d4325dc281896e9d3f0b643ec4e9d85b21f724f1c4fd0a0a278a4cec4370876267239ec0a7014a1cf243dc4fd0a0a21ea74dc83b106e20f4423884919ef0e8c6db855719ed3a6600e82691d2f0edc2a9467b874636dc33d83c09d2b0edc0648d2e9d27350c3674e91814e02943954e8f806e0c725ffcbff19d53a3621b86e09d170b643e04bff9d162ffa62dcc5b078d3a2e03180ff024d3a260318126985f30bc2c44e7f864a12a25ffce7f17fd3a1e27e8e169d0b10ec22d4bff97fe39845ff85089d0719cc36b8c4c9abf2fe473d4d0189a2128a5ffc42b077615441cf8d5505960b7c6808bff0b7e16e42de8e5f05b21f743ed87d91ab713f45fd4bff83f207c46ad8bff05b21f5c19d87d105be1f743ec87cd193231a42754bff868a16d417582d90fb61f5c3e687c1003a156c12983130b0e2ffc3e94d5b85be16dc2dd82d90fb61f443ee87cd0ba7155c2e98c989a0310ac2a882cb05be07e41dd8d55068a07c419d8d5f1a02356c2de88431092211427584fd0d561ba42d085570ac221a26adc3451a020b7c6ad4e818d561ba42d04d01867616d4421801d062620fc423883908ea156c6804d5f8856154416582df1aaa16fc2db8d5b9cce212441e87b31072356c08e8d5e9cff042c7354e7d8da2313273dc5031b1d39e641e8e7785b21f42398c0a5014e1cc273ac6cf189939ce67e8c549ce30c7c24b4e6f8aae301a736c193094539ae73085089cd305043b64e67906e0b643e54e658a2e1312731c1690411240e16889029cc30b6416887c49cbf0b643eb482d8aae157441645098f660b54417422b86f214220adc22b02b5337e0398cde8d8f01d43634ccb80e6332a6fac55f1be918ae025862a8497020c1254e318ab638c20bdc02502f535ce0458d7299cf009c67346c180fe1b026ffc0271bfd32ce01d8cb280b701c402d4e579cae01a272ec4d30659))) (q (q (ReplayFast.packedGroup 6 0x285c06b8acaa11f03440698a22978b0ddc5e2508d860a0d32845c29f02720a6a296c4810a59422607d8123025a025a843c481210b13dc0b1906897cb2f9440d5083911e10dc4484de99bd22882840cb83174616745d3507f8776040c7adc34f085d26a68078f5b135141f607f842aa0f7040479b428d8aae0a34626507985a6239a83bd06504f541d62bd8d730aa541ce08f80eea0e30bdc832506f91ce07cc4bd4be585a623925efc29f0122154a5e8cbd117ca2f7a836c57d1d2d41ae251854f04f141a610084f6a0cf128c2a7827ea0cb097412f801ca0bf0c3482a4d7384c6417a5f9c03517e50af615e8d72a0c702fc076452d8a5a13d2830cbe3178216745f0505f84ca007282ecb8f173a0cd451e4001807a00020b8c1710411416e47282e1113541661c2845c933b10ec4df4799933a1e624d2c4331349415e47382d1109141566dc827f04ba007278dcf1b1085414e07f814d0245414607d814d0241413e2be83b704ca154a826c3a7087e3142825c14d025141262188e1698af15f462b490f80c60daa47bc90f11ee2f9c482504782a211ba820d041189a1b3c3368e19111e368c46c49a7930225d449c89571c1631524cfc38717cd1e664cf843f134d1e463c88799087e1e4a3cec79d0f2f10cc3cb50458afe154a821c8d505c2222a820c88b1b46235281fc0ff085d34be0658d2e9223255421b896091ef23dc1c38910a07b236421f88d6a07315c481c50118aae404281dc3cb01d204a281cc265053540d60988122970b0b845c2452d890239b42408193044614b481a5037877610aa224c44901960ff24e3c559138d40d625184d10a3140c641282e1105d39460fe9031020a3944819c13d059940c6819903090a70e14429503383fa018c0c98226a06307f4817c4810cb613da816c4fd1869406e80d8d52a05715e426143f387f204ec1f95029912e1dc40588942a04f04cc0915025820a10ba199c3331801408e0d9829ea0430bdc19743d9887e0f6280fcf950b0540760588ae0a037359c7ed501987460e8449d43d9874e0f6280bc465024539fe27d8e7ea02b11146c24eab8d2e3aaa809c14f024540462b085631161403e1d183a71345084e27d8212987303f461c500d8a0231b2805c3a30a89402627e838d1869401e2a683af1ec5389e2448e269b6f122c6db5005820a0b2a801c43f18a519a62bc8e288c2f19a430b5001874e314c6264fff8746314e36786cd0cfa2fe462984209ffb1a2424b4ffb845e020c6314ff9889a36127fbc185032a007240fc81f10c11a6612985630d313fd61da8d6e9fe705d46c04ff197ee3fbe6e486ce9fdb13e42188cee8d131a6c3444e939d26160a738c19504fd084e73882130d6d3bd677a8fda9fd710c427c85b28493020c28f823104913fa6602825b1fc13e163678f84980b160c6028d8086670ccc6c04fe78ad23f226d2cda50d693f962f686850881261e21f89869e9f017c09449e59e9e20f24f1c9e313ca27b27f1c2530ad21a627f0c17504fd3f7e2dd89529ce311d4291820f042e39c47ed4fd99fb221124dec437087626f27eec2a904f5084e34b86a71fb6084c6c04791886e10ec3c84cf5886e33d261cc123025e30e2740ce811fb711d42744fd985ae20627ebccf10f0b1e142734d9b820a366a7eacf33107d3f4e7a6883a9e573cac4214fd1820a3cda7e7c43308b50cce320869486030c041994fcd870e0d6a7e5c5651f930e842a24db5867636d267cc55b19f13f1e04880cc9f8b0ed47804fc3876a154a7e0c4fd1af93efe1d18d3e9f7b096c6838fbb826a0b3a691cd2318593ee601a8126986f0e9c2198c368a4b0e242924fb7855a16627dac0e902451a7e34f86b493cb13ec4f24fb389fa158c2cf4fb1886236126bdcf671af631526dbc1b5098d348621b8d211b6d3ebe1d18385067a0f041ad86650ce13eb603481269f570e8c6004f7787123dda7d4c01300360c627d3c03103d135b623f8d6c82b72e5c5d3837902b53e962258d849f473ca441b4fa18a0a13a27cfc43718693e762178f9b9a9a049a7cccbdd164a115c5f04f979f120b220adcba7171a2d545ba8b6b02b62e5a7cac5570aba15644644f939b2a049a7bcc33d070a3de27c8c25b1f1f065c13f487388f213ec27448298aba156c414486b8a2e1302431c86310e610cc4354863887610dc4314dfd870e37f27c6cf8905953e2e1d58f00977f03f47914b17962e2edc22b8bbe9f13099c134801c9f0f226444b8db511293e162c38f838aba156c4464f81867a3de27bfc55b0aba229a637c0ab18de051a7bec4fd14193dee13384850aa53de62198d2117d918ee01d863a9ad311e42828d691b1d3dde27e85209eeb133c2cc4cf5887624ea35cccf50d713dce21f8a0c9afb35f46264f678a0614827b1c32b098d3d7e21d8e169dfb0e9c77e4f51880e304e26a8c129e6303d4791c26105d60b2a78bc1f11e17098417582c89def13642cc4eb788763162603c3251be919de1eb86770cfd10d60a184350462318a5ffcbff1ece3d825ffc1791086301c5ff81791e55301e75181798b763d9c7b08179108e3adc77b8bff80c62ffc1888c069def05e47a84ecf8af6122c2a94eb782f23ada760c43f086e270a284c579082d05e67b38f611ece3b045ff81790a123c2a0bccbff02f20c441b38ece9ce7080c16741799e46) (ReplayFast.packedGroup 6 0x78c07847e78fce02943de486990d202943ca479d8f4a029443e47918f221e743d1406f810601ba887c32d07f9443624384f4a217121c28884f4a21308fc24b510787ca3302882c1f9059d440e28884c09947004c6515101870e149a820d041003943fe1a48e54a1fb15cc28884c2a1f735cc7b4508d8766423266fc3370ca23862582c07d00f22c12014c22f00510fe61d5857d01860fe2506c437141930ce2ad8433186502b61df811b08aa009c0564c6f810e31ba056ccdf00e6051c30985f505ae02b2016c02d00d130ee61683a1187543e627e84e8884f109c1675091890e424287bc2a519a543d6281855f186943ce2878ce4a1e325d446f82e1112943be26b8d0a8d731ae429346398c2a18e205ac08b01692b065618335158143b617e831aa1d7145c26150e99b260802870c01121c1439e09f8a0ea1cb00dc00e830d2191438e24f90c880df08c4037462f82b2083431750e180320c6a86fc01b003209ac36550dd88fe133c25150db825a048a86cc0cd0022012286bc43b0ece05043e650d592c61ddc0a087dca1a70dfc1b984589a0311fc680450d86fe1432868c03b007a0a3a867ccbb03c943361a4842e9ba719b46e950cb847e149a864c037034541ae159819720d5431e2a784a2a18b122419484c69b3336642d150c38a06368a860c3871b5714846d584949fbb09647ee50bf890e130a7fdc3711ff542f635186e8a1770e1c7b350b98902340285bc34b085142d61718c9181060dc4631449788ea1a6c3558c91092d3ab675684e6a16700dc77c50b188963382857cddf18993e367c6808d003942962538b90a13b1a5c336849b078b09cc1e2509b811203e2849c4ef0a2d41ce24084f48ca319b4328506d96aa0a245c15051890e34322e5c5610b9632622d8c54b0a9204142d88d1e9fb70aac14c41a7834e12aa7cec33b09e53e6e20b83ca9dab10dc7ff4df981a603445124d918a9e151c14f4ce79452129c51b46d984a61b641474c919fb605d40f8822298fb34340fe8f6e98cb14c4114424b8462092a624c0d1211d2f162188bc4972f01cc6734aa380e237e2313c6270bb6011400181aa8c6301346c845e988120f2a103cab51476034c5704171886e3122048c4d7012202ee0cb9066812305c4048806303263b52048c5bf02e20c3c05d81710626135c7b6830b012211fc24f82070a9e153400e80fb018a025a15ec0c9065a0fe2103c1bb2139024626b8f6d02e20c4c84d80bb0616007404883bb020610bc1a4820702e2135c7b68313061600741dd8103085e0d241b18d4d142e021408885e90c6242b466082bc8c63113450b45e989ae128c042832d057a04f4062851b154614ea15ec41905720bc45cd8af716d62a345c68b8306de0134318823500ee00fc63e41bd81920a7a048d09b09ae3db47cd820718ca128c0b8831301760c2c00e80850832044404884a5057a114c85682b905e22bdc5b58ba3170618c4303862519222d540de81c119d62dd451d8b97007201ec2f442bd876e15e415e808f0aa50af61db83cd07ee04f4098802f0aa635cc50882b915ee2dac57082bd1705024626b8f6d02e20c4c185801d20a23e74048808f018a41127cec1710616135c7b68c6509460c4c05d801d08323e746b980970a923cd4831c29d037e0a8a828c4d71eda05c418980bb0616007420c90411f3b135c0794f9b98ca135c251909b1f36421a632c4d71eda05c4189830b01f60072551c1d1214903ce15c8ba4817705c418781710626135c7b6830b01e615342a78aa3003a040c05d8096970b02f414f4aa39e723d2c62686cf0cda056e84982d7154503ce0b8831309ae3db4185801d01e60eec0818f9c81e705c418984d71eda0c2c00e84a3213642bc1038b85081e33ac63282ab017a42b4079832f0382074c28d815a98cb114c042811105e24144093812306d2319406e80db14762e0c5b58ba3172e2bdc5cd803900fa17a61bb85e898cb0bc4067906301e62e0c5b58ae1156a07046328b54a0c7075c1958deea0a3023482880f1023e412a828c1d720e6412a5c2c1710626135c7b6830b003a128c84d8b85208335cc8364b85803a2e141b49050970b42c40a682f1017e0edc8318dcf01e2074c2a983e70a7613e47a59041170942c60e8904b06d214ec27c8f4b20823b8a857c171061e05c484d84d71eda12042518313210e35348288ef8a13705c426b8f6d06160c4c760417189ae3db484d8193049a3c7425182290906120401a8ec102e142b62bd81b71ec542ae6078128a15312140c381b304c605ca853c1c50545429614c81bd0946428e2a78547053942860d98172a13f01a464e8faca13b0ae402481ea8c0b04c409045d78c0a175a84dcd952133327409350978852425609b842ea0f715ec263505f861a3b067c48ec09f870c5482f4ec1a0f600724eac4850316128a4cecec1133a275260acc1501ba0fea717c01d02023e32571c26118ad2a5e2be8fc2938f38bc4e3485790ae386443641a1834241da507ca9714422b8c50750939016386440750918a1e13d274bc5791d2d40de6048a9a9dc73b8c4234b859222226c5c288e4a05704dc09e82ca950f40ac5b48a87042a2cba815d02b041a0864542502b950208445954aa3906e386441d4a9b898a40ac6604a17820640da508ca171546284406a8a9aa11f021c05a4a17a11e)) (q (ReplayFast.packedGroup 6 0x39ec85e84aa98e307fc0b942a98552334a62bcd5f0d292b660ba8f40959f095c3614a75889629ce1d98d2494e3027405287ca8f5f32c43d7485b85b620423c3c05304222b3c10c8ad88ea7005c00d8fa91a3a0c723a6c7530f0e027c053874c8f0f1e1c04e885a806700cc0934a6f8366315a536c1fd1e1929ae0ce905494d343540a98b0e94cf41942a947b789ee1edc11349ef933a27ba532c3871c81111e223907c94c7006c1004a6185620a0252fc1fd044d29761c4852094b70eac1d790ac94b343cc8488c2309e12806287905093bb122419484c08a7f14fc1e149d3831e43da0cdc19b1a6d215646c82d50f9d1f962288d2e8f771f9404f80a50f751f963f2809d10b91f7e3da87df013a21523dac09f014a1ed24e6cadf1566034c51c47e388662732364c9d3137a277235ec5490aa20a72359c3871af51976243848109b9193e2398daa8c9b349c87684f28c6316dc048461589f61482295c2610bb50f3e30a854b079e14ac626860d0a92152c1e785db1295189e21f90008c1b0e9c80143cf8af20f3c49e45f189fa369a1e7c3cf11b5138e1a584f2879f17c429585790ae60b8431083cf09c61b8421f862705a221b2271c2e10f221b821e7c5f10a560b84370860d086238ac07a852b0be20b8412b8555094a31342e88bfb0d9e1b341e786450d8618fc16982bf0516138c359460d8aaa183468d46278a96355a310c2e104ae02c414646158af224f2306c66d0af2182649e8c2d125917c62bd88908bcf409c07645dba056347a295c57312c5142e0fe84f689cb0d2427b44c9861200721bdc1931a010cfe1b885e6864f1d543bb82e10ebd00a608d8028800b0dc403b8359083a03e430686090cba179419f800500b106c601a8ef883530d9c6ca4149816631cc63a40d586c60e6205cc2f71c490036277820880170a240d440098b5e154a003c2cb041100060d8800114da035405c8a69001629845378a73181a322c65784a5096a0f341f68a7114ea2964004800d0476001c3188a67026a296a06ac07d036102e60008a6d066a06c2000c00114e500261bd80d514d1000600084e5140100060048a67025e04e409a8a5d14b235d40008a690172306c65583cd191502e6539800914ce04f4538850b026a04bc52e8079000229a406a8a5b009a002c530803d0bb631d452f80b90bd903561bf837714ea035453540b98016298411685f080030024533813514b601340978a5d00f204f4538813914b235d42858a73001629841bd83d31c0e000460d8a630bb631d4327400994e602e400440d585fe389205cc0d5017229640968a5d00f204cc52d804d027629c45398149029611541ce800b14c208e401e851d0a561b0453a87e30c65052606a80b914b204b452e80790266296c026813b14e2002c5308239007a183c30a85e70c4e0dec252832714d1035605c8a59025a297403c813314b6013409d8a710016298411c8a73007a00345378a750a560e7422a8cd114d20dec2f68615022e052205cca730172003453780d514ea32e452e40b980162984144823914e6132405c8a5d00f231c4310864c8c9f075452f44c98bfe31ac0058a61051229cc2648e2d00f6193652f85f183aa298a285c12f0272297406a8a588887364c1044379890e13bc261432786ee354453541b1a0b6280205cc12d025629646618a5a801b29bc1bc8a730072003452e812d025604c40978a5914b629c4533800b14ca29840d881df0172142a006ca7314ca00340e68a60801b033c1bc8a7301aa2964532859719a229a403c80390272299c11e813314b601342f686850bde1a1c2f586250c9e04ec538859d0be2143426f800d079a110a006c00d064d110e5388a5b082e105422a8e2b088610746758a6a8be3129425386c914d1142e11e859d009a17c435e864d079a0f4c2858cdd14d10de6537837d06fe0de45348a71220e29aa0d8c51d03be298c28f8cb714d902e603d8a628017329c539400994c6077c532400780760a2400385eb192a189400581b0800f001c00480b8a26708bc2f34d718d9635c282dc4e514e5329e0e68a6489cb078c53240f789ca329c07b44af896612ba568c3ab221d29ee126911894ef42fc169882e9187230c4b690f11b962602461d05b21e2372c1f5c89305c223721f0c3eb07c2154a3d8c803100a0b8440e416182c207ba3d6d05b13011e3e5fb88c2842b224417088da8423084410a820d14f5084653b821115a11d0e39e878e8e7f032c2be83f68e531ca439f87b1014a1eb239fc09d013e1ffa394c7430e52029c39f44bf897e0cc220fc3a7083d42fe16b82d1100938de71b875e8fc70dfc2f347bf826a025a3dcc50f217d1d4e39a87e3014a1ee239ec73d0ea61efa0a2c1450bc944c66a58316a25f004c00d831ca25b0eac7b5512b836e07b2687c2591a1d44a61c4845c989f0a946274785832e3c4a317c0830c5d107e19e8785083d449e0e28220a24b152c2a784c0955f034c5574fb78ae23eda721c54b1c85440e2b984872205448e00d801904d544860f381e90556447e65d822889cf0e9c19e8fe30d52139a88ec55b1b0d3eee10e8fba9a9f0dac19d8d4ea23707f40338226a233063c1114ca18f420e243c0405b9942016a88bc4cb09b906b60ab81aca22b1a5c24d436586ca0e62006c00d0355444e1b48ceca223178402c487d81de) (ReplayFast.packedGroup 6 0x3d62827c481209d473e40782db0f9d343e1528d0e857b15f415e477b94762ad406b8b0e8e8b120c31440558e661dec02a8744a39b210416888de902b205416988dea397093470f51c985aa1f4a8e3c24d03fa36ca8e2c2db102933761d583fc90db0ecc66e429385260a7a04ec09d10d91ebe3d782db05aa20128e1c1331c790a4e12c829304f547061e591bf86222fc28dec54d079545fe130917f059512ee2a684bb07f93e9e01b8fa6a3771f4c16d8812a3730b4446b51b785b21ce28dac8e305a221128d6d1ad0fa52e161328b84a36709841658133054546c616f85d2a35f46bc46e51a9a35223728d7c2d3102546b616c883ea357259c6a9896ca3530b4441f4669876a19a28d3c3090fbd469602e831a8c5f18bc2904c6f81a231ba231c4631c910fd66aa83b319c2106409983fb07ea0ca46a845cb8162172a8d1d0ed079546860cd919f80c642628cec54b04fd43f687e8ce4a337076469b5199875619a2777c0971ddd0fa622583e8a32f0f242a9518f8ae614442d9419b87960ebc18d918f006a32720c4c063024e04040cd8d37031213228cac1051c92366c8198e5aa327050c6315191a1be0c6a8c7cfb90635463617b8e42a31704e41fe45158a2a16ca8c4cc6103d5179e0ed85e6a30f04cc86d4a5b8a9a296a8c2ccbf197604a279ac1351e69460e0ba9170a30304147914fc5891a3f128bfc133053945f612d82b11ab134365e38d0c9c7316ac68643e98aea0fa471c517b83e208fc6d945418a8212528bcc33b21e545de0318226a21317348848522a207440c6118cd2a2eb04f46924f6f83fa3dbc28551738aa240928b8c2b11831118e2318d46a2df13446a550b79d5642dc00e50ff9a6e096c08290ff006634a47d6516d978e154a8b5c4031a8d45a60cb8d0aa2cf144482851659aaa04cc6e051639ca6347c0fc8eaa829301ec0a4516183fa142c2a78f0c9bfb37f42c14e7f88f239fa8afc0f51f6945760ce8228a2b72e345aa84a7174d45660138610a2af451413f515588360d328a9c18f1a6d45462df8416959702c4565514f8ab213ec709514d80c608a2231c4631bad41b68368ae0a00b096c802514b940a153469251498aa23aac0ff82cea06707f4819514793ea2f0a8a2c5510795445e0e19116a28743a427b44ff89fe0e0c2905141813e35825ebcf7b1d312f265268bd7066a2f22436c7f10fd610fc3fa48659cc6088a431c86310ca21b2037c37300dd201e1688806a27f4234660513d9a56379418e463b809a18ea459c55b116529f603b808114f9416e17088e2952f2a5c8204eab87760ee400e4acd8a9a2b3229fc66d0a7d08362c286cf0d4e384c10684e89ac71a5c6b14c85a0b620d23dec2d505a21ef22eec5dd0b9232122ebceab0bae43ea89dc5b9082d44e624781fb09e92abe5578a34a26f07f411249e793c6279a453c10d0776025a2fec2890bfa002a43ac8b7064a229a432c875087e219267ecc5519fa21ca89acbff1a25443e26e8ba4a14b2eb48528b58a1fb3304265474f8f761ce4053874ea1f7008c03c80d7008927e60968b0c84972e9c59a8b9b171a092c5aa49f593ea27e2876c551075e0ec47fb827ea1c7152c2a784c28ca330b4328833690c307ec24790a08cf307ec0b9410f874e10cc33c4095821e04cc04a8019221d037606e815290bf0e2429347e99ae600742478dc68e87444c114473d8e7a1d0c3f4809d10c11f9e06480968c530cb431446e3806e1b8a3c1c7830f891f7e0c18191003918e603f82430c72052a3c1c7dd05c21f023a4c7df0f06029c3a447518ea21f9c04f809d10bd1d463c6873b014e1d42566c0971c4d2a965528df9159943160a087d8a17b24c42828932a15b120484dc4d91cd938e61d9844b1c7215d409983f6a0d707247318220a0b70b643e44e2d9c5a25721f4cdc107d204cc6aa43eb87d625b2801c54b0aa2110a800c093021d3f86201832a87af0e9c21f83d69f9f10ec61048b38aba155c4594f6ba02215a44684f51887e258a4efc99d13bd263e1c68387131d02f605e90fa99d7157c675400b8472002a7a3c5611e8d280e1ba8a029e0b0adc7a849dd8af2277253bc20b14ed3b461588da89d9f121c87e416782ce438a582c07b16090fe620183f89d8b15e48624eab8226426a3f0c5810fc1321e26c906a97bf09945ef424986e609224e3c55b1e850f662b083d88fc3155c4e344498afa1122300c2631d9d05e626f817883db1804847416182c207b231bccbb18863532125c1570fc2189431b8c8704962dd272ac03505f20d9c18d4c87866a28ec0f08ba485cf08f4173407589de309202bc075190e015a71fc5491c7d39067f0849a9c5b1dc40a087d6985f30bc62c468f98421a3434786970da2389676884949beb2ffc72a4d1d88e63472163c2c71e0a3e226efcd431d6936ae2b68de5037e375208bcc9f022e3f3a6d2cddf0b0d06e60dc81728d8709443614d7b84ae30f268ecd1d185935d6281855f194d357e1bd8f2a9a3b3b1424a49f7862e0c7401a836a93eb27d44fb850513f527d627e850313e927e64fc89ff09f627f268dc21900ea307a675c4790a0a12aa66ec44d20f9334e2888ce49987135c7364cb988e63a9c85e8df4996313f47558dc2995714642794ca79b4a148253cc5030c9d1e1e234839684231e1c1088a7898eb11fc7b54c738a06)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc46e98942801f003c2c0815f0572134c8a88ba4801f057c0218099001d028616b88028133160415c84d1061e0dec7ec82d710120e1c1cc8b9e801f057c41485810572010c2688ba5082e0c3c1bd800f106a3f646fe84fd0b723d2a021c00f02be1624366863f0daa173436786611062160415c84a502ba0b5c7c18fef1e6646a43b6893f112625a438b80b109fe010c0508253013230f4147823902ee018c09381330202469c5694177822224741c385270d8e0d748ca80d9867a2532021c0b10e2e162436b86030d9a18fc8f4826f187a1b6406c823902ae010c362415d9bba20fa04cc02b0c7e094c868847a801f057c6af815f10861624366863f0d9e1a5c2c082b9094a3e0c4bb902912ce1dc444b871d08ee094c147809904e602846df815d001d026612985d1047206942c486d70c061b542e686cf0c7a3b6c06c817502ee010402186c503ca0e0c865400f8b121b3431f8f8320521dc444b871d0e3617441478099001e08e4708447788ee1252418c15f1eb2057c1bd8ea30b120a4e36786971b8646b20afc15f052620c440b91eb054e29848d791f702ea157460248319882057a149ced102bf313c0af8293187247dc2ae815f052630e440b8d87184a46ba190c1971f850a4e0af809b11460a4c3be855d1b0e30948dd42939fe643da0afc29322a6274c0c7837b02be25641bd889317ee1b5c34886d50b9a259c38a871704160c844b4838d09fe1484293900d08b9057e0af8eb50d2e350c6e1893282bf20c41499153031e0dec68c91871342162436786d50dae1a5c329869106420e540af89590eda24744b49059070e14f654c833882bf370c24a892112ee14f40af4831a2a61d7c3c4837b23920a4c4e9818f1c66478c5fb86cf0daa1b5c35386911a0620c41908bf490631734105838d09fe4424293845d0a0201fc0a086f118c50a4e04d91531b06063c19089d306f60a4c44989690aba2fdc3668bf90b7220c2149c9d305261b3c2c18c4d0aba18be2dc889c8527350c49989350b7218ba04dc09b23be026c61c829313151f4639582db0e811df63e082db10050a4e04d8c3911460a4c7c18fe88753216c3e840a3901a0b6c3e6409b93a6454c7c1818f06f61df425285810b061b3c366866d2426104c90e9221127e1db444987170e2a35844b3892f11ba02c4051809b04ae0ea48c38ad4a4431df41bd89d322a6484c7c185830d9e1a5c6e18f83243f160c3678d43126548763be837b13a6454c9098f830b061b3c8e48d431c69484e2c09213082e4682909cf830b061b3c34b91c91b861e228f1c87f05aa1f023afc72b05aa1d7a719c7d105aa236a4cbce3311ad1df63be899723bf205c6278f830b061b3c33688f1235e065c7e191df05a6235461688d6a3bf202c616880c902f205c16988e0a0d704047fb4c2589a2478a4dbc80b05b61f2a149c25b0af606dc15282931c8d265e12d877d04fe30948ef498b9f2246ea478cf831b0d228e40b82db0fad1df60c79153064216e43be489f91a60b543e4478991c20b543eb477da2a6274c1bd877d0f1118be49c862f11151e2645985830d9a2fe444f88b30b061b3431f86cf0cda1e246a18c2d13891e264db878911451df64e988b322a6063c1bd8d19134216143668bf90efa227e6c3883112d11df6459897702be265c3be898b11e2188444f432189a6484a0afc54f0a96160c36a85cd0d9e19846d3838702be0d8427c832100a6132c8359124a35715e42a791ab20c9486e1048226a43308248bb5217831e4856184831120a9484e126911f10c9484618491fea087410c49c520f9ce23322906c185032a3bea8d5c32909953fce12c857b054a06dc14f80c91fea3fda47dcff314c11e2647d8788a2c7065414049a18612268283bc25b1992065469b43b586520ed26bdc32923f5268618890648c5f15742c186d50b9a1b3c3538c0508ea356c27e8fc121f20b8431748fb91f626841708d7a90630fac8d54807856241da3ffc8070ffe0b4c418480785ae201a784cf09108135fe0da8d7e9a67375c699813f00ba116c2189162a393472446e4d61927e358449745c3987246ba23dc099075318fc0588c3d051e055c11c81ab0c46170c23d83a90c8d482e06683b1079535fe0fc817299c7338c6bf520982821172903c84105b21f52902c5490a9a21aa901c2d111b9480620e85d69e5b0174796410b82164804216855120554806085842e90cb21940f448ab8ab222aa6cfc3a31b3d41be8e287d4914f09a4453480184b635a21fdc3b31aaa10a40998e9b07f51fee40082d305a21fea40ed06f103947fe140819520ed0ed61da83f2a3fb09fc8fdc55107e547e683c881ca3ef21fc1698802a17f30e453bd0bf14ee1ff28fac7dd05b620728f9c80b05a623528f8ce6d0a9e34ea0f3ca7b031e09345f7822903d2079c1588cba9157156c2ae88aaa3df09340c98ced045147b6186915707960ec40c651eb832e29828f4c5870d9e18f476d8892a3cf30e48f2c81905a6238a8f1c1971bc947862188381208d21c670c887098b709cc62d51df9a0e04d461348239d560424217480190460b5c40051dd8452465e65d82b903dd127e24f9196a3b7283c71b51d9869a331a8ebc47f1baa0bdc7b14dc1889637028eac3b70579474e1308d689d7706640c3801c84eb161c367866d0c7a3aec13a51d18122) (ReplayFast.packedGroup 6 0x35a48e4453d8eda1b5c34886d50ca6063c105827f1b06461c4d08959123a1b641c2905903ce14d429e409b8c06026c149c55d0b061b3c34b82879b8624ba04dc09b01e715741498582813715742c186cf0d2e026c07982868137003c04d855d0b061b3c34b83110d8a16048a6863d047e361c4b48fc10d7225b41c685b912b103ce007855d0b061b3c34b871502ea3604079891c8e2b003c2c0809b041615742c186cf0d2e18f436c8dc312391b6636b86910daa173436786971b861c5c38a896909fe369c1c384fd0a02149c4b685b912b2464c894463d849a134c8ee409b8aba160c36786970c7a026c3b68ddb0edd18f62ae85830d9e1a5c2c082b906221b6431e88c510b51b6602186c582ea060c6c0883f24060c24760463d9b8625a204dc55d0b061b3c34b885b0aba160c36a86a30d9e1a5c2c082b9013624746c08175115a010c491409b8aba160c36a86a30d9e1a5c2c082b9013605d4079c55d0b061b5c34886d50ca61b3c31e8c05107e3b6c6c18959070a416406b8338813722b40218ddb12d1010e12686ae801f03cc4a18043013622ac07985830d9a19d40078933013640a44b783251c61010e07985890d9e210c00780428953077c8a6424383e24462106c4d703cd03ce7c1800f0b02160c36786970cda1054106888b0eaa22348a08dc30f82224c121815f09a203ca121c88d1f06160c36a86a30b0222540ae86311131083600785811f06160c36784150d2e090c0af82b9174a1344143820d11990a1e6e1876c8487003c2c08f830b061b3c20a86d50b9a1a8c34b82431282370c23c893f050e09b40cb84ad128a185427d815909522cd45a0833503c6289a256c19709ae419a143cf830b061b3c34b8dc3127e160415c83db10722e9426b82d711822032121c00f1f06160c36686750daa1a8c12187650ede0e8423c8de7064a12b41438e308487003c7c185830d9e160420a86d50d4619b40588507048630b431ac93102ba24d2121c4d70485141e57790d9025a2b1452980d71649090e05885830d9a19d43678697048638c4192885a848724bc49884751e8614142db8938841b141c86c901c82b311e40d38cfd09f6453c30a8159041a020c121863502f9141e80e812d0ef5125e3a382d70e810f7661c881687b720e4147c2d90f99069e23c8507034d01ae5f881f91ba1003e035800f1156160c36a86a30b020a3c15c83db07ba125c446815d064a226426b830d065e2e4224bc581057222ac2c186d50d461b3c34b84972042370c454832522a22e3224bcdc310510f76035889687b701ac0078894851f003c45585830daa1a8c36786970b0243b419083cb082e0a3c6e1849710510a3e36a86a30d8a22fa035c28f00d6003c45583db07ba42fa363c80d05ae20e21eec5830daa1a8c36786970b0243b419083cb082e370c4b285bf0d8d0a3e035800f1156160c36786970b020f6c36c82b9051e18c41ee8479119a3d0c46585050b6e1dda466cdc3127d0f7645585831fde2592147c581001e22ac2c1806b07b61b6415c86cd0cea1b54351824704a60a3c6f3839f1182057419283a70ee6254c05883dd086241f2460c945118a2302147c00f1156160c36a86a300d60f6c2c086d9048e094c15c86cd0c7e17343b7894112e202c414781a51fde25940c9830f123e0e1c293823f219e08a236cc6d50d461b3c34b818f092e3f0c6e186d887b722ac2c186cd0cea40a44a1896f064a0f6c1ee839f074e10c483e8950919716042df8417230e4072462ccfd22f6453a460c5830daa1a8c27d88ad1bfa05d40c98d8913111abe111822917de433a24bd0ed0b7e3e6a123c83910820574422406b91820c3c123800f1156160424b88cb02a6105c46286af062a135c0358b25152a046c56248cb892e091c462800f115616fc357c5830daa1a8c8e280a302ba1aba462c2471146003c45585830daa1a8c3ea87cd08f205747a187d90a0a16dc3ee48c1892e091c00788ab1007160c3678dc923751b162df8802892f228c123c00f0b021b1412682470326135c11481e7232d091e00788ab0b061b3c34b8581048e0ae424b8153082e2c3c7168dc30ea5125e2df86c4848f1b14126820b001e22ac2c186cf0d4e1604136818f14f607c45f782291976091c2df8153082e125c44a88c50b6e2302462cafd160e2c04511822d02f638746fb44978d8a063c12685810b7e105c136800f14f62fbc1238db9019a07c445585830d9e1a9c24b847909d214142db815311821ddc5658948918311e47d090d4892f16dc24b485b9b86259224bc6cd17f21b543ea894112ca256c3b78975092e30bc2ce8c98848f08a465d851d041616fc0a984171c5a2bf45838b01144608b40bd807b048d1b162c0885b05721b1400788ab1d463a7c0c985830daa1a8c45ed207115b11e467e84fb229e07c4255823f04420694867485b8d8a20c6186831514d520a646088bd117e05744544803918a232c2dc88ad08e6301c46647539cd225623a2c95f218a1dca362c00f0d8a22ac2c186d50d46259c36cc9650d8f25a40ae893e8d8b003c45585830d9e1a5c6e18dcb12dd180e85f8f588ba311fc3a244bb8a8e12ea23dc55b1ed50f5e2b083d688ef006483f42c18582400a1c1c22d1a350d760108aa284e7133c6d541a180261d4a0bbc07f226505762b28e7e8133068414040439266)) (q (ReplayFast.packedGroup 6 0x24d2254d1eb001d0d4e2ae806b06a510d63368dc9125e30b449f43539b0e24bc6f0893e852715742c186cf0d2e23ea0b6c3ad1eb501ae007855d0b02160c366863f02da0f2c14991ed0c620c54187860317e210d40c5883d04a60b4403588da852715746c3829312b105b6007855d0b020a4c49e84a9061e18c448d816d12be37f427e896282db160c36a86a30b6e257c0ae895b079e0c34367867d12360e541c38dfd09f205b44a58353074e0cf4600915f172905b618683ad08ee0c547f0801d02da3b1a254cff112b10a4e0078581052612a4317c0910b8112a600782930aba160c36b869109523fc449f85c312da10ec76b44a98aba160c36b86911fe224fc4b68fcf12390a4e14985b7061e10d62ae85830dae1a4436a85cd0d9e198408880cf086a1c14381892307bb13fc1c685210a4e0f7422e4435a0b20e1409f812900a60d821eec50118f10a4e2ae85830dae1a447f8893f0b6e25a41c6864308ba30cc218813f129a04a472a8d12850b0b5c3a3406b97e2154403581f9034a3b7416441f584a60a120d3cc7708b905fe20c83f281373a44538876481333be4487400f8132225c04c809b001e1df204dc099034e026c0af818f112a226462a84fb19fa1b540f885cd1b5a088a05dce8b1049003e04c80d90526026c007815f0132082c2dc901f0daa1b342e68bf90df61bf444c81591139003e04c80d9052602ec04c809b02be003c2c081f5112a15640bf4293813203640d3c0990136057c10685b71f2a361c449417f91163a4c44940bb8132026c19085890d9e1a5c05d40d9987247da04dc0990136028605088248137082c04c88250eaa1bec37e809b1132162436a86cd0b9a2fe406c862f02b313f47e08d5b1efa3fec29040d98b121b3c33680d9111602941e340d98b121b5c34886d50b9a1b3c34b889111321bf437d820b0526222418780bb9b86224a04dc58101b2224c23a85811ffa05d431e81588133026c04c88a30136069c04cc09b07ba05fc04d89770aba003c2c0843502be063c4b780bb12ce0264833897b1d42430c6fe88e1124212a460c40bb82be02ea316c6cf0c3f1a5c6ed443582fe026c4bb855d0b061b542e685810572210c21a896703260dec357823f0d72148c1c68ea112ba16e44bd44358136157490f817f01361dc40078d831936257410589770e3a1c6c2ae85830dae1a4436a85cd0b0217047d28643071a2544293845d086a1482149c38914ba44a429390d30462464a0bfc17f0136228c04d817f07b9069e3eb82d91086063c69b878882ff026c2ae85830d9e160406c896702fe057c31e8175222905fe04d858101b2259c2ae80bb8b061b3c34b8ddb12dd026e04d80bb034e065c0bf82439a6e1eba0bfc62d0136069c007855d0c3e160c3668bf90d9e1a9c05d86d923e2065c0af85b9052636a469b81df048605fa36cc58123e210646d48d3b03be152c8fd86c5a2ba00d4838462d813620c40d3417f90e605fa30fc1a7095a026a29ec915067a24aa107c74f0f761e2a0d3c0bb1eb202ec04d858103260dec0ac855d0b061b5435182b9117a3a7a0aac38706c102ee2ae80bb0b061b542e686cf0136003c0aa815f032e0c840d3853d1a6e479440a8cfd229e207410790c3100914f661c855d23ca47cc40a847909f633fc67e85230676083c8588805101e0e8c56741a78642065c2ae85830d9a2fe436a85cd0d461b3c353866d0b02082c833809903ea069c29e81df050114f6190915d223207c46a68e19197a254c439894e834f157449c89350e0e1c244988fc11efa069c648861483eb170404cc19720ce0c842ba85b9083207d40ef809904f20bdc8fd41f58642065c8ae914d00ba0c6417b91fc83570e3430a417f92ea43c46ad41558c06160415c855d0176160c3668bf90daa1a8c04d8493001e064c1bd86af047e0554362817f03ea21144b8897f05a206ac7a98fb111c507d64568fc112e906ae3b98c5d12a505fe2ae85b90d8a082c2c08419166a2e940f081c914762d54012815702fe187c36c82bb0416044462d85c682ab160415c800f0136064c1bd86af0416157405d85830daa1a8c2498315009214f428985c107fe2cd45d28a3b1df62e9c0e4802502aa3c6c1688b5502fe08ec30c862d190207d40d58b6b09f607e48da453d86f6064c2c082b90aea14f436cd1b5115a4732362c935115a24c229ec3ab1ef60c5482f40bb8136135c05d85810136036485f41f391aa07cc40540d989ae064c1bd906702b1026e04d86c5013603647f8881312d242fc0af896519fa083c8a7428584ae20ba06cc09b0d8a026c2ae80d902be16dc7f885830d9e1b343538bf912ca25b440091ae81b342fc04dc09b0aba003c7f8876d0b061b3c336853d01b21f4c04f83c681b3057c4b2855d0b061b345fc86d50d4603644b6850519d6363c16f83eb050a401474e8de681b3057c4b280d90b6e25a206cccff118a0cec48e90b101b114f62ae85830d9e19b43b6883f235a02946ce886d12990a4e4b8897f10022fd20acc2b90085026e149809b02b214f4362cff1237514f62ae81590b061b3c34b8c391b8646ba0acc55d0b061b542e686a3031e057c136800f1b0e259429e83ff0b7216fc4b6851312d2140c0ac8b428a7b15742c1853d12ca1b5c34886cd17f21b3c35389590ea6117482c838d123a25a44d085b712da) (ReplayFast.packedGroup 6 0x4361188c7881df15740358581001e03bc62189331d2618c44b340ef80d6250c2df806b12ba03bc490855d0b061b5c34885b70b1a25ec09f8e8481df01ac4ae871d0e36044400780cf01de16dc4bd40ef8aba160c36b86910d9a2fe421d8c991e8e30c422d82e321a60e2c63b406b81de12a403540ef81de04343d7810d01de46ec2ae800f00d61614367869723063602086c0ef001e045c03540f386160674189905481df003c768806b8c0601ac077810d001e033c079830f048e06342dc855d0b0a1b345fc86d50b9a1b3c353866d1d3e399c75984fd1f66354c7098d110a420b8c0418371034e38640fa41a788aa0f3420d8fe50de20b6437b418d8aba399c2c085850d9e19b473c8e9f1cd606340fa8d9d0b0a1b5c34886d50b9a0e3427f86b90a42117403f8231023a1bcc37881a6831b0ecc2e08575089642c47bd8f11068a06321eec1510251091e1fd80ef021a03cc1ee830f06f6091a1fdc86d00d50f761878935118a0a3e1bd8930848f15742c286cd048e2314143ce0d129d043630185bf01e601ac077855d061e16043188e791cce160c36786cd17f239ac08685b71d6607d467b83a3141a3b5427086c283eb20ec0bcc2d90f9d04361d985b71d66043470b843102f210a2086c50506f6481a079c00f00d603cc2ae8c4310da361c4a68e0d125d03be007806b021a0a1c14781f5080a05440948123005a04cc07741f58aba361c0fa91ba851f0a1c1478f58850f0a1c035800f021a10142ae83dd0c7a11141fd917d1c6a227c2c186cf0daa19b42e685010b7217c430844458b7e04321fdc44507f518f61ee810d0aba32142c186d50b9a16fc74f85f10b723aca1eec00f1da20a3e086828700d615740078581051e18c42c284050b721b3c33686a7052614041ee89390c2338644ab4501926a38644a943dd8d9a2fe436a85cd09fa3ecc8f08520848f091c49a4293997a11141d982931d363b2a123c84512a6091c4b84293a02a32f48da8db523990a3e18b8287821a360c035424788f20e8c72b41f5848e1eba086c00f050e47ac301800f050e04342ae85830dae1a4436a85cd0d9e19b433081f504160a1c035800f019e321473c82931cce0a3c1e34293990a39e41c2800f080645ac1bd91ef240e3d841ca861517a60cf44a9428f870a41641b0811d22b107d603582870aba003c06785810222310c0fa85830d9e1b5436b86530d220a4c3368661051d0ea648a8e1912310a3e105828f1c3224641d4894a852706748338281188618c42e090b108963a6c6a68c1502510a3e4968915070a416419c8361004218420fac55d0b061b5c34886cf0cc21b34143806b001e1604147829303ea0f7428083a30c8e11e41bd91cc8b870b4446945019dc220ea1eecc43076618c42e08575089642c474d83fd1c76037c6a68128852716040358287052615742c1800f0d9e198436b8691051e19b41ee8e1912950f762ae85830d9e198436b8691051e0f7441a891904a60e8c6f386ae87bb15742c186d70d221b3c33686610222082c06783a885273e94317428f988624b441b891505a22354699853d070a0d6a143c00f050e0a3c14985c323750a3e1ee82878c061574007828f050e46b47498e66850f033c2ae85830dae1a44367866d0cc21a5c088820b050e361c4ac891d07530e1482c836122b20f1a147c00f188601aa123c19722e10636189801c822f0a4c2e140a38b0218c2035c06b022e028c00782b1032e30643d7810d85620432051c0a300d63d62051c06b022e028c1bd855d0b0a1b543518247051e0b643ec815d0fa9028e2df80a2822f3fc40358117001e3b448dd411780d603ca086c19d0501028e08b806b0aba160c36786d70a0204340c680a31e4a26da0c6c06b022e14040c68d39132d0636280811700d615742c186cf021a06742c186cf0cda34dc6168e34821b20c433e80a310621ebc1d4825b1a6e309c07a8c9f239e0434186818c8c130c3418a90648a03157408b806b10060f76768800e822f01ac00780cf022e14042ae85830daa1a8c1ee87b3048e0b6c1bd87fc87bb15742c186cd0c7e094c86885830dae1a4436a85cd05b239dc37983dd0fb1140603581170a02157430445018aba160c366863f04a643442c186d70d221b542e68f5905b239dc16b91ad0de61f64884838d09fe140435c8c6d08b9045e08b855d0b061b3c336863d107230b441b463d8aba160c36782d91cce35043e6411781e615742c1863d107a20e43d986d70d221b3c33e82d5022e20bc41d91350862308418788348c7b15742c186d70d220b6473b8e610f9a18f418787c88c7b0e146108c33086244d43e746099b0e20fa2a1cebb1a010d4e0a8812900ba16346e285e880d701ac007855d0b0a1b3c1a9854323d6054409485810c6219b43048a771bae18d680c83c08c13014c330858d1a8225140aa89168a8710842ae85850daa1a8c2c089290c6218d48f5843586f63e8a210c1510bd21024094812302660c5418780ef17e200b443e89d486a715742c286cf0cfa1a5c035800f086a05442f484091b620e7c094812301ea370c4a68c01084224742188369208d01ae035855d0b061b3c336860906a6157403585830dae1a44366863f0daa1734088800f019e160431e86311db2150c1d090d10e1a0f744a246af86f6247a31ec1110b021c24383863107ba))) (q (q (ReplayFast.packedGroup 6 0xcb41818caa805b010c2df8c3f008616f401683b90a26003c17888aa87730ee413d421191361dd440d8211128d0ee640291ff002a0a04109c18f030342644148068805b30fc13d82f1008616f4402821303023b440a88129024604cc076802d0e5a003c3d68b86830347fc17b82130086060440282811c86070412f80cd05e21154088814f141e0c9c1a5ca4916322bac64b8abe84272014021834b042647fa1a5c28102a2179a109c25f0302033400a84d509a20bc402188051b520a040ed81c30426003c1a59211082a41b43ad434b80d204a4235877884270054414814f00d204a20c0cc3f04f647fc40280430302277444b8517042645a40f34213802a20a41a38467121d079e6c18316830347fc0c080430b7a13442a78579065226620c0c4d10086201425a91ff002a15442bc8d8307e60c5c0c0846107f906062a88133025a049428b806321d2200a021cc3f008505f608283b9069610ba021d1ff008605f448581e7030235648018a7a830305f42dd890b0086079c00787ad05e20bdc0c088171785079e246885b09e635640f382ff2249010e0be890b05e2136c26982130086216c00782f7050214d40ed898b102f205440b850520f220824c5cbb5177a0cd4525485b802a006400d82010d5d010e26980428427136c3d6899d001d05f6485898b1c42201400d89b710b6084c178817d1711084e402890b1316388400787ad190e006c4db885b042526de0c7921884270fac87887b123ce084c40b485b9216216c17b8181a24a09ea0bed1e5102e13ec40a400382fa000c0c049a1805a42aa4cec48d05f213ca4ccd1170501242e8ff82f71215010e0c78ed10085242e402898b121626742dd85290a5e0dac02f91ff1332003c3d682f1170d26764c585c1190e48448b1831d100a262c48585c1133a144c26a856d05fa21aa4cecc8722c6484418e89998036006417e9069031e0264299914c932712344c7ca630fed262e40291631b52427a4c3c02d01ce04a248ec1c10889244e7ca8d8891f723ec4a4490b85f247fa47dc88d05c2235a2cfc9110b3d23c65248bbb066a2eca466ca4717620cd45dc44b7896e07ba465c4dd228d23161f587ad20860f1c33886730d361b5c712472da2c61cb42438281030a41a2460c1bb03d522fe77c9142917b05044b048ad919e02c44e548ab8f5a27d45c448a9976e291419a8bae914713745e048978a9635ea284c56d0a11216e26a85c0900b36a4402482984b641945318802903b134c848848721e6143c81b48138ed210dc3b5480792d20e1c48e4805987e1eba401c54f0fee4192400c2010d851fe63fc82d512251d6e103875a8ffb152c2a8813d23151f5e22987d68fef0d1c27b47e38a2e27723ebcba30fa726744f789df0866273a3e0caaf15b51a7634e831c8f77485420c46d981ae1e2a08ac6d90e822a4c591811b158500165098a4f1412287c08a8a4d011200123d2c46707291e7e20e8a4c8f172c8c19a8b1c8cd32a7455244c7890e19a21f0c579090e0f8426346699d2e19a400e47898cb632aa3bfc48722591de68d183168ebb37e450c421181620842144ca19051228b23acc387071a1ce44c947578afe35c225bc4b703c91d063a0879f070e1de2364c6c914511d3e0698adc8e830e141c6877e8e7310e44c7838d130d1cb61a388068e371d5c3ae843f0eb11c5677c8cc68e07408422246f199da457236cc7390e76299439646c9969e0cd45a945078a0e294a361c51909e91ae609c91c28d5f2f1c27a46a3944e2cfc19a8b3c8d4328ac5b0833516c5141e2838ac48d3b0bdc6f7450781a6141a31ec47909f61a82308c1bf1ec517c64e589db087e27fa2e7c30f0729149e1e98b92888b28fc5cf8335172110e621c844489ff1e543d287810f360c941c38cde89c31fdc16a890a89530e144cc4445938227b421f86c8887326f43f186c888431a746ed43fb870e091a149ca251d52288a123c3250ca1069e68b8d731b8d05b669e83ca822f3d142c240ef875a05b417c842e81b3110c8bb406ba29a36cc4878163006e0be48598e2f1dd5003e0358897048e01ac050806b0176036400781510b1a03bc06c85b906f601ac1fd80d9001e045c2028f950b0a1b3c3538293034e3e1a1fdc5bf01b1069e444833d111d045e08b80d900d616e445985850d9e19b44458c2d1119045e07780d900d6003c21081a681b3045c035800f1da203643be4117822e01ac1fd882511160b4416c887f0f823fe4706888e87f722346f0888a822f045c18780ee822f045c123c4a901dd045e0358891017601ac30181170b121b5c3488889104a222c168887f1a663ebc447411781de01ac08b81a78efa20c405d411780d6003c06785810222310c31885890daa1b5c37d86fd1122222444688990b9a1a4408b40ef80d6003c4498ddf1116310c478406b80d603bc45180ef187201ac40b80ef80d6069c077800f22fa1e220d3c06b01de3a8a0c6c6970a824272077c06b001e03bc62189330aba160c2e783a310da2542086c38914ba44a429390d3021903be035894301de2574007818d084216e449990af12f50636035894301de25742ae800f12ce0d4c90f40ef80d603bc4bb871d0e3604442ae800f019e160c36a86d70b9a1a4408b892100d603bc4bb855d0b061b5c348858d027e3bca08bd1290712393c52e85270872) (ReplayFast.packedGroup 6 0x13743ae82b10226065413b819b2226090c17888c309b6228c52484690159090e0168277030a01d43ae82b304860c5c8708d830ead090e1b18467195648342a39076833705b408984dd03360bc446188f0833705b426e8def08d605d435c86690eea3e546c4876c82db40846c186de8227137469b82f11186292455f804311e2228c889846915222c6408d80d70e6a1cec6e5873280eb1d7401682b100ea044c65d8338822700b4158807501b307740eb8cbb0452090a03ac75d005a01d4089818f1a6e09fc2a8854b0a9e05b406c83171b06066c801828920e221aa144c01500ba449c7b1419b822601d40c7827f0a96154469b816d01b20c5c016875d1b060acc00787ad0a9e077c0e6822900ba41c426584f9033627cc4ff89fd133611d4860419ba022168437485cd124a369c4be416d8226063c03a827f04be00b469b875d056205b410883170336360c2358467019a322c1bc4211829e16320b6c75d00ea044c0c7827f04be09742a7854b04a2154401682b31a6e0bc415881df039a453488c8229062e066c6c181f100ba05b4456846708c2208406680f509f242dc10887ad119a17c414487ab13360e1c5744289a022168465386e5070e191415f88f4842322cc2c386cf0d9a19145fc863f042223ec14489271bfa25fa144c5e71ee637f444782e1121108465fe82bf120a1d8461e888682271d7403a8111005a0ac41598113051243b48d18d8307c2003c18182f10f5a08441a58185032a09dc1f9831b05ee23c21f9d08909910d2e22a8db9019a11ac1a543e1805a0acc03a82890eba43b4089811108aa121c18182f107c205d413b85530aaa404c0a783f302660d2a1f0c075030209fa1bcc2f111e219a41934339829e04a2181c075051234dc0c281951d820c2407e8f928513044c03a875d005a0ac41598211060609fc144920e86071d7403a8303005a0acc61c800f0f5a0bc418b811305622f0420a83390fc6419219cc46b1e9d0c0e18b81130eba01d4016848704220c0c4c781811ce20c72181c2b1056641dc69b82898af2065420a869c822701d401681d9039a09fc0c0811284232fcc23681288227153c2a5881720e2145c265407580ea0a2408982110eba360c1bc83af0656481203ac2890eba044c03a8211005a0acc6c1833905e21eb418143399b0600b469b81bf19163992144c2890eba044c19c855106f3119c1e5433985121d74089802d0422119c25a42898eba044c03a8211005a0acc14482f10f5a360c181cc8b11e10a2601682b10eba044c12d8d830d7201d410882b31a6e12f40e881bf079212cc26283030592424c1444303825e19a43ba41138606044c108802d0672063c0d0827f10ca486c0e2803520e2390a181c37902260bc401682b305620c0c10883e10eb90de601682b30562044c18182f1042213842a582770f5e0de483888f086f3005401a89f7044e08a40e2837889c3346419c43e188ce2f0219cc7af022708440168d37032a06fc1f086df1cc901d6108875d005a0ac40898d83116601d417886bb0b0a0e0488986d50ca613842a8825f0796033423483390cd20c9c05644e1805a1d740898d83116601d42c286d50ca61b3c34b82110d76444c1c082f1096a11a419c84e1015b2afc58c8a9101ae02b225ac4b510511aee1788d831166003c01682b1097a161c36786970d76097c0668c8b11e20c9c23586688d7700b425e83c905e2360c25988f109c339041f544bd879620a42a884b5837e09fa03ac75d0226360c007821104b634dc9068185032a2fc42598467005a34dc0df84c5241a07440c78d8305621ae412d84b5059201d4144c46b08c2344c478866917a21c6c5e48bc5051201445608023160a1aec11c822f169512d627c82df17f647d2089c02d0566084415884bd05e20c0c25a802d05660ac410884bd05e20c0c00783170eba11546a284e120022f0455f8af908ce11ac3e8811316311f461a583ed11e113862bc920e897b003c1f0c75d005a0acc10882b104b634dc0c78195037e1b7c1f086b91bde11b43e844b5882a2f02259ccc1097a33921f0c3e1082908463ae802d03b2073427082110a2e360c13f854b0a9e322c2654211805a076469b82f1056622ac3d6875d09c2360c44481cd03be0ac41e4921521c2033446284f9096612d410882291caa118484b87f9073217c446647f98f5a1fe48088ca7070e227a108cdaf21d20842462cd83233a22b62438821099522ae01684e103b248543ae8d83005a162436a85cd001e121c0ec8d37039a09fc2a58821099613e45fa8da7113d208624384b521f9138601682b3056207640e68889115609fc2a78d37082a208477f84f90606138471a91e31a861fe42b18c5e904300b415982b103b222240ef827f082a0ca412f825d1a6e007401a8820915734dc44bce351bbe472242dc8ad0f511eae4e7885b0f55222601681d903be0acc1589157062e34dc18182f104fe1ebc1148061222641c4454485b81622342414c3cb1a561524803482184521eba3aec02d05661702334c6690eba284a0c0c181102f00d484c47d194221f42402c19721dd136e66484db062d0ee6289800f05e20ee2401c133027638aa181c78320860c0c462475b832e42e2396c4872109179e44482e111a5136e18e8547131d0fce1f58d890f590ee63d688ca8607027c19340439aa2)) (q (ReplayFast.packedGroup 6 0x442a06cc00f00de0364140827b22c6084a06cc00f0b02066a037c16d054a010c00781bf21da01bc2b984870302154a037c195054a1604007806f01b108362ba8dc0837f0a940078581032a066e03787ae832b0a942dc804282db0a94007858102da46bc6ef91f282db010c2dc806e820f16dc021406f987e01bc69b80f90086015469b817504b63f440838f41050e24c2083c25b1aae34dc7e88043129a2564449876d17ee1b3433a8c37127e3f1408340f9832a061412d8d570086468c7608fc5082d02be2d881052292154a037cc3f00861df42ae8d3702ea05b402ac1d9037e3b3a021c02d0566010c02a806f032e43bc0078be500de010c3c2820c80df010c2df806f00aa010c01682b3001e2f9453d8e6303e2063c4bc82b10eea1eb44b5889b130223944b0856304ae0b5474085cb0fb613e428289471e5a25cc8d5827e80df00b402180550566066c0c7824d045201bc3d683eb0b121b3c3308053015e239c16a8783229a249c6e5835f22f243c2057c02d0562010c02a82b30336063c1268a7b00de1eb41f5821504da02bc17091e3229a179c34782150876420c43688fa815f1eb410a83270b121b5c3488243041621fc38086ff015e0b8c088914d0b8e0b742f385ed028603e2121d0d3087a385a07cc45d08b60e2c19f40af90fe0b8c37f87010f5a155c1f58215064e162436b869102a61e0c0a08c5908ba3524218859d1922236458484ef1a263a4c821406f805a0acc037896100de010c0cd824d031e29ec0f8802d00aa0ac4114805312c6236c448876b1c6618848a6893d123621b44a582570dc2313436786450cc20afc20e835e80df010c0cd824d031e00b41598055056201bc3ba889b1302239412b82d50b961f6c4a3914d124a21b44aa8911113605c43758691184101be02a819b008609340c782290486014c037896d124e22745fb86cf0cc2372c1af917912e901be02a86e10ba601bc8f1888d10da420a037c02d056201540cd8043049a29ec0c782290dc2174c1448c4d0dae1a44366863f0d9e191421b84310aae2fec12181f104160bc428e826d00de04441798257051a0afc14580af047603e4303860b0c3a17241228b2d02f62df40f18a3285e7235c43688d880df054c03782d504ae1f3c15f80f51c560c5a037c7c50e021bfc0a08b0300de1172144c75f0ece21b4409424380c6478c5fb86cd17f2090c3708bfb02e210c427c914b10a9085610a8962833700b4159805517ca010c02a881d00aa03668d78dcb102901568a98043095a015461c805501b200b412d80430566066c2df827f02ea06140ca8ec105fa1b2c17c855509e613e4144896b05e61b942cf898085e71a5c24c847312e50a262c386cf0d2e126c2c386cd17f225b44a68a0d12b107465608a12820f41ac79b405581b2010c083851b100a01540168113856601d202ac05501b23e542c386cf0d2e0bca02ac1d1005a0ac402185bf02a6096c08987531a6e075c0ec8f2f0cd2015453f41d180860364083825b1e1a13bc5f785310a5214bc0e88175122646ea0e8c1e9191e0daa083c33704b6041c0cb8d0b1eda080a083c02d05660a240218337005a096c0898d37030a06540e8853b07c20de45f88c0b09e619342468bc7020e3bba1f0c195114e3fdc5e384e286f30c5c710831c866f466c01643038eea22f43ed42f39bb641ba06cd15305e6036461c42f3a2a6036401682b30513003c03a420384063c3206cc02d0086134c28790f3090e2a6c0df8d36808700b41598303001e25f401682b30606036417982f10086065c01682b30606003c3d6833713ea144c59d83790642124c13682890416419c00181df039a078c30c915d229a2dfc5af8a4b190201741168df70ac60c6465382f7066a2ed21bcc2f3005a0acc181800f01590cde6128042860700b4159830312fa0c0c4bf802d00861d6c7ca81971a160c0c17982f1181a077c2c286cd0c7e1b5432989711132238c38f87211b460b8412b828b094e0cdc0378b7a860700b415982f30606010c3ad81971a16077c1bc883117c90de6240837917c90ee61a48caa86070bcc021875b090200b40cb8d0b03be0c0c190837923f10c0e01680430eb63e540cb8d0b0b0a1b345fc86d50b9a0bcc24081df064209fc2a8854b04ba097c1818379a2ba0d2e6a68caa8607120445f8313102a39ec7b383870bcd0bce7c880428513003c5f2424391ce0b543ee419b84b640ac87f416d8b0a1b3c8dd8d6320dd044e0998ef081b3003c4c040ad91ca0b543ed40758fb60b6c40d4043805a0ac4159807509ba010c0078513077227d412d8d37158e075c0c78c270eea036452b4043805a0ac463084df0eba02b401682b300ea137422a82b1022606140c7819504ee010c0b68ec104860bcc36582f91bde15542bf83ef07ce0f346c18bd1062e2f141ab846b0cd22f243ba83410b0e196436786850cda110470c87648227137469b8043181a044c233846d0b1a1de2089c2f111e237bc193846b204e19a2021c2f109ba230c02188f111462fcc2348128815b00b4159807509ba02b40078513077227d40898a5703ae34da089c075005a0acc05683b904b60ac400789f50a26137469b8ac7031e309c3ba80d98266034c57940ad805a0ac406c802d056601d426e875d015a063c69b82f1181a230c4788467114502b601682b300ea) (ReplayFast.packedGroup 6 0x7a62bc8e98822b12047d48c2b022a080438a41c58d62297419d81c483c7000c7ac41d987920ffc82241cd83f614b20e2c4f91a4d065648c8f73122d063e0fd87b681b31b2c06c418585de0a8a0b9c55302e62fc20bfc51120e505ee3cd833d0f01057e24390fc822724944bc833d12a9036660b8cda80df00cc7d64055a16e16a406c404389f60cf4756402d872a2e6a012c33d1b7900162a78acc8007313c02185b50006010c2b9800504b630fc69b8185031e01546138025020235c2012c1c5000b00b4001800504b2044c1528ff523fd00160ca800502fe044c021806f0b72112c1fa8113008601bc2dc844b1a8e344c0bd818f0f76009472d406f8006057c0bd818f06f609fc12e824500de26dc18b406f8086000c8cf806e82bf010c00181130af205ec0c7827f048a461c0af4113822600b615985b5005906560028ed117c9044e089800502ff36a45f24113848a05fc1528003000a06540e6825104ee044c49b817b06f600944b5897908ea226c7f38946839b34640bd402580060a940128042837f00d490d406f80de440a0b6c16d1d9d000e0018fdd000616d402140f9871a091a001cc4f0005007e1d98f00800706fc8a981bf039a30e40df8003008616e40e6825b003e03e469b8f3702023fdc71085a520ed03e612d80f904fd07360df81c5a2a607da00fc01f000506fe122800302ff467c0bd40c5818a1efc8314003800630fc0bf4197891a30e20bfc00302fe00b6627802c82ff000c6d485b502f503ce4d18325136502b60d9880080eb123418d400380ea063c69b8003015a0a941f48042800700141598075031e0a94056800304f2419c0bf918701e6010c2ba815fa1320174838815e82ff346403ac075037e34dc0cb831680eb06fc69b818504b6080c15280430b720acc0df80051a6e03e403a40f392d6226c4b9893711ca2554239856704ae402a056c2a5008616dc00282a505660ac400180ad031e09fc12f80cd032a03ca056c0ad054a0acc0ca8233032e06fc61c80f9062d044e15882b3082e468a079c41701e6216c57740f3872a105c5f48bdc815b044c0c78d37054a0ac413f825f019a000c02185b902a603cc0ee8f1480070a9402185b700050036651800b8d961242001c1d903be0a9402182b1056608d413f81c50b7205fc00282a505660ac4021800303b208d413f85510a96097c0e280ad0b72078c0e8800d00161ea43d087810f2a1e6c6508f810f4d02b60ec8005056634dc056417f8a96154426e86c502fd0716159883109b900360988f350a29002e066800c80070a9402185b7056613741528043046a076413f827d0b720e6c159825f038a15440e8854b0416078c0e682b1000a09b424981e908320cc406686a30d42000c0ab86191902002c454812f1422090c3d4400b92fa002c5f48aec84fb076411a81df1c3e09e61598245800a02b2121c4ff0f1908d60ec82339a6e06fa0fbc00500e9044e002811283d30a9402182b1056630340fb41c5864213720dfc2b302f700145f24115802a004c1008107869a13da006c413142100160068da9001a274c0078043000a14440c781071c42045476781c50452018482a4115820e00344e9800f008600142889139090e15cc0c781df039a43f411480612356131a083c00d13a6003c0218005031e0096037910304fe1544227802480df334c24385730a22073487e8ec3184644fc2258025a31e04d42154005801a36a4002810700de0092083c00d13a6041a037d19f0019009608a800d13a6003c02180050b721604158818f02a600942ba8a75242a01bc0ee84511a6e09fc2a89001083205fc5928a53158a2bec5f08d510bae10745ec406f801a063c4e981bf0009009600689d3008616e41588153022a16040c7820b04da01bc20981e903ba07145a08b2516ca294c012817b00f2141c30d8e0483d300344e98005056204540c781bfa2322fbc0f4822900c20122037c00d242e00160068da9000a0ac40df806f062d0746227907c822b01bc08a41bf801a274c02185b900de160468c91a10a9630348c3841702bf114466e4005800a00340c78d3700de225a08ac58109b903ce334875e800b00344e980430b6e00340c78d370b0201bc4e9827f181a0ac402184dd01e608fc0ee8ced22ae44ec2dc83e9072a054c80081d1022a19a409d8bd10cb61b6400240f3801a274c0c7822919c64462037c00d01e600340c789d3001e342c8778da9106234ec0ef8fa9185615448ae81b10de2162436786d50cda173481f8831001e349c27c85011b4e0ea2006c06f001a1d6c0af400d80de343c037800d003f0c2c18990651f1d003603781971a6e01bc0078481181a010c2c081bf0562003400f8fa90aea0804663908d03ef16e40bf401f8c123e2a006c1bf056201bc00780430b021ebc1908c2b082a03340cb832118563ea468581e3039a077c1588481092609fc2a8854b228622fc6a6801f001a080427a400d84fe152c2a891430222137c0068a870b56090c11981f71552289c5978ad515022ca406986dc846708d41198b5c84872d1c5428b69145e0d745954213963e2c6c19a8a22837f01bc0cb81bf0c1209e20dfc06f032e09f4007806f1f5230ac24085510a96458c45f419b8a5238820c0c135027a10aa06ccbc709c60072037c0d904b201bc13d40d9808616e406c416d9812))))) (q (q (q (ReplayFast.packedGroup 6 0x283416f84f918f90156680801f803e08cc0d38055062a0c346b9857702aa0f242a990891a2d055618a830d1ae615dc77d81b3230e061202ac233039a09f402a81a7003e000c7d48bbf2436017418c82fb05ee014c2c486cf0cda19843f28154839b01540cac0030c05015600f81a70aee12040ec8055062a0c346b98553051a2fc202ac233032a069c2db81cd00063ea4615858900aa09e20ecc233034e056c0e6c01f090215dc00182611ca20a042a9839f0511069e0ca8277046506562dc801f0466073413e81d900060a2c0fb81a70566415c00191b50fc216143668bf90daa17340018f0309fa369c0ca42b383b208cc158c3ad088d069e186831507560ffc15e81a683ef098418a830d1d8212140fc90a082ab05548da41d98466000c0e6827d05620a2c0ec82b31f52486c02987e10b0a1b3c33685010cc205560aa81f685673ea490d805d1a9a3aac81f41d984fa0ac414581cd0466007c13081d9029e1f8409480530b0a1b3c33685010cc205541d441d9820a0b3c0fc81d91f723aaa145c003051629da158c2b1003e08cc0018a772132017418c82fb05ee1122158c233202a0a2c00f857d0b0209f40e68233003e09842898cd900ba3ee4113822902520b142358465134e41840ef90808517007c13081cd00063d2c2c486cd17f21b3c3538f2b1ad23c22144c5890d9e19b419b427d814608ca0e6c5b9090208cc00f80030b02024413e82b3062a0c343f085850daa194c140828b039a0afc00e8461142e0ac4168828885631f842c286d50ca623dc2c286d50d9a19d42e686cf0cc20b8417788ef11da0ac421f8e7c85c32404486904d12110a2e00f823304fa0a040ad4289851620e2140c30d062a35cc2408e5105020b8213ec233064e0a24171846508d607342c084810122162436a85cd0d9e19b4330801f0006303417e84811b7642642a8827c864f16041198091064d0a2611985810902024414482e38b0208cc048801f0006394419f85890d9e19b4171433f9ca209842c486cf0cda12042be8553073e0cde1e08fa2864f12041a5812885fb46d417781f783ee0b4441a42ef9b4e3f3427c8f9c85c73d2c7d18fd91e1238646168ebd1bda24ea159d04f04ad0ac642682d111d50a960018eb2851b06cc33c428b908a20d44cf8840850306cc638425f8006399a119c01f00060a041198ea31cd6481c2c486cf0d9a1a9c5fc825f1e1607c467e8e9e850f0f1c70c87b50e921cba140d1ef03c509f601a8a9684bf3a8c7598e6b23a6481a12bc315034f0c340d341d99cb610ba0dcc2630371074606184050ba1063e06180f081ff0cd451d40af8e822e6a00fc00f046a03fc00f80030b02342c240830d062a076487780af0ff609f40e884d1031e303400e858905fa1b54329828104be0b4412b4281914222e44638beb115d09f60ec90ef1dd9097e2c48881038a220a12bc827038a20aa057c315061a12047288f8905c207fc12b80af23b107662dc82350b0203fc18a830d0902097c0e68efb003a11ac1bd8dcf03b1097e1408003046a0a9407fc0ff001d04560f88cfc81ff007c11a80030b02045407f82871ca218c4145858904be0b4413e428b914a383445a4287803e090e00180a081ff045411a85810c6217046158fa900ab015407f8fb882b7000c53b411589020a040ad81150b720dec3c441158486056c08a4243803e08d40018e510141056e11a80030b020a1c0ad85b9039a0dec60682b105720acc235886d0485056e11a82810b720a2a00fc00f05c608d40ad855d000616042408e51003e0c54318830d0b0a1b5432982ef031e00741bd8c0d236a170417e828d05a220f4190c1c510690bf62ba8f8b230e3374049903485df08d400f858102b607461d6863103a2170200fc23505c639440ad855d0006160400f86310b0a09e6367866d04be0b4413e8278803f0b8c0ad8581046a18c472884811a16000c2e0837b1f5230ac0dd805504d601747dc801f045204cc09a840f03be41b2171c00f046a000c171902f05de0c541868a7705e707fc76042ef85c615740ad90ef0b0a1b3c336800313ca3f640e283a885c70b8c240823500060bbc18a830d14ee02be7c480ae85df0b8c11a80031f5230ac53b81051f720152171c15b046a09de2c0862e84bf1b3c336885704be071413b42e1862a0c3400e82dd82023e4a15fc3151df50ac60a882b282b7003c0ad82350b720a040018e51056234048da82d111ce234c35988de8567048c094886d020601742bf90df00390ac600188451a0220bc42490c31081056e00785b9046a0a04001815b054b29dc18a830d1f123b0412bc48118e2340412b415b854a15742c186cf0cda000c0ad42a5846a000c1438a76851b234c46b899f11bd0a2e14384811a020a267d48800850f04147dc9149088d0a06051823484fb1b3c336827d038a23b470c88e884fb241c70c88f884f3242470c88fc84ef21c442e41c58daa173436786610389097e4258e19109d0976018831884af12045f786c2846b003c68090ef046a120412e83b9001e120412b81e284bb003c24082350616078c189800904af0804123c1fd0f6d00261a48a0509ca07ec00e8eab085e3494049800880b7016c6674245845e18e2121c2f117062e3447d832521e108d6007823383c60804101d11b006a297a100c0031cd507de4748c2d11d5) (q (ReplayFast.packedGroup 6 0x273455b886309963d2227fc453072a1d043c88b9c832f06dc26e8f6503663d640cb8414805b0f2401644ef861e007a271c3831bed13862298ba30f22218c0528799135626944d6420795c228ec1418207156a35dc0438d9689b7083c39e85030e99132e21c83870e7113261858313093a4102263c31517e112f621b8c471b3906f62be81bc801312041898008896f157c63944b588661a2a259c39d17b912b61928c3a83af09940eb44a9872a2f2a253c30f00a9122e21d847b88b2357475344698a0630d2232c571099e379423f81b71baa2f7c17b8eba88c315c402f90c888b73be41b54451921e0cec33d444984c229b2223c48d02022f1c3ef805d14bd06f613281bc88832f7c00e43f58af606dc20b83f4876f098c1db43e98ae20fa221ed187036e0a6471f8180883f315c6ed441586223b02209c3a719ad10161d6852a87eb0f2c1f4c55121150f9e3de883305b21f1a1f0c2611a110bce2bd81b705e505760ae81aa87bf10ec65c43db891a18a20aec69f02b903862bb80e087932fa425489ea877b09841758d08876f060c43043a59a4a04dc86643938816304a1a3c1b71e790d0e1318a6e867f09847b442f389a61ee2108c87b108507be12781ee83bb14e41b54099813214bc71041d7876e1f9a0e5c7df231a35c20d3c05d2131066e249831681c30bac723405f84c606cc8454057849a44da010c0bb01c2018c105805f0a3a003c08885810006093479691370b6e0bc40cd853520960ae40248a3f16ee2a3c5c3822f0042015a0cdc0e100be02ec007824d0b6e45340ba8db3121e13bc29d84d31225053607e812681c302ec0ad800300be03841c9800f0b02053415c8535174a106429783110791053602f80e10a5e02ec00780e1066e302c279814d06be3d3c5e3414f86220c2417040e180be16fc05d800f01c20c24188800314ee3e241798f0c81c303842c08003057210645cd858100be000c15c8419174a003c24985291c4239745c68335147600c418e40eb9e9e0c72070c0bb029a03ac06780bb029e0f340cd8ba5034e03840eb81cb15de2d040918b65026a055c2fe8bc0834f066c07580bb09263d3c34e414f801e017c07585b70a3a02ec26f858103362e945ee8b250102053c0ee81d71cb22e045a081230a1e32242bf80fd20a603ec5b78993077a43a20a7cc8b1bdd03ae2c0800f081e0f34067835709be02ec08884930b121b3c336819b029e011c07580e316262e7c55c8ae50102021c84785f90bf6195c2f085f30c2637fc0a38a8f08ae2ea41ef83e7034e2cdc01580ab1db218dc70c83a506862e620a7c19b00be003c05d84931e9e0c744c98e21068e143c0a780fd1f69066e05d8f4f00be003c249819b0639053e00183f503d623045f7848f09ed017e05d805f04220f6a02fc3db00be11b419f83e10612003c05d815b1e9e3bec7c481ff1e19017e19f83e10612160405d83db07d2017c00183111df606d42dc814f0b020ae41ed800f017611bc09d8405027a0b82202c2f1170641b43d882d710490cfe007858101760f6c1f4849300be000c15c83e1080a11ac1888129049e0c2472a8ec107ea06d419f440587b6003c2c080bb07d2124c02f80030572053c0948cbb049e395439684b719c9017e00182b90926443c02f846b07fe000c15c84dd08ce04a465d870280bf11ac00182b909261374233812900be32ec36f844487eb068c0b18c9287d7040416743e987b602ec0a8800f07d2121c1f08c430bd210241848549237e06d47b1902710f90fa61ed80bb02a2003c24983e10bd216e42a681291caa32aa1f0c00307350f6e00180bb233e003c05d85890daa1b5c2e6869113ca29dc7ec838d08ba148409f84f91e9e0f2671082f31d82005c35743a9808e303c2c6439b8b121b3c6a18fa281d303a42c6438b947e016c5474379942e42da1afc10102450d7620b910e8697020c03d8a38867f31840f243378692042a0d8cca321c206c2193c6d70d221b542e686cf0cc2341408642e185c238ba05dc00301750a2e0fe82c702f329b40ec81788177003c14580bb1eb239ac8b382c715b2481a0bcc2690fbd05560ec8f891e1902ee145800f02aa39ac0bc80ba858f07f470f8a5f03b201847c48fbb1f2d05e6759855d0b0a1b542e68f591d3e07f40ec817917f6148c16f823f1a120b1c16641799eb213e42819051240d05562db8f590b7e0c9c14581551cd639dc007833705be3acc370843702f10cde0fe81d918fa34241668531058d055641685850d9a2fe47358eb3107a003c41d815510490c9e145800f1eb20acc73542fd86920ecc65a81371a490b8e23989c685c307fc7cb42bf871a482215ec4f920a10ace1a4850b1ede15348ba428d8d0e143212dc25b14d90a2e13c828982ea09f6344849a84f3000c02a91ad04f2000c6424279800609e413e83da850310fc20f427d9cd63d6488e82031d4509e613e8e791eb239ac13c82031d460a041758f0b03e21a3c7f68ef484fb39ac7ac827904fa16e4140cea31e323aca0afc5770a2206dc0af427d84c2297c6848fbb1c3d09e6001800f1eb239ac70f81fd047e372c903910b221a280475984f91afa3a7a13bc473180d0616245818484cf00444114233803247520dcc48b037107de1e6847a83b312343fb41cd800621120d3c003191906161338d7e82e30d34285415582e2) (ReplayFast.packedGroup 6 0x9c025835905ea016466285e30bbe17d42fd85c50caa02a4624825506820f441ea847d0a8902ae65f8aff16a62aac2838caf01562d5c660845716a20d6466540ab80ee2aac013850707da2b5c05f80870bf217842f9805901560d5c1df8031195906c617b840f1fc2105a05fcaab0a0e0f341f6908f15ad02d605f8367006a33b417c85071aca35340d88403080218c41b28526811b023405a8b5301ab0d8c70440bf9a56353205ac2f907020f3455586c916aa00c431b8cbf18c2100c18c8a8315fe038c1ab8dff15ae178c2fd8c48811b091466083cd1aa20be4555850716ae023457a8439016a0d5c1b1836700622d4c5418049004e046403b8c4300b20c742f185430bf602fc28b408d85f230746a88cc1011a308c74d913f0836121c10381ed16a603541cb8f1303cd07b61e68aab0a0e0e041b8825d15ae07b422b83850a122bfc541811f19d909761f6850d1a560972046ccc1079a354417c835706c60d9c541850915ae0fb4286808d1a5600c42a1831c8a132aac283908f0bf204ac2f08dff15fd02d6514824519820f3455580230a0e2bd421c835706c60d9c5a9850d150601dc56b8119016a016221cccc11aaa308a122d10716a906a655580870236009c2838c490bf2306c2f984390151052e56b80871c0d00a6555850700520914541814b041606a4284860e816b33a405a452d8a6a2d62293c74116a5145e05a8ad680b72c9c2838a2903d614dc5a4821900b5145657f846b16a914365aa83ed0d91141e2838aff019e31845148aab01a604b456b45078a0e28a40678c608a132d4402881768a0f035c555450180c6353c1c08cb089ff05d487744f18a262eb225bc10503fa12da271c19300a90eee08183bb2199138619b8c38837f06fc3b744cb80063afa261c3af07621f7a260cbc7077112de8198e528913158c21b902c88c32eac2938ae6887b159c2af88d081e303c463044398bca0b5c5cb40978a9a153c04b416b82d63c321fac41b08a50fa600e8d7320450f962038148872715b47ba437d85d63c2c189837d03fe07e461c437d861638ba0c7c407031d091e2408e5103fa091c272820286bb11fc267856d0c210d360078f1719f90cbe1568f26833f067c183c2b70725067e2de909902a5062e0cf818b003902ce04380b285e71e2c51242858a8e153c85390a2840f154c60b8093216507be1168df6837f1f540a0895a817b07bc007857b017903ee01b81be817b07bc00781b709a602f407d84c309a607bc00781b701f641ec2498c670a623e9a07dc471143502f60f7800f040e15341888489036e03ec15580bd1b2103ee2c081ef001e081c18891bd1c4e454407d81d6840f134c188830914b641d20f7c2f30a1e43cc26981ef103a093429d83630b7e0e5a0f7c003090e134c879850f2122124c2c081fd0b7e00840f78c431982130489285490796176c4c381b1181640ec22241efa1e6424415c8ba50a12105c52c84f107ca36120e5c2d90f850726694854f0a1506b61d5830d062a2f5a0aac1fd06260552004c30b06f6120400483b8834b0b44442419b85b21fca0a4c56f0b31038609782ca818b0c1c1a640af807200fc51b405f86fe0df45c7402b805a160420b802b16aa02bc2c0841700f6017a057cba5050632ec0f081db151a2dd459a809d845a138a03dc12d025e0a6202fcab5161e0a0c51d90fb0baa17dc659807b15c100b6015809d0aee038402f80af094a16dc2da84171cd60fd40cb8a3b16aa00b4062806321920522062cab5004604441ab8283151a066c59a8e8f05f20e741b540af813a16d42db835c813b027406280ae833706b403891110c45065e65d9098818b304c3eb8d47156a10f43a840af813a00ac06287d7015e06061988b8c818b16ec1f483cb156a138406291870301031655a84e109b61d2c5d3819b074a144a04ec02b082e027426a857100be0fa48c4846103960994062409d813a00ac01784170b22462204ec02b013a461c79a8298813b00ac20b83e908220274401818183020a6204ec02b082e0cc42b8805f0b76104404e8309062200746b9903902720a7a0a4c24f03c900ae0158581082e2e940e781c903de160420b8ba50392073c0a98b0f16ea28ec55a820700f704cc36d8af6805700ac2db802b0292093403d85bb082e09345ba87d71a8e2ad4265875082933cec01540af9a8e2ad4079879d064a21a2015c1b706ba065c2da81a5036e02bc01583950e0502be01581b706ba073c0e480af029210440f7c4cb16e905268c381490b22351a0a4c39508a613fc4e68ab70eb210e2057c1c30392073c0db8153072a0524208877b015d05261988153013a200c0a4409d872a0272015c02b034b071c03dc1c1223d00ae0db835d00563edc2088309065e01161ce8444805707240e1914d02a6073c10581b7034a07bc2088a69161e2ad43bd8b3514762dd43a9874d041e00ac03d804508e6177425b41ef836e0d740d9831117e216441e5409d88a6054c6f48df321aa4174431879121ae02720cbc1ef032e06dc2da835c83df31840f74197839e07240cb841116ea0a14265d187040d0a160a9877b156a0a1439441ef836643240f74149872a37cc1418a0f0e8228e45b98b3315be021c0a441978366065c5f88f590622300c7c94197836e13742b881cf14ee065c1ca8f590a5645fc22984ff052e))) (q (q (ReplayFast.packedGroup 6 0x95e17482a2842709e475f40c38186032412b40c384ae075c09a80fb075631d46e384850186064c2e8825703ae0c54024849d09de0c3c1ff84831896023c142822910ca386c760911323de0c0c14840c38186100c2e84087a162021c5ca40fb84c2096473580fb04c6099400e82f70756084a07dc26304c2023c07d40958a5e0e52047c095032202540018311011e09840d3827918960f9a04ac08f04ca098c1d5801d05ee0254109c213206a34ba109c1371a5d0256047826304ca025400e82f718960fe42a78ef909e60c246c18261000609e40a98303055209e40248de905e6084c2cb83e6855314cc3a14095811e153c131826504c2025410081271df2087c27b4095811e099413183ab003a04dc17b8d2e811f371c3bf848f091a023c04a83e1065a00dc00e813d1d2902560478dc7091a123c3bf857d006e01d417e82a1012a075c00e42a187560fca047cd2b0802360c6e3848d09021dfc2be83ab011e45b40eb831b05420bf4844809485430ef48e585c0811f34ac0478dc7062210046c1803504524264150824d07290a860a982790606093432e8290811f371c0618403011d0a461e48b22850f3b9441e427785ae20f20fbd01103ee273a044cfc70112154a133c035045109768108dee80ef041403b425593c62782016c5811f6e0ab426c802c848b000c15c4237800638da104c19d0551081e1928bca83db0e3424541e7875a366c68f810503ce0be41a790331f25079e69a84e0831f0abc0c741b18ab63912047c48707b50226047808883530aac1a14185830606120bdc01704cd01d62408074812b04dc04a40ad89b23db41568571090242b4685807908ca02b484382f9088105de26b8f6d04123c720a5c4791b41051e2e686650d36125423882ee828b187c372411d8b6a13c208dc2ad08c904662ba8ad1022f448c7e2410b9bb61a5c35b869517f2140c73d8a791d4e42d429140f19b26089a06ac5031af902fe04d87b28173000c16c87468013002414340b58a0609dc34f852081570c944e440a985d2003a044c2910199021e0bd87a680fb000c8e84079806e128a030c00300c213847ac40618216093403c83450fbe08a4111806103f2007203cc07904d240aa03cc10b0566000c5ff4077a2e60b3a039c401029101c665d812080db467c27140698326091a032c43f1299016e2ac81170955016600d8015034500e602e82248053339c52040278ab210f2011c137012e007200fc01f05ee008c1e6832a8047009c01c8b55005228a45a9807d1556008c00f85070da602fa013c027003e2d648108b5509aa06c2013c0270a2900e6014803901120e5a01cc01f00722a0c6458b59004e2bfc1ab805915ae334469586e3054200a402d405980722a0c0148a2900e22aac01185070a12423c57a85f90232444201cc3691c1100a6013803915fd007e0138aff025a2d3c0138aff15ae0164014801f16a22d3c03285f90cae280c0348b57083a2bd4013812b15fd01a6013813115fd019e162820880cb2b5c5558507211d01661e9813116ad00a60148b5306ae2d54013878715fd00e665f8b5480530e040138aff00ce2d52013caab0a0e00a40368b53004e020422b8a8300720d5c6768111028e184c2fd8065169e01640a54065805201b45a984570a0e02040138a8300720d5c6768111028e184c2fd803500d204fc55582f70636048c0998ad718920f341bd9020807301b40138a8300522d4c22b8431027e019401d8039007e2b5c5148b4f19760bdc071846f16b2078405c8b4916b6147c72e872680cb00a40368b5308ae020400f8b5106ee0144555850700ca047463d406580da009c541803500522d4c22b8081003e2d441bb84310a0e01cc56b805900f22d6c118823716922d1403b80650a3a04441c88617028d0166036802715061b2402c8cba80f30bdc60680b9065615e425c83ed07e2299c2a9873f018e44f47c4816504d501ce036802916a6115c0408aab0a0e01cc2fd86131c2901ce55580870052141c039407780da009c5418237168a087412740739892381c1e680aa80db01dc56b8aab005202d462485fb0c2602a4283807300da051c22a81a915060da41cb4073805201dc56b80b51556021c00f8b5106ee04fc02885071906383c039807916922a0c514836917e603c412687a4816b0f341e980aa80ef01dc05a813315e902d65148aab003e2d4490080288157322c5a740a99556044408d9113150500a65aa8b57003e2d446578b4f007e0dd40548b530d922d640f081db16922c9c0f38081003e2d440288029071a1b040bb863281532d5c22f852d0739009e555811b004d023684a8452803f2d54555801f1506023466080d5004e046c57f8067997e1b2200fc36716aa007c6fd8b52803f007c51480b519820cd45a7401f806a0d9c0338d9516aa0be463083191caa1024205837b0c62064c704801f07922d4a044ca290b7e0e64555835706d22a0c044811b08da2bfa044c0711556008c2838de2804f2aac013808915ea021c0998ad680ef318402cc0e316a9009e5aa8b5300ee2aac013850700b228a40548b510bb235e2054c059011a3304364405996a601dc5558507006232fc6308aff01c62b5c0558b4f01522d4417c8059004e332c63783571c0101665a98077070a2aac0138507028a01620f3c13d169902a61b7803b00ee) (ReplayFast.packedGroup 6 0x35b20dec1911c9609b4025800f037a1c5c0ef82d90de5077e7288e4c837b012c37e855d001e013402880bb0b0a1b3c33e8117096e1c3c67884250e120e9c024870c814716fc02581bd014613fc38b800d002a1bd40018449022d028e38e81d90d9e1a9c68180a2837b077c38e81fb01471c5c02581bd01461bca0fdcd81063e340a0efc713037a1bcc02581df0e2e003400a86f500061be4168870104c216dc25b8d090e4a1c3c16f8e8c83bf06440de86f305a21c047288e4a83b3162402541d788662fb41d38565064a19da025c19105b2012c37941c98de606f616c819083730af438c404b8e4616f402541b1814a24b2025c04b0dea000c16b86f88097012c84c41179c9a1be2025c5b5009503260fe80c8809716ec031804b0e261c840318117034f1c04168819180061be208bc4b7022e1c12025c05100961c4c0c8865f0e4233ec38241918e1e1904026805108461c9208bc71d022e1c920b8c09f0e8d045e028804b009e1a9467d400d817605c4006838503221622006cdcb12b6124c2c0800f022e053c05d802100ea05f465190e103163dfc2c286cf0d2e125423883cf001a154a08bc11702e2090c2ae80bb070a16140c8c6cf0dae1984348836120b2014c09f812882e3005401081711011062e8b08e552166297a0b8c0bb034e16040a78021092601d400781711946438477c8bc709e613e448b8f5f05c6249c288891e82fb0ec41d683af0046069c00e41718042246a0a7c021001e053c6ef8915111615741c28dcb0b0e24c436786d50cc2051c1ad91791269053e6ef892c81f712dc48c8cf901f62fb20a1c8d7023f0b4408cc0031071045e00189e481f703d419d81c881b3000c7744095989a1b5c348843b18421b3433a8f5f0dc208f42ab83d7036241343218323045500560018015012a082c7a54015802a0b4c16b8003105d005606c80fb0416160461c81171886000c08c8015091a05f47b88021048a050c2bc83b505ae047c4d0918721ce1d1a0a1c20b189a1b3c30f8f08823303ec1058c39022e0464249800303ce0c6c01a8129027e047e62686d70d220b5c41e8d49107504660108311082a005c3f441178006025407d820b1872045c16b88630dc20b7c08c82cb04c23ee40108fac8233082c07d82d7107a30e408b80f5107233e441d4117875a05f408285db1f723e2207dc0950416000c7a58e751f45025616b80d9012a162436b86910daa1734001859b05b6082c30186f90dee137c07d88350b6e073452e810d1c9e217c894823121a6050c10b85ef1e820a3207dc003041629dc01082eb029e0e6a078c5211fd6116206cc00304163d6204ac00304ed024e23c86490355021e43c886710b20fec4284075800a0124001808e80930eac043812700c601242bc9187206a0ff404a82f7234901260248087024e018c6218c4b000a09140079187206a3cd404a91a505ee37c413d82cb1dc50126043812700c6310c7dc80491b06312c01b800500ea303412280950b8239541cb84f30a521112043c005010e024a04acc4b1b0600dc31740939896003c62182450266327408f8cbb141e1dd2043cc4b188600141228d83006e170404880870126005417c82f70c9a025429480490889024e0d3831a810f04ac2c64037800a021c01b80d901e2024c07d81332132069c031821d00ea442c106810681f703c40438005006e000c07d409381e2021c00280370006024c07dd187206a3cd48c78118812703ec0788087000a00dc06c85750006069c03a91911f16024c135818b03f6088a07dc0f1010e001401b80d90aea0eac8a6831100c6305c00e812701260a82078c037040103660018116806f021c0fe91670aea03c416381d9006e3e5c19685ad01b23372078c08703fa03c469482cd0a9e38e2078c08701e23e9407d854f02e20be428540fb81e2021c1d584471e0103c604381fd04063c342ba83ab182e021c2a782692166142a06cc1fd0266032617682cc810f16d4002800f099621b426585b7188616e400283ab048a03241ce80d907920d4404383cb230e32fc4e640d980c60dac18483548193132c2db85b9019216341ca40c9899616dc62185b9000a16341e48351048a044c5ca40c3994a08a2047cebf017646b2011c01b091e07ec083400d800609aa005c01d1f124412002c0050016030c07d808f0afa0eac06c40058016064407d8dc70afa00340db80c9054604d4002400d81f64662005cc43001603ec047857d0756008c1118229006a364c71481b70019008e078800b043a06e401a80fb0afa0eac6e38d6f1c5203240eb802301f6371c2be84bb026a0a8a078c3ab079603c400580fb1b06312c04782271b8e15f422181bd036e15f426283ed04ad06f625c8c650fca1702078c00b01f60eac6b7827f0186312c0788227044606f48d28212837b03ec6e384b10afa0eac1888e2903be06f2078c00b01f6371c25883ab0c02312c13f808f001a4664133831101e2019c7dc821281e315f40ef829a801b15f406481d700ce0a8a005c0fb0186312c047800d09ba0934111857d0756371c6c9800a801b0034184832d001a0eac2be8309011e030c07d8dc70922364c8bb8d8302a600341848311009216340788d830186312c04783030ea6377471640f1818603ec047857d07560bcc6e3911301e21242006c0c301f6023c2be800d1b8d)) (q (ReplayFast.packedGroup 6 0x27ac46789cb13b611e4129810e81f315ac2b989730aea03e420783310b6e272c4ed89eb064a151c21981d70676045c5e640f98ad615d42b980f9125a147420780f306620e341ce8bca81f303e42ba856b128d03e60ac856b032203e48cf819a81f315ac2b980f912e507262a38549140a16bc6924191800615ac42341598ad6000c79c4155995a0642070c9d11f7e24b206ac003009f135c06a902b009d03562a78e6c809f013c26b89d506f6093466181930a9a151c2418229065a00d41fe80a982723e32027c4d71cda013c2a780a909ae16fc2dd91ef049a064c06a822901c2444c7cc40a9809e153c2db85bf107a16ec8f7806105b21fc43f987f50c4e1faa027c04f0906135c4ea8f2d1c5d013e2a7847f0a8e15345ff85b709ae27542df83010b7610a428d82e9015206ec0274145a0562ffa08ac6cd17f21b3c35392071d6635a475140e18256038206ac30f081d02d624081fd1a96331a02dc05b126207241bd808384f624d406a8915016a031449b85890daa173436786a70392016c498892f028a020c4968a5d09f2000c41b82d111aa0454828893912663c2c8c081f10a7a33ca0a2c0d5018a24dc2c486cf0d2e07243e5827902ea0b546c088d51cce096c4994083800620dc13d8935016a031449b85890daa1734141870705a23ba42dc8939022a35f42908bfb1c2e08bc0418154822b072402d893104f624d427c84fd0509035600181c901aa24bc02d828e81ab20dc06289370b121b3c34b81c905a2235473380630936370c0ba8a5f1265031602d8931016a000c15681b71dd20cbc09c8f3e80b7072413d893500b6140c49c8003106e13ec49982570169016e062805b125e02d406a8937022a08247744115818a035449b827b028a129405a81150a2607cc156820516d9045606280b501aa24dc0a2827b00b602b449740c5839202d413080d5126e15c40a2893904f6016c4978935022a363c37286e90d4e1734062893302b2148a062c4810189056611f805b125e09ec49a887303e23c1a08ac0b504c20b7c68482c9126607c423c84e90d4e1adc0ac822f0229056613d85231269045605a8283057609ec49a81451272098416f8d09126611e416481f109d21aac3748ea705ca192c35386b70e0e18540418371042d03560a28939016a0a0c13d89350e0e16245fd86d505be173406c82bb04c203544058d090592045449940d59cfa03547b3822f048205561b8815905c905162da893704f624d42c486d50b9a148413d89350b720e34496405b816a0a0c13d893508e6000c41b8155126e16247a082d70daa17340a2805b0a46148404181ef045a307a0a2c1451272000c41b827b126a02d416b880b09f624cc12bc3bd1dcd055614d814584f624d428184730e0e000c0a2841f106e3a9c16f81550b7a24dc2c4805b01aa0b5c36a82390b9a095c7b34155816a000c49684371cce3ba46f5892a816b051c49b85bd04f624d40a3893711160a444988567125a0e3406c80b512520a342188469053502d613d8935125a0e340aa892f028e24dc1488931016a0a6a146c25f04f624d4496838d028e24dc14889311b0a24ac146829b8b6a24e2146c43721e905560a3893711160a44498856704f624d40aa8915070e0a3449c90bb1aea11a435f904308621a4414d892d03da10dc494892b1b0a1f2c15f82d90eca0ad441b429b828e16f449b41558392051c49b888b052224c42b3827b126a0a3449c829b02aa16f4499892d02ba0e342348929091210c42b7916512550a6e13d8935052224c449c8503028e24dc82182f109b242b42898bc2851b3b7c0a3c00f0392000c0a3828d125d051e13d814712690a4613d8935052224bc14d8937028f222c2ae8021122a161436a8147001d0a6e2da800304f624d42de892d071a0a44497888b1272158c14d893304f624d441b82d710160b4446a8e6720a212dc27c8f9f12550a6e445856304f624d41c68475201213f42448ead086210ec495833b19c224a2148c00308690a16828893284f716dc0e4827b02ea0a140c9892e84f716fc4968939052210ec4948437125610c42dd893704f60a6c007857d22c90a6e17e886d04f10a462dd8003106e24dc13d89390dc2385c16f84f9217a31f4773428d9dd239447334285850a16ec49b428584f63d04498427b800616dc41b827b12663ba45008f2884f73e8c26f893906f624bc23a85bb126e09ec007817509a606dc126912084f739bc49b41f383e624ca13bc31300a909ae4b68d5b12cd03160fe850b02aa109c062426794ee467c735426386f6180a12ccdeb14ed056632582168097012c0ac410d8096043212bc04b1921092602582488487012c641422b809617aa10bc04b0bdd06be02581ae8427012c64a40ed941e03b43ba420d882e001420c406580ca25b20fdc38d10a5077e82d897e83b33e6443a41c980063e8a0dec5bd129506e62da8956834f064c25340e587c63f1a044c0e5011106462bc8dd4822f16bc279410b8096042a051cc0b099901467df84510d1a3452027c7d316ce25ca026c2d10399012e0c88e4b039206f405187210096014402781d90d9e1b343538bf9009a1c94275871d034e0f8416f8bfb1cf606e2026c1d90d9e1a9c33e81bd01461c84025804d00a2000c08b8261077a3c2c8c0871d069a07e43878d030e3233c438b8709098e) (ReplayFast.packedGroup 6 0x140c28c8bac8067005401985bb12a601cc4a7808912960e342da895703da24ec2b78ef70b2612ca044c5bd002901ce019800306f63f4a019c033002a01cc4a9838d037900ce019807312a500ce00a894d0b6a255c019888f0156253c2b680eb127632c44a88487018a1da405884d50b7a252c2298cf517c22ea40448af0818b2534075893b0156253c00a85b512ae0c1c0628d23037903ae075800302da20ec16b80f3101d03ae6258014806703ac49d80150b76254c019894f0b7a252c0f681b881d700542dd89530066253c2de894b071a03ac7db85b509b2255c53c894c81d7005415685bb12a616f44a5838d0066253c001883b080e10043b480c5014a02ac4a684d9157102ae00a8a79037100ce00a803302362532019c0151fbe00540de80150926000c22a838d015624ec0bf80c5060e00ca055c38d08aa14742498003002a05b41568f05036e13546098b9f00663b141ca8cb701d5024e27e90c080e716ec00a403389aa0ab4039802a802b00544ab85b70065001e031826103ba36cc06180fd05d2001a00ac16d012625542cd80330b7e024440780151299024e04980ab12990566031904b02b216fc1064159876e4702055c0ab12aa00cc0b680bd1b96253a055c09312aa03c44a6409392aa01b40b640839ca2013a019c95502da02ac036803312aa020c2c486cf0d2e000c4218dc310dd00ce0558955010605b40498033009225344a8911d1275024e4a9895512ae155c041800f0b121b441688092820f06dc2bd91b2812725344a888d909fa098404940ab9e9a02aa041c953034625540b68107034a06b462686cf01560b5c40781c502b206345fd8ebd0dc2020c27c894f00924144168903c82b3223c4aa82df02b232a20e2c0ab05ae203c2248ee0835b000c41d816d12ae0b5c40780c91dc106960d1894c820f05d44aa81a3015625347a082d7129e3b8440784870a1611240fe82f90042041a0d1c00312aa05b40368fd283370c3418782dd1d7506462408d8b020d05fe69181b882db000c0fa415d850602ec00191ac82b3003c0fe82cd058e03f413c414f8a0230e20a3c92d0e6220f2028c43700a1049e23f856d061a06b47c4835d093e0e4a07cc6a901b30e8c34c40a789fa024e35486e7203501a62db803300063a7c03480a70066000c7518e6b069a481a034c5810066024c01980031cd600cc00180691eb1029e04380a708fe0364288817f1a4e3ae417f8cc101f207fc0f48117833209da07cc0a701b203e4268816c81f30dec05340d9814e000c13140a78066000c8d680330006377c73340938006023c0498f588067053c06c800f028e03e42db85810066029c24084a31a021374189830b05c216ac6938367024d00ce0a780d9028e03e408b8003185200cc0d1830b01f2051c614803305da38ba0a7c0d901f2045c0a78147014e06647d6414f81b216e40a780f9022e000c02a8fd4828f03f407c40a781b216e40a780f9014e045e00780c981fa032207cc15b00da16e406c814f01c3000c8d440d98b6e038406c83bd01f2000c7d18ddf1fa903e60708f0b03fe3c8c0808261010e0df46b8805481b3000c133800301f2036400185b9022e0a1c0708ddf2352162436b86910daa173400191b52252297409f84f920e6362c10f8128822f000c02a80fa821f000c07c40e181c201b40ca40f19bbe016a070c0030b7216dc07d918105d6162436b86910daa173436780e101e224d433686971c32370c4eb40f1810e350c078892c81c3000c2dc85b701f6460417585890dae1a4436a85cd0d9e021c070896901e30e3407840fb9dd2377c8d440f98b8620d2079d19f062d02ae001883a814f000c7ea4093877a39aa043c5b9012615dc0a385770126053c2b98575000602ac079851d014e03e4043887681f3024c2aa85870d9e19b470c80930aee053c05382d905a215d407c89bb11fe16c43f640f9812615546d240a78006155404980f30b0e02ac2bb80a7107a0c8400740a78156024c001855501e6161c366863f0d9e19f43368577001e15d42a580f907863d54053810f05a20b5c13880fb022e4344193828714da204207dc91b0f92234c07d8808822f1bec1938890821f24f448b870b064d03e61d0893d038a245a079c57501f203cc1d085b7128903e62db81cc81e7024c07985770aea3e1433683c3014e16dc4a987d905a216c447140f38746155476940ab8aaa024c2c386cf0cda15dc00781c90aea18d2049c56b0ae615d40c8809301e60724087811701f202ac2b58575128e15ac2b9897308f2094c2aa8fc8815725cc4f489c901560e3432840f9822e024c07981c90ad615cc4b98575125a03e44d141178ad616dc4be410f812606442b58577039616c40d240f38ad603cc2db89eb132215d44e1892d0ae60fec4b940f38b6e03ca07cc15d136903ce2b9856b0aea03e44c289b90712408420780f3095103e607c856b0ae625cc61686710ca60f245f340f98322024c2b5857505b21fbc2d88902812715ac2ba85470b3626a404980f91822268c4df898d1f5e0f044e486710b6e19942e682ef139503e6049856b0aea15cc4b985b7081e0cc41ca83c9040d024e07c856b0aea06442b989730aee155404985b7021d024e4d48093138622ec4f4832504a618f2049c9a9022e22c44e482530125045e1c6815d136a12d44ec410f93f6)))) (q (q (q (ReplayFast.packedGroup 6 0x19c41f4093800600347ea40919c320f0400a839f0749019e2c08090809b1b4400684370c1a3ac47ff804d0092262419e89c4809b26bc19e8982800f0034030800f002a162413080070d9e1b4419d81451f7e3ac40c489b0804300344ac401394e60052006c0210b121b3c34b800d1d4a09e2006c27d02ea004c04980f1001a15242a881030a9a089c02e8bf1036605ca006c09301e2004c2a881f1098609fc13e800d020616240788013075a0054049802102fa1b3c35386cd075615441cf804d08ea11cc42182d11936010c053860d05d625ea026c4ed108609bc021855b0c8d004e08180930512008413c80130892162436a85cd0d9e198434b8003001a03c424a8ddb08e2473417780bd2369004e2c486cf0d2e024c010828904f2000c006804d002601747968fb91b86376c4218095047e088403382d1014f25bc08388e0812b162436a85cd220225da026c5890d9e1a5c0018dc31086372c010849321c2326c19f896e801b03a401080f1092616040498075001a0134007858904c21b3c36a86d10d2e19f404a8d81014e05d413c89271e46460407a8015221213e47648431188a245a04ac0211242013624980ab00450036078802101260454026800d017609e42c4800502ea1b3c34b8d81124616fc49389171242246c8d883e0801b008449180f1012601240268115004216fc05e800d1236010c493891f04c23d7c08785050129013608a80f10042013408c80bd124e247c3168c4c812b246c04a801482330084491404d8042046402688f2823302ec01080f1012604542c486d70d22001449388d30f92245c1688835054e16fc3b18eb71235045601085b71245043e1d685da8207124c01140e98042043a053c557014d00de7e88014804303c407480930b121b3c010911502ea03cc34b8dc3006e397a079d17703f203ae184841481d3162436786971b8600dc64d8020806f0a2404982c7004209b4735809301d20084136806314be00dc8da40e9804209b4049824d229a472c73540c59cd609841598114813301a477640218b121b3c34b80030042370c4214021800602640108e6b015711240494099812600841db85890d9e160401b81cd02b202641dd80151f7e09ea04cc24d229a3cb404c87de806f024c0318021076e0d5c10584930b0214740558069006e16e40af91c1082e137407483a9019e0e2a055c51d0126018c2c083390b8102862148014812f38ac00a409380060e6c0018a770926008c2c486cf0d2e024c04b8a0b1ee1024e0018f5914ee118c00a85b90125025e00680031eb229dc3638097080a005204bc00313ca003453b80931e6233e2049cf4b189a025c53b84931b06024a04bca77001a27942c48261086e1b3c62986970a81024e363860d04c2008a047cdd7002901e604b8d16808702842dd808f00f2250c05080c5008624fc23a89450156024c48b40c58b6a252203cc945018a02ac48b80a10b7a24f41c4811f11ae07f425b80c9089225244468a6d19ea158c2a784f509f230d2021c0c5008601e4728814280f303143e6899705b2091c0ce88388087023c0a180ab122e2514075893d0712250c05080f300f2250423c81ab09f6010c35b8ead002a1a9c19d84e903e201da03cc47f099e437403c8127195a09ca079c0ab01d60e5448b8945127a0e244a180c501420dec4a084fb174216d428940eb8b7a0282055c0ab018b203416b81188157467c04740a380c607f40bc8a5e8143251c051893f01e2028c050893e8147023c001883905ae01b440640a18b0204644a380a11bba250a050c94705ae203403984492371023e3e6800305b220e203ec0a50a7e09d2039c0730006008c03e81931eb102260c9807280fb008c03980030326066c53b406f861a43940cd806f02060642039c00f00e600540118055094e01f48cf80031c1a3e8a039c0230902129c0348d0b00aa01f48cf807300060cdc1a484e520d205bc044839f076622cc2c286cf1a7e1ffa044ca05095e0ee203ec235004501ce00780230902330c01184d70046342c039802300fa023c0018c0d014202ac27c80691f2a16fc0448587002a1b3c366866d17f2028a055c4811a1614ec70180aa814701a470c892d141a207a050c3630a5e349a03ec02300aa064c03e408f8046069c03ec0230b0216dc03e4073830e064c0cc848121e6143c40e82f91df207a466080730145008e04780bb00460034158808f00420c5a011c015004601a402d8e190ce61b5c6268bf71139008e047800d017602840018022814310241ee815106a62fcc091813708dd008e0478015001a02ec0078581048a00840508023230e05f41e5846b21c246140c591da814300346c18f830b061b3433a80c5092e00346c186c701420f647a540c58b720032047c08f0006224c0ae80c5127e01247ea40c59126157406289590006161c36686750d9e19f40ae808f001e03ac00a81e7235103ae21983a717da3144321833b12ca43cc4b440c580063f54047889302ba1604007804906a616fc49f85b9230e09143b6896d203a02c4310846715be23741458806811f000c2c08069001e24bc0478fd5235212dc0628e0b00290316626878e8157074c2224089890201e4685830b069213940b1817b003901ce7c4902b1e2100ce0aa8395195a247200ac0150b76254c039894f006616d42ca859112ae) (ReplayFast.packedGroup 6 0xf84055833b09f2009c766842280d30cf42118efd1f5601a4024892c80db02440568014807307f403e852110be13e411f80391a19008e011862f06f6043c01180831ca2012c8cf80ab0112015423c800d050201b40218d8300b5043e0118083012a002c80b85c080472efc011410789f2012c23c84e900ca019c3568055020e199c19e823f1e1e33ea011ce510006020c025804d021e008a089c33d00a9043e8cf80550b720dec055847900ca019c01b84fb1f5e139c084c05b0092010a076c33d00ca026466a868100ce19943584023816a002e04a80ed00460054182800a820f04140a586a70d6e01942928066820b13ec032400b9f72002a076c09501d9040e031814c81cb039400a40fb94aa1e7c50f40f195162dcc10c8b3281ab054c12280d48037006c1e5401588560052076c42d0029030e2178014817b042400a40b5889e0052056c44d00290256082801481230ecc00a40778b7602b2039c16902d501b623c855f02960cf41d186a91fae3abc63440618b6e16fc0304057a1f2359c6a94053800601ba027cb0b0b2e2c6a012c44b002900262db8009004a16fc00180c2804b03b40128057009e12dc32d9160809f3c841014025a38e3ef4036400981da3c7c2db800301e203b42df82df0012009426b80b4804b003484880ab000e11cc0ba855f093201b434a84b717f201cc2d1400982ea000c07880ed025e0b7c025804f000e01b401280ab001203d40828091002900260258009001a0254634400988ea01dc19d812518d2014c6de8008804b000c03680ed004a04f4729402581e2000c0ba804b009e001c00a802501ea024604c805507460cca012c00300da03b409782cf004a0174090407d84d20faa012c0150096000c027800708ea16fc0ba80f101da0b7c12882611f1209341128053004a01f419487fc80fb0054048807d017a3662012c475004a0022078c003025e01b409a8bd481db04bc16280ed17aa03ba076c00300da07f402785bf0b6e03b2041c4d723e2020a053c003014d03be001806c81db018418b40c380da018602480ed00c6029c030845317fe077406180ea81db029c024805500ce010c074c04b1ef2005408280ee81c3392400a4007800e25aa06ac00701d903160038774817b001c0fb40bb800e0c0a055c00712e5029e0038ee28133001c49b4095800e044a049c0070791024600387d28113001c4fa407d800e403a039c007122101be0038f3880db001c75f4069800e270a033c00712c10196003897c80ab001c492404d800e211a025c00712f100de003889a801f001c40d400d800e2602004c99b000f00240038003001a46b40d38f588013001c001800d0012003c7ea91a901e6060c0754023942e005200dc3ad0029003e004830f000d002600480070006003c03684a7030e01ba007c0a70012001c0398449000600347ea800700e600242248003094e02ac0374009801e001c00483ad00e6000c006852b2351003e0048477000e000c03684a7030e4392004c00700e6000c004806d094e061c0cc8bf1001e006c53b802184c2154a00dc00900da001c03985890d9a2fe436786a70006152c2bb857b1e1229dc7a58d691e55003e00384a700da000c0b34009802a003400380730b12000c7ea91a90092098449f860d001203d4791896c8013001c03985890d9e003400191a904c23f54024893f0c1a0e9c33e8cf9084a25642dc8995067a27c2003c007012201b412f8091000e00240c985890d9e19b402a806d01120dec00d8069000602946ce80c50029002604880070b121b345fc86d50b9a01b4011820b003601a400782d901260a94376804b0122001c0c985890d9e19b402a806d00ce008c00d800305b2002439b400f800e02440368067004646dc00d4007804600343b68021000600348d6801b0aae00dc62e8015000e0244034800d0b7e029c25b8105001e373416f826b12d100de006892e800f000c0068021000e46b2010c069001a25b2003c091001a006c2ab8007014e12dc00a8c5d125d001e62686cf0006001c07d8091001e31340108261009a00da003c091003601a404c824d1b6645340ba807d18fe001c4964023812201a42c0802303260224033805500ca06a42e081d1099239b2032c0430b121b3c3368c2d00b5008e001800d235a019400d82d10122003446e84490045019600d82d100d2000c00688dd12da259c00782610aae313415586cf0d9a1a9c5fc8d6912ca06dc7938ae305be24fc3708d53086201946fa896881270244036825e8123065404980bb0b121b3c33680910126120404a80bb0b121b345fc86cf0cda000c2508e19078200541cf8d2d22623d648128a7681773ca400d409580d23d2400dc01b000600348d6801b000639ac05d81930b121b345fc86cf0d4e02241bd80950006091c13088431ad22102033c19321de019a05dc01b03c502ae0ff90a8812b01a400d82a480cf03540bb401b80d2006c04a800300da3d2a00dc003012a01b47d1801b1d06005200dc0950006019c0e68069003610c473e8e87108602ac27c8003012a01b42408a051a4e45bc78440ab812a019c03490490037000c0e6801b0156210a00dca17022e0de400d81870a86130402a40ab989a1b345fc855700da000c26f8d5305be0964007409181220152053c00d01c10256001800d107d019e0018069001a)) (q (ReplayFast.packedGroup 6 0x1a40168025073a01d40a9804d016a146400283cd01b206ec8c3812f02a60444095801f009a2e0c57b8ba715c241b411c808b06e603dc10982bb071e0852016c0b500d201340018331012e009428c8131025e04b401680d9037641b45d1915b0089025e0128003005a031c02680ad016a0cc409781310256025c63088a901c2037447d40c7825e04ac8a282ca815b01a4047c0250739008e0348025073a008c06380b5010b318412e4023815a023a00ac0dd1889002e0328f6d016a002c047854b01ae06ec0128069002a0b2c099839d205604ac0639021004a2f3c83681d8802b04e4032808f0a8e128c06380b520420094034804d00160e740118c61019e01d40698519027a152c06b8f6d0376152407280151ce604bc27982f9216645541b3808517220dbc5b28aef14fa2f8c5f0823b07a6090a072cd6b1e19035e032808f0a8e034c0ad400781ae0cd400340e194a22f6a06ec4331ea10366897804f80ca061c0d04007809e001a06bc293000d003e00780068017002c00340d5823a001a016c02d000d01de03b800681a7426c00340d1833e001a064c18f000d031e0a48006818b046c00340c3a15a001a05dcfb7000d02d66098006815b162c00340ab881a001a053c407000d02862c98006813f163c00340998ae2001a049c56f000d02462b68006811f166400340898b2a001a043c40b000d020e74c826680fb0adc0034071800601f402d80710d1a19b403a800720620f041e38e19073e0adc3a3809f0f66025404c4071800e021c2b78083000601c403e903108ba116409f8431086e024404783f7080e0282043c08300b6348c021407d800e01c4053800300ea2af4574808701a603445db8a43197e2c52038c12d000e02ac0538003010601d403e80ad00b640c404783a30112033c09980931a4204ec19d8b2117b6035c2cb807101f502b609d8bb880fb01d42188437011e40c403e8b168157001c041845500ea037415b80a1800620dc04180a10e8d029e0538007056e01d2053c0031e6a20dc04184550e8e054c050c7b30282027c5504099a06a0052044c089000d024e25e805a811301d4043c2b70e8d020e0018025107901f600382ad056e04cc09d80e480eb001c5cd8591173d01be2c8800680d70ab4003404b841e012a034c5bb000d019e2af85611281019626c80068027004c1084061886e024202bc38d08f50156003856f086210dc1fe8d510141014e0d8883c809b16d4003404b82a61d1454f4049800e15b426791d6806f00dc3cb87a2806f10fc01b4045928222dc21d88c8806f10dc3c9402789aa001a012c5bd000f014c00380a68047128412e4013886210dc009401d866a1d3c558400f855e16f42dd8045055e0f94645400d8d6e1ad43538bf900ad001e00380ee800b312c006800500e90036001800c800b310c6258005048a312c0078d83061e00740498395173d003e6258d83061e00740498395000a310c25080c500460914024802519760784078800e804b2acc4e68a3901ae27e200ec4d71a56100c18a830d1b06312c00283ab004a0fbc0638d17003a128c0b28552804b318431880d4804709140a980bb16190036625806e801713647db4005989600140294009803a0bec8b64007800e2efc00440078012009400385a70016040416282c30019002e7448007801200942d680090b7200240138003009a16dc01180370016001c02a833d00ca019c02d83a30d62198c349866f078a360201bc023000e009c001804d0092038401b80670866010a012c027001216dc02581f1004a086c10e85b900d60184034843100fa021c0418094810f012c012821d00c21814034407d8862009c001804d0046001c0248037012a1812030c04b03e2009410d821d00d600242db85b90046009c26f8003009a152c2b98575059602ac04a8061020e0222034c04b03e2009410d821d00d6002403485b280d700242db823f0046001c013847501e6021c03585b309f213a435380650d6e148a035c131025100960128009004e137c03585b90b6e0e72012c0270012000c026802300d201f40128089012a0b2c2a880b5002902262db80890b6615cc08280aa8113001c218803788ea00dc02a804304a60cf42b48412804b16dc02485b919de10c4012808381da015203ec04b03e2008c003802708ea0024001804d09d21ab4341808319de10c403e80248107008c003802708ea012c0f884e90d52137c0048003009a00dc02a80431fc616e41d0806701d2016a03ec03700aa139c6cf810880d3008c003802708ea012c0f884f909d21a9c35b80090b6e16e4033806514ba0152030c0090b72008c003802708ea13a4356868301ea02540338055193e3eac084404b81fa0b32013c0090192012a004c0fd001100368bb86cb0fbd002680981030046001c030804b004e025400685c100120b346e682cb03e215442a5854f0186005419d8e9b08623d7467980ab0d5600dc7ab86e90ac634c2030c027012a07f416680090b81009e013806900c207f4166800900c901860818027001a008c003804b00fa002471e8061022638f402682cd03e2373423a8cf3006e03e402d407d80ca01a628e85c0804f170407a810300aa00240068023000e019c013804b08ea01a433f86810d5613b40f88d070592013403082610132036401b4027886e00245008f6f18fa) (ReplayFast.packedGroup 6 0x8409a81231cd50026003800b0022033c141800914822de459c80e315ce2aec05985ff18d607bc00f81cf1759002600a800b0022001c04c8283001228f40f28a3106fe08c400c80df052a0a5c5108301146a01fc05782170c960b9a00cc00b0022021c0678a15007608c41bf80070506408418b8a3707a602dc2fd862b0456281c1b4834a80130054003809900160044043804700320024018801d0416004400580e300d200cc1988035039e008c01e824916ed00f601d803f15b900d60038d911caa13ca019c0070132398c14f82c1053100c600c82230013004400580e7008e038c64780090022002c0738047000629dc1af807a8013001c04c803102d23024711826106be0022018c0070132364471f802121d100660088015003208a4005804701c6001c04c80311812298c5c283e88063001c04c800b010e00761308cc88033004400580e70252000c1108f58802b001c04c800b0022019400790c701c6011c251829d026a01e2009c15300061d340454011801600440348013082200541c685cf00e9005e5858b1107a62b2200ac013001610440088069061e01b2009c00b08220044009801100d2011403280d48027001c0328099001601dc6858261093d004600380030055001e034800b00de004c0058007014e04cc00290db00c1001e005801101560e74009800b002200c406f801900ca00cc2c6801d0006481c009801900ca002c008801d0662005403a80df0276013428c8007002e007c05580031bb2115c01a40338016004404383168063093c00c80650016004400b8087002a000c0f280591d1d005e00b801d804e00660058011015600541ce8c8b0889005e008800b010e03640dd40118026033400c8011002e02a48c38200802b004c0058015005a004c00580e3026600140968cbb02420072016c06f00150076009800b01c6018200ac0e321b1004e0348025073a004c01683cd003a00c46608015009212fc6938193032900c60098065003a005401683cd123a012200ec02d003a009404a80750026005401881c100ca013403480250a32429401e4031802600540c9806500d2013a00ec3cd0661005600980651a023db400e800b002634040328f6d1182128c0188025010e01e407a8d17005a013402d8c2d0cd6190400a80bc805b004c02180331a0200b2019c01300ca010c00580a700d2064c0198c61009f093c0b04033802606640328043012600140278025000611fc028800500d200ca028c30b010500b60098065000a013c00580a7003b06ec8c440138016004c0538043004a01cc034801d00a2002c00980a700ce00b4029803d1a45014e21d84ac805b256c68e8958803b007402d4013802601a40398051004a1dbc3b5876d0ee60e3453c4013804a0074028800300b6004c4ad895900a61082009c01d00b60094039808f00d2014400980a500aa00b44b8842112d100b6034859b00060e3402b8075005a0e52045c1bf153d004e0018841107e022c42280570026025e1c6864e811f009400e841100150076034801d0016021c002807300a2009404780430ede1dcc3b5832507bd023e00580870eda00760398051011e04bc0568075000a002c198859b026200740348519197e2adc3e0859d14810256034839c811f283c005808718c101ce02880730086023c0268974811f001402d800b014e000c047804d109225b40528420811f01343bb407380a2002c0018073011e01344ba884912da1ddc1298473010e3f2c02d408f912a1d5444980871a3a016a039c073009a2272039c051009a02c41e68975064a0cc456e4061800601cc55c404b8016000c00280a700950146034802500c2023c03480510399022e001839503f601d2028c061009a01a40128003012e3a7c8da8fd911320614129805100db0e54491838500e901464bf88990ac625a4051897708ea022c0288fc9012a01b4021409780d20094030808f871a008a045c0eb00b501860268069004a000c41e89631cee0b444ac89e512be236c030839512360e1c03a406192be1404051895c80ab018402a4045808a258a039c09b017e05c402d404584aa140c4f3402d92ea25946588f09239a481c051896e80170094034800b00470e7403a400b801602d4034804d000600b4012803d004600d64b1883d12be1c444ac889105ae042a011c04d00d20e344bf8035071a0e140268069016a00b40128045007a0014011800b0006157c491889912d2211402d81df04a611cc16b82d90a8a20643ec83a3012a2f52022c025016a01a401e804d005a02d40348b83008a1464606915a808b0bc403981ba807b25c41c6895a806b02d4810838100d201345c680ff174a076c0e7808a805b02ec05a802d006a073c00f803d03b607840058283004640845878081008a0dbc5ba8b35045a07bc312822a808b020401e828316e22cc411681ef0c4a0e0c5448e5517160db4115403581fe0602016c00b016a0e040118005046603248978317005a03fc02280350dbe2e32022c0b50702002c1198023019200148978317005a03fc1b58d51171900b60188cbb08b5008e034808f005a033c01180b500ea011406d81db039e007c59a8ae102ae025c19883cd0bfa04bc5c14097816a01a4026808b8a32092a03dc6af187100b601180b500d200941ce8075005a01ec0e7804594760cd46068b8c805b))) (q (q (ReplayFast.packedGroup 4 0x3f62003c06b000301340128007000200240058009000201a400381b7004e44ac0f5800f068e3cfc13290e31c8636341278ccd05fe1f7a007c001000e000c06580c50055002e013800e801300040058009032e038c0738007036e048c09a8fda801301a41ce80690012000c74f400980ea000c1c68e788003002c00480a7000200bc0088012800300440008013805a28fa000c00b0012029c00b9189001600240538005002e007c65d81e100ca000465f81290032004a000c00705062ab4000809d154d006600480690096002c053800500061d2c0a384db012d005e0e3800b0012029c65d8003045242647ac4015814a016a008cc0d00220cd404a80748023002c0378b908013001c00580110012010400e4009802200240348519000e0264034839d00ea033c098813d018204dc35e829d04ca005402383e905f2023200ac007050629045108a35142a28741b98081047a18ea004c00900d21462004c00700d2002c00882830012005407181db0382039c00f8331073a429403a894108c2005c02f823b010206ba00ac009000e00440078a3d148201940e181d514620064003801f045a290451e837f00160a0c06f8a2100fe06bc81080288013001c00580110012005400ec06f001d005600380990016004400180e301ce071c6c88e3f0532) (ReplayFast.packedGroup 3 0x20f40268007071a21241ce80708013003c5624005801631840028007001e002c90580090022284400b804d004a003c002801901c200dc00d4019800a0134012800f07ea006a00bc0051915004600b8005001e0004012801100d20e546458db72381005e002800f00020094034839d04b90026000802500d2003c002800900160e740424013800e1d52000c0a10001004604f80008013009c004800f81120002004c00100fa02440128153001201a4026800f237a0f2c068805d00c63bec0be81b521d5003e004800f06f60c5a007c025233e054a005c07d000100260128069073a000c5ee802500120e344f2400980d2)) (q (ReplayFast.packedGroup 2 0x1d8a007c007002500260038003092d00160038003092e001c11b800f000e1db40028009009a1ddc051814f0ee1001600180070012003c08887470eda1d8c012876b000a016c377818d0d1a1adc086401187123ddc01c8770801f001c3b94009800e1cac05c80078006001400380150011001e4228005004a) (ReplayFast.packedGroup 1 0x690002002c002804d000e000c3a387770ee6002411b800f0ac639b406182d908e2153c3b8872b001a00948cf876b0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26448 : (runProg 6 (evenMask 217) (s26448,get4 s26448 0) p26448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h74 h79 h84 h96 h98 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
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
  have good : Claims4 f s26448 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5208,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z6713 u74 74),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2271,Z3430⟩,⟨⟨(R u7 Z343 7),Z5420,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z6955 u44 44),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,(R u121 Z2538 121),Z3738⟩,⟨⟨Z631,Z5556,Z631,Z631⟩,⟨(R u65 Z1700 65),(R Z7419 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2829,(R (R Z4371 u32 32) u96 96)⟩,⟨⟨(R Z890 u20 20),(R (R Z5652 u32 32) u96 96),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z2030,(R (R Z7728 u44 44) u52 52),Z2030,Z2030⟩,Z3071,Z4857⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5312,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1123 u94 94),(R Z6783 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R Z2318 u46 46) u61 61),Z3498⟩,⟨⟨Z454,Z5461,Z454,Z454⟩,⟨Z1392,(R Z7077 u74 74),Z1392,Z1392⟩,(R u98 Z2602 98),Z3786⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z5604 u32 32) u96 96),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1765,Z7480,Z1765,Z1765⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4459 u32 32) u96 96)⟩,⟨⟨Z910,Z5757,Z910,Z910⟩,⟨(R u57 Z2086 57),(R Z7762 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3233 u61 61) u64 64),Z4887⟩⟩,⟨⟨⟨Z141,(R (R Z5347 u32 32) u96 96),Z141,Z141⟩,⟨Z1198,(R Z6847 u28 28),Z1198,Z1198⟩,(R Z2423 u15 15),Z3575⟩,⟨⟨(R u79 Z525 79),Z5496,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1484,(R (R Z7156 u52 52) u74 74),Z1484,Z1484⟩,Z2660,Z3833⟩,⟨⟨Z771,(R (R Z5620 u32 32) u96 96),Z771,Z771⟩,⟨Z1894,(R (R Z7562 u44 44) u52 52),Z1894,Z1894⟩,(R u57 Z2945 57),(R (R Z4771 u32 32) u96 96)⟩,⟨⟨(R u84 Z999 84),Z5799,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R Z7792 u44 44) u52 52),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,(R u128 (R Z3315 u96 96) 128),(R (R Z4953 u32 32) u96 96)⟩⟩,⟨⟨⟨Z292,Z5381,Z292,Z292⟩,⟨(R u121 Z1274 121),(R Z6888 u74 74),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u128 Z2486 128),Z3672⟩,⟨⟨Z580,(R (R Z5517 u32 32) u96 96),Z580,Z580⟩,⟨Z1566,(R (R Z7253 u28 28) u44 44),Z1566,Z1566⟩,Z2731,Z3880⟩,⟨⟨(R u65 Z840 65),(R (R Z5636 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R Z7614 u44 44),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,(R u57 Z3030 57),Z4825⟩,⟨⟨(R u84 Z1015 84),Z5843,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2217,(R (R Z7849 u44 44) u52 52),Z2217,Z2217⟩,Z3373,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5236 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z6729 u52 52),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,Z2281,Z3446⟩,⟨⟨(R u1 Z392 1),(R (R Z5432 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z6994 u28 28),Z1358,Z1358⟩,(R u121 Z2547 121),Z3757⟩,⟨⟨(R u79 Z638 79),Z5563,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u98 Z1743 98),Z7443,(R u98 Z1743 98),(R u98 Z1743 98)⟩,Z2848,(R (R Z4431 u32 32) u96 96)⟩,⟨⟨Z895,Z5719,Z895,Z895⟩,⟨Z2044,(R Z7740 u28 28),Z2044,Z2044⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z4864⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5318,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z6808 u28 28),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R Z2342 u110 110) u125 125),Z3505⟩,⟨⟨Z461,Z5475,Z461,Z461⟩,⟨Z1424,(R (R Z7091 u44 44) u74 74),Z1424,Z1424⟩,(R Z2634 u52 52),Z3805⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R Z5608 u32 32) u96 96),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1805,(R Z7497 u44 44),Z1805,Z1805⟩,(R u128 Z2909 128),Z4734⟩,⟨⟨(R Z938 u20 20),Z5766,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u57 Z2097 57),(R (R Z7766 u28 28) u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u128 Z3245 128),Z4901⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R (R Z5351 u32 32) u96 96),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R Z1206 u32 32),(R Z6854 u52 52),(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R u79 Z2434 79),Z3602⟩,⟨⟨Z535,Z5502,Z535,Z535⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7192 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2664,Z3840⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z5624 u32 32) u96 96),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1905,(R Z7578 u28 28),Z1905,Z1905⟩,(R u121 Z2956 121),Z4791⟩,⟨⟨(R u84 Z1003 84),Z5812,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u98 Z2164 98),(R Z7821 u52 52),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3326,(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5388,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1280 121),(R Z6894 u74 74),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2498,Z3696⟩,⟨⟨Z591,Z5532,Z591,Z591⟩,⟨(R u79 Z1591 79),Z7260,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R (R Z2741 u54 54) u61 61),Z3884⟩,⟨⟨(R u65 Z849 65),(R (R Z5640 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1963 98),(R Z7639 u44 44),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u57 Z3034 57),(R (R Z4830 u32 32) u96 96)⟩,⟨⟨(R u84 Z1019 84),Z5848,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2222,Z3384,Z5020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5240 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R (R Z6744 u44 44) u74 74),Z1079,Z1079⟩,(R Z2290 u100 100),Z3470⟩,⟨⟨(R u65 Z428 65),(R (R Z5436 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1370,(R Z7007 u52 52),Z1370,Z1370⟩,Z2556,Z3762⟩,⟨⟨Z652,Z5585,Z652,Z652⟩,⟨(R u98 Z1756 98),(R Z7450 u28 28),(R u98 Z1756 98),(R u98 Z1756 98)⟩,Z2862,(R (R Z4441 u32 32) u96 96)⟩,⟨⟨(R u84 Z902 84),Z5736,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2054,(R (R Z7752 u28 28) u52 52),Z2054,Z2054⟩,(R u128 Z3114 128),Z4868⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5330,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u7 Z1139 7),(R Z6829 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2401,Z3521⟩,⟨⟨Z503,Z5479,Z503,Z503⟩,⟨(R u84 Z1434 84),(R (R Z7130 u28 28) u74 74),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2643,Z3824⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5612 u32 32) u96 96),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z7524 u28 28),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R u128 Z2913 128),Z4744⟩,⟨⟨Z943,Z5778,Z943,Z943⟩,⟨(R u121 Z2119 121),Z7779,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3256,Z4927⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5367,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,(R Z6878 u44 44),Z1235,Z1235⟩,(R u79 Z2446 79),Z3653⟩,⟨⟨Z547,Z5508,Z547,Z547⟩,⟨(R u62 (R u30 Z1507 30) 62),Z7204,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u84 Z2696 84),Z3860⟩,⟨⟨Z797,(R (R Z5628 u32 32) u96 96),Z797,Z797⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z7591 u28 28),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R u121 Z2963 121),Z4797⟩,⟨⟨(R u84 Z1007 84),Z5817,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2204,(R Z7830 u52 52),Z2204,Z2204⟩,Z3339,(R (R Z4984 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5394,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 Z1294 30),(R Z6898 u74 74),(R u30 Z1294 30),(R u30 Z1294 30)⟩,Z2507,Z3712⟩,⟨⟨(R Z595 u74 74),Z5538,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z7290 u52 52),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,Z2764,(R (R Z4069 u32 32) u96 96)⟩,⟨⟨(R u65 Z856 65),(R (R Z5644 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),(R Z7690 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3048 121),(R (R Z4834 u32 32) u96 96)⟩,⟨⟨Z1023,Z5859,Z1023,Z1023⟩,Z2230,Z3390,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5244 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R Z6762 u52 52),Z1088,Z1088⟩,(R Z2294 u100 100),Z3488⟩,⟨⟨Z443,(R (R Z5440 u32 32) u96 96),Z443,Z443⟩,⟨Z1388,(R Z7048 u74 74),Z1388,Z1388⟩,(R (R (R Z2585 u34 34) u54 54) u58 58),Z3778⟩,⟨⟨Z657,(R (R Z5600 u32 32) u96 96),Z657,Z657⟩,⟨(R (R u98 Z1760 98) u100 100),(R Z7459 u52 52),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,(R (R Z2876 u87 87) u103 103),(R (R Z4451 u32 32) u96 96)⟩,⟨⟨(R u84 Z906 84),Z5750,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R Z7757 u28 28) u52 52),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,(R Z3121 u122 122),Z4876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5343 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z6843 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2406,Z3548⟩,⟨⟨(R Z519 u15 15),Z5491,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1443 u96 96),(R (R (R Z7135 u28 28) u52 52) u74 74),(R Z1443 u96 96),(R Z1443 u96 96)⟩,Z2651,Z3828⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5616 u32 32) u96 96),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),(R Z7530 u28 28),(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52)⟩,(R u128 Z2924 128),Z4748⟩,⟨⟨Z958,Z5786,Z958,Z958⟩,⟨(R u121 Z2126 121),Z7788,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u128 (R u126 Z3293 126) 128),Z4947⟩⟩,⟨⟨⟨Z269,Z5376,Z269,Z269⟩,⟨(R u121 Z1265 121),(R Z6884 u74 74),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3666⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5513 u32 32) u96 96),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z7227,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R u84 Z2707 84),Z3864⟩,⟨⟨(R u1 Z817 1),(R (R Z5632 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,(R (R Z7595 u28 28) u52 52),Z1928,Z1928⟩,(R u57 Z3020 57),Z4805⟩,⟨⟨(R u84 Z1011 84),Z5833,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z2212 u44 44),(R (R Z7838 u44 44) u52 52),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3353,(R (R Z4988 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5405,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6905,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u57 Z2518 57),Z3722⟩,⟨⟨(R Z621 u15 15),Z5544,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z7368 u52 52),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2825,(R (R Z4263 u32 32) u96 96)⟩,⟨⟨Z882,(R (R Z5648 u32 32) u96 96),Z882,Z882⟩,⟨(R u7 Z1993 7),(R Z7696 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3058 121),Z4852⟩,⟨⟨Z1054,Z5868,Z1054,Z1054⟩,Z2239,Z3424,Z5056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5209 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1072 u69 69) u87 87),Z6715,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2272,Z3437⟩,⟨⟨(R u7 Z344 7),Z5424,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R Z6961 u28 28),Z1341,Z1341⟩,(R u121 Z2541 121),Z3739⟩,⟨⟨Z632,Z5557,Z632,Z632⟩,⟨(R u65 Z1701 65),Z7435,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2830,(R (R Z4425 u32 32) u96 96)⟩,⟨⟨(R u84 Z891 84),Z5711,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z2036 36),(R (R Z7737 u28 28) u44 44),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4860⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5313,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z6789 u44 44),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R (R Z2319 u46 46) u61 61),Z3500⟩,⟨⟨Z455,Z5469,Z455,Z455⟩,⟨Z1393,(R (R Z7078 u44 44) u74 74),Z1393,Z1393⟩,(R (R Z2608 u118 118) u122 122),Z3789⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z5605 u32 32) u96 96),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u36 Z1767 36),(R Z7481 u52 52),(R u36 Z1767 36),(R u36 Z1767 36)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4463 u32 32) u96 96)⟩,⟨⟨Z915,Z5759,Z915,Z915⟩,⟨(R u57 Z2089 57),(R (R Z7763 u28 28) u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3234 u61 61) u64 64),Z4888⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z5348 u32 32) u96 96),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6851,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R Z2425 u15 15),Z3579⟩,⟨⟨Z529,Z5498,Z529,Z529⟩,⟨Z1485,(R (R Z7165 u52 52) u74 74),Z1485,Z1485⟩,Z2661,Z3835⟩,⟨⟨Z776,(R (R Z5621 u32 32) u96 96),Z776,Z776⟩,⟨Z1896,(R Z7563 u44 44),Z1896,Z1896⟩,(R u57 Z2947 57),Z4774⟩,⟨⟨(R u84 Z1000 84),Z5800,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7796 u52 52),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3319,Z4964⟩⟩,⟨⟨⟨Z293,Z5382,Z293,Z293⟩,⟨(R u121 Z1276 121),(R Z6890 u74 74),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2487,Z3674⟩,⟨⟨Z581,(R (R Z5518 u32 32) u96 96),Z581,Z581⟩,⟨Z1571,(R Z7254 u28 28),Z1571,Z1571⟩,Z2732,Z3881⟩,⟨⟨(R u65 Z843 65),(R (R Z5637 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1951 98),(R Z7623 u44 44),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u57 Z3031 57),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R u84 Z1016 84),Z5844,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2219,(R (R Z7851 u44 44) u52 52),Z2219,Z2219⟩,Z3375,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5237 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R Z6732 u74 74),Z1076,Z1076⟩,Z2284,Z3447⟩,⟨⟨(R u1 Z398 1),(R (R Z5433 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R Z6996 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2548 121),Z3758⟩,⟨⟨(R u79 Z641 79),Z5575,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u98 Z1744 98),(R Z7446 u28 28),(R u98 Z1744 98),(R u98 Z1744 98)⟩,Z2850,(R (R Z4433 u32 32) u96 96)⟩,⟨⟨Z897,Z5721,Z897,Z897⟩,⟨Z2045,(R Z7748 u28 28),Z2045,Z2045⟩,(R u128 Z3102 128),Z4865⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5320,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1132 7),(R Z6814 u44 44),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2344 u110 110) u125 125),Z3506⟩,⟨⟨Z462,Z5476,Z462,Z462⟩,⟨(R u84 Z1428 84),(R (R Z7097 u28 28) u74 74),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R Z2635 u52 52),Z3806⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5609 u32 32) u96 96),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z7508 u44 44),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,Z2910,(R (R Z4738 u32 32) u96 96)⟩,⟨⟨(R Z940 u20 20),Z5767,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2112 121),(R Z7767 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u128 Z3246 128),Z4903⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5363,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z6855,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,Z2439,Z3611⟩,⟨⟨(R u79 Z538 79),Z5503,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7198 u44 44),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2665,Z3854⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5625 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1914,(R Z7586 u52 52),Z1914,Z1914⟩,(R u121 Z2957 121),Z4793⟩,⟨⟨(R u84 Z1004 84),Z5814,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R Z7823 u44 44),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,Z3333,(R (R Z4981 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5389,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1282,(R Z6895 u74 74),Z1282,Z1282⟩,(R u128 Z2499 128),Z3707⟩,⟨⟨Z592,Z5533,Z592,Z592⟩,⟨Z1592,(R Z7263 u52 52),Z1592,Z1592⟩,(R (R Z2743 u54 54) u61 61),Z3885⟩,⟨⟨(R u65 Z851 65),(R (R Z5641 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z7648 u28 28) u44 44),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z3045 121),(R (R Z4831 u32 32) u96 96)⟩,⟨⟨(R u84 Z1020 84),Z5850,(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z2223,Z3385,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5241 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u30 Z1081 30),(R (R Z6746 u52 52) u74 74),(R u30 Z1081 30),(R u30 Z1081 30)⟩,Z2291,Z3471⟩,⟨⟨(R u65 Z430 65),(R (R Z5437 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R Z7029 u52 52),Z1373,Z1373⟩,Z2560,Z3763⟩,⟨⟨Z653,Z5586,Z653,Z653⟩,⟨(R u98 Z1757 98),(R (R Z7451 u28 28) u52 52),(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R Z2872 u103 103),(R (R Z4443 u32 32) u96 96)⟩,⟨⟨(R u84 Z903 84),Z5737,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2070,(R Z7753 u28 28),Z2070,Z2070⟩,(R u128 Z3115 128),Z4869⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5338,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),Z6830,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2402,Z3545⟩,⟨⟨(R Z514 u15 15),Z5480,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u84 Z1435 84),(R (R Z7132 u28 28) u74 74),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2644,Z3825⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5613 u32 32) u96 96),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z7526 u28 28),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,Z2914,Z4745⟩,⟨⟨(R u84 Z945 84),Z5781,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u121 Z2121 121),(R Z7780 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3263 u125 125),(R (R Z4939 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,Z5370,Z247,Z247⟩,⟨(R u57 Z1239 57),(R (R Z6879 u44 44) u52 52),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2448 u103 103),Z3656⟩,⟨⟨Z548,(R (R Z5510 u32 32) u96 96),Z548,Z548⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z7205 u28 28),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R u84 Z2699 84),Z3861⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z5629 u32 32) u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R Z1922 u69 69),(R Z7592 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4798⟩,⟨⟨(R u84 Z1008 84),Z5820,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2207,(R Z7833 u44 44),Z2207,Z2207⟩,Z3341,(R (R Z4985 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5396,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1305 30),(R (R Z6899 u52 52) u74 74),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u57 Z2509 57),Z3713⟩,⟨⟨(R Z596 u74 74),Z5539,(R Z596 u74 74),(R Z596 u74 74)⟩,⟨Z1659,(R Z7292 u52 52),Z1659,Z1659⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4071 u32 32) u96 96)⟩,⟨⟨Z859,(R (R Z5645 u32 32) u96 96),Z859,Z859⟩,⟨(R u7 Z1987 7),(R Z7692 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3055 121),(R (R Z4835 u32 32) u96 96)⟩,⟨⟨Z1032,Z5862,Z1032,Z1032⟩,Z2236,Z3413,Z5040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5245 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,Z6764,Z1103,Z1103⟩,Z2295,Z3489⟩,⟨⟨Z444,(R (R Z5441 u32 32) u96 96),Z444,Z444⟩,⟨Z1389,(R (R Z7049 u44 44) u74 74),Z1389,Z1389⟩,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z3780⟩,⟨⟨Z663,(R (R Z5601 u32 32) u96 96),Z663,Z663⟩,⟨(R (R u98 Z1761 98) u100 100),(R Z7470 u44 44),(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,(R (R Z2877 u87 87) u103 103),(R (R Z4453 u32 32) u96 96)⟩,⟨⟨Z907,Z5752,Z907,Z907⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z7759 u28 28) u44 44),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z3211,Z4881⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5344 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z6844 u28 28) u44 44),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2407,Z3550⟩,⟨⟨(R u79 Z520 79),Z5492,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1447,(R (R Z7136 u28 28) u74 74),Z1447,Z1447⟩,Z2655,Z3829⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5617 u32 32) u96 96),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1871,Z7538,Z1871,Z1871⟩,(R Z2927 u118 118),Z4749⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5790,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u121 Z2128 121),(R Z7789 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u128 (R u126 Z3301 126) 128),Z4949⟩⟩,⟨⟨⟨Z270,Z5377,Z270,Z270⟩,⟨(R u121 Z1268 121),(R Z6885 u74 74),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3668⟩,⟨⟨Z577,(R (R Z5514 u32 32) u96 96),Z577,Z577⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z7248 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u84 Z2710 84),Z3866⟩,⟨⟨(R u1 Z823 1),(R (R Z5633 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R Z7596 u28 28),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,(R u57 Z3021 57),Z4811⟩,⟨⟨(R u84 Z1012 84),Z5835,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2213 u44 44),(R Z7843 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3355,(R (R Z4989 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5409,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z6906,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,(R u57 Z2524 57),Z3733⟩,⟨⟨(R u79 Z626 79),Z5547,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z7393 u44 44) u52 52),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2826,(R (R Z4317 u32 32) u96 96)⟩,⟨⟨(R Z885 u20 20),(R (R Z5649 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1995 7),Z7698,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3059 121),Z4853⟩,⟨⟨Z1056,Z5869,Z1056,Z1056⟩,Z2240,Z3425,Z5193⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5222 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1073 u69 69) u87 87),Z6716,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,Z2275,Z3443⟩,⟨⟨Z387,Z5429,Z387,Z387⟩,⟨Z1352,(R Z6978 u44 44),Z1352,Z1352⟩,(R u121 Z2542 121),Z3754⟩,⟨⟨Z635,Z5558,Z635,Z635⟩,⟨(R u65 Z1703 65),Z7439,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2836,(R (R Z4427 u32 32) u96 96)⟩,⟨⟨(R u84 Z892 84),Z5715,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z2041 36),(R Z7738 u28 28),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4862⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5314 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z6791 u52 52),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R Z2320 u46 46) u61 61),Z3501⟩,⟨⟨Z456,Z5470,Z456,Z456⟩,⟨(R u84 Z1422 84),(R (R Z7080 u52 52) u74 74),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2613,Z3801⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5606 u32 32) u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u36 Z1773 36),(R (R Z7484 u44 44) u52 52),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R Z2902 u54 54) u64 64),(R (R Z4467 u32 32) u96 96)⟩,⟨⟨Z917,Z5760,Z917,Z917⟩,⟨(R u57 Z2091 57),(R (R (R Z7764 u28 28) u44 44) u52 52),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u128 Z3242 128),Z4896⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5349 u32 32) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z6852 u44 44),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,Z2428,Z3591⟩,⟨⟨(R u79 Z531 79),Z5499,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1487,(R (R (R Z7168 u44 44) u52 52) u74 74),Z1487,Z1487⟩,Z2662,Z3837⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5622 u32 32) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1902,(R Z7568 u28 28),Z1902,Z1902⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4778⟩,⟨⟨(R u84 Z1001 84),Z5803,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z7818,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,Z3321,(R (R Z4966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5383,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1277 121),(R (R Z6891 u28 28) u74 74),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u128 Z2490 128),Z3675⟩,⟨⟨Z582,(R (R Z5519 u32 32) u96 96),Z582,Z582⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z7255 u28 28) u52 52),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,Z2735,Z3882⟩,⟨⟨(R u65 Z845 65),(R (R Z5638 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1954,(R (R Z7628 u44 44) u52 52),Z1954,Z1954⟩,(R u57 Z3032 57),(R (R Z4828 u32 32) u96 96)⟩,⟨⟨(R u84 Z1017 84),Z5846,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2220,(R Z7852 u52 52),Z2220,Z2220⟩,Z3376,Z5018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5238 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,(R Z6733 u74 74),Z1077,Z1077⟩,Z2287,Z3449⟩,⟨⟨(R u65 Z424 65),(R (R Z5434 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R (R Z6997 u28 28) u44 44),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2550 121),Z3759⟩,⟨⟨Z644,Z5578,Z644,Z644⟩,⟨(R u98 Z1746 98),(R Z7448 u28 28),(R u98 Z1746 98),(R u98 Z1746 98)⟩,Z2851,(R (R Z4435 u32 32) u96 96)⟩,⟨⟨Z899,Z5723,Z899,Z899⟩,⟨(R u36 Z2047 36),(R (R Z7750 u28 28) u44 44),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u128 Z3103 128),Z4866⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5326,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),(R Z6816 u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2345 u110 110) u125 125),Z3517⟩,⟨⟨Z466,Z5477,Z466,Z466⟩,⟨(R u84 Z1429 84),(R (R Z7118 u28 28) u74 74),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2637 u52 52),Z3808⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5610 u32 32) u96 96),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z7513,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,Z2911,Z4740⟩,⟨⟨(R Z941 u20 20),Z5773,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u121 Z2115 121),(R (R Z7768 u28 28) u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u128 Z3247 128),Z4921⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5364,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1221 84),(R Z6872 u52 52),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u79 Z2440 79),Z3613⟩,⟨⟨(R Z543 u67 67),Z5505,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7200 u52 52),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2693,Z3858⟩,⟨⟨(R u79 Z785 79),(R (R Z5626 u32 32) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z7588 u28 28),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u121 Z2961 121),Z4794⟩,⟨⟨(R u84 Z1005 84),Z5815,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2189,(R Z7827 u44 44),Z2189,Z2189⟩,Z3335,(R (R Z4982 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5390,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1288,(R Z6896 u74 74),Z1288,Z1288⟩,(R u128 Z2500 128),Z3708⟩,⟨⟨(R Z593 u74 74),Z5534,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u79 Z1595 79),(R Z7283 u44 44),(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R (R Z2744 u54 54) u61 61),Z3973⟩,⟨⟨(R u65 Z853 65),(R (R Z5642 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1981 7),(R Z7651 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3046 121),(R (R Z4832 u32 32) u96 96)⟩,⟨⟨(R u84 Z1021 84),Z5851,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z2224,Z3386,Z5023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5242 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R Z6754 u28 28),Z1082,Z1082⟩,(R Z2292 u100 100),Z3472⟩,⟨⟨(R u65 Z431 65),(R (R Z5438 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,(R (R Z7032 u44 44) u52 52),Z1381,Z1381⟩,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),Z3775⟩,⟨⟨Z654,(R (R Z5598 u32 32) u96 96),Z654,Z654⟩,⟨(R u98 Z1758 98),Z7456,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R (R Z2874 u87 87) u103 103),(R (R Z4445 u32 32) u96 96)⟩,⟨⟨(R u84 Z904 84),Z5742,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z7754 u28 28),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u128 Z3116 128),Z4874⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5341 u32 32) u96 96),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u7 Z1143 7),(R Z6839 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2403,Z3546⟩,⟨⟨(R Z515 u15 15),Z5485,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1436,(R (R (R Z7133 u28 28) u44 44) u74 74),Z1436,Z1436⟩,Z2645,Z3826⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5614 u32 32) u96 96),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u36 Z1825 36),(R (R Z7527 u28 28) u44 44),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u128 Z2921 128),Z4746⟩,⟨⟨(R u84 Z947 84),Z5784,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 Z2123 121),Z7781,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u128 (R u126 Z3291 126) 128),Z4944⟩⟩,⟨⟨⟨Z267,Z5374,Z267,Z267⟩,⟨(R u57 Z1244 57),(R Z6881 u52 52),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2454,Z3661⟩,⟨⟨Z551,(R (R Z5511 u32 32) u96 96),Z551,Z551⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z7211 u44 44),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R u84 Z2701 84),Z3862⟩,⟨⟨Z811,(R (R Z5630 u32 32) u96 96),Z811,Z811⟩,⟨(R (R Z1923 u69 69) u103 103),(R (R Z7593 u28 28) u44 44),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z3018,(R (R Z4800 u32 32) u96 96)⟩,⟨⟨(R u84 Z1009 84),Z5821,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2209,Z7834,Z2209,Z2209⟩,Z3351,(R (R Z4986 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5402,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6900 u74 74),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u57 Z2512 57),Z3716⟩,⟨⟨Z599,Z5540,Z599,Z599⟩,⟨(R u1 Z1672 1),(R Z7322 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4203 u32 32) u96 96)⟩,⟨⟨Z864,(R (R Z5646 u32 32) u96 96),Z864,Z864⟩,⟨(R u7 Z1990 7),(R (R Z7693 u28 28) u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3056 121),(R (R Z4836 u32 32) u96 96)⟩,⟨⟨Z1044,Z5864,Z1044,Z1044⟩,Z2237,Z3415,Z5041⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5246 u32 32) u96 96),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1105,(R Z6769 u28 28),Z1105,Z1105⟩,Z2310,Z3491⟩,⟨⟨Z452,(R (R Z5442 u32 32) u96 96),Z452,Z452⟩,⟨Z1390,(R (R Z7051 u52 52) u74 74),Z1390,Z1390⟩,(R u98 Z2589 98),Z3782⟩,⟨⟨(R u30 Z664 30),(R (R Z5602 u32 32) u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R u98 Z1762 98) u100 100),(R Z7472 u52 52),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,Z2878,(R (R Z4455 u32 32) u96 96)⟩,⟨⟨Z908,Z5753,Z908,Z908⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z7760 u28 28),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3231,Z4882⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5345 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R Z6845 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2409,Z3564⟩,⟨⟨Z522,Z5494,Z522,Z522⟩,⟨Z1461,(R Z7140 u74 74),Z1461,Z1461⟩,Z2656,Z3830⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5618 u32 32) u96 96),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1879,(R Z7548 u44 44),Z1879,Z1879⟩,(R u57 Z2939 57),Z4750⟩,⟨⟨(R u84 Z997 84),Z5793,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2131,Z7790,Z2131,Z2131⟩,(R u128 (R u126 Z3302 126) 128),Z4950⟩⟩,⟨⟨⟨Z290,Z5379,Z290,Z290⟩,⟨(R u121 Z1270 121),(R Z6886 u74 74),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3670⟩,⟨⟨Z578,(R (R Z5515 u32 32) u96 96),Z578,Z578⟩,⟨(R (R u30 Z1521 30) u32 32),(R Z7250 u28 28),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,(R Z2713 u100 100),Z3868⟩,⟨⟨(R u1 Z825 1),(R (R Z5634 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7601 u44 44),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z3022 57),Z4812⟩,⟨⟨(R u84 Z1013 84),Z5836,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z2214 u44 44),(R (R Z7844 u44 44) u52 52),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3357,(R (R Z4990 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5410,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z6942 u44 44),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,(R u57 Z2525 57),Z3735⟩,⟨⟨(R u79 Z628 79),Z5548,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z7407 u44 44),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z2827,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨(R Z886 u20 20),(R (R Z5650 u32 32) u96 96),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u7 Z1996 7),(R Z7703 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3060 121),Z4855⟩,⟨⟨Z1058,Z5871,Z1058,Z1058⟩,Z2241,Z3427,(R (R Z5195 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5225,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1074 u69 69),(R Z6721 u28 28),(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2278,Z3445⟩,⟨⟨(R u1 Z389 1),Z5430,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1355,(R Z6988 u44 44),Z1355,Z1355⟩,(R u121 Z2544 121),Z3756⟩,⟨⟨(R u79 Z637 79),Z5559,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1704 65),(R Z7440 u44 44),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2838,(R (R Z4429 u32 32) u96 96)⟩,⟨⟨(R u84 Z894 84),Z5718,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z2042 36),(R (R Z7739 u28 28) u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4863⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5316,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z6802 u44 44),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2339,Z3503⟩,⟨⟨Z459,Z5474,Z459,Z459⟩,⟨Z1423,(R (R Z7085 u28 28) u74 74),Z1423,Z1423⟩,Z2632,Z3803⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z5607 u32 32) u96 96),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1791,(R Z7491 u28 28),Z1791,Z1791⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4661⟩,⟨⟨Z935,Z5761,Z935,Z935⟩,⟨(R u57 Z2095 57),(R (R Z7765 u28 28) u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u128 Z3244 128),Z4899⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5350 u32 32) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1205 u20 20),Z6853,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u79 Z2431 79),Z3598⟩,⟨⟨(R u79 Z532 79),Z5500,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1490,(R (R Z7172 u52 52) u74 74),Z1490,Z1490⟩,Z2663,Z3839⟩,⟨⟨(R Z780 u15 15),(R (R Z5623 u32 32) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1903,(R Z7574 u44 44),Z1903,Z1903⟩,(R u121 Z2955 121),(R (R Z4786 u32 32) u96 96)⟩,⟨⟨(R u84 Z1002 84),Z5810,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),Z7820,(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,Z3325,Z4977⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5384,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1279 121),(R Z6892 u74 74),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u128 Z2497 128),Z3677⟩,⟨⟨Z590,(R (R Z5520 u32 32) u96 96),Z590,Z590⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z7256 u28 28),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,(R (R Z2740 u54 54) u61 61),Z3883⟩,⟨⟨(R u65 Z847 65),(R (R Z5639 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1957 98),(R Z7630 u52 52),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u57 Z3033 57),(R (R Z4829 u32 32) u96 96)⟩,⟨⟨(R u84 Z1018 84),Z5847,(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2221,Z3382,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5239 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u30 Z1078 30),(R (R Z6738 u28 28) u74 74),(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R Z2289 u100 100),Z3469⟩,⟨⟨(R u65 Z427 65),(R (R Z5435 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R (R Z6999 u28 28) u52 52),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u121 Z2551 121),Z3760⟩,⟨⟨(R Z650 u69 69),Z5580,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u98 Z1755 98),(R (R Z7449 u28 28) u44 44),(R u98 Z1755 98),(R u98 Z1755 98)⟩,Z2852,(R (R Z4439 u32 32) u96 96)⟩,⟨⟨(R u84 Z901 84),Z5725,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z2048 36),(R Z7751 u28 28),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u128 Z3104 128),Z4867⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5327 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),(R Z6825 u44 44),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2346 u110 110) u125 125),Z3519⟩,⟨⟨Z496,Z5478,Z496,Z496⟩,⟨Z1430,(R (R Z7128 u28 28) u74 74),Z1430,Z1430⟩,Z2640,Z3823⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5611 u32 32) u96 96),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z7518 u44 44),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u128 Z2912 128),Z4743⟩,⟨⟨(R Z942 u20 20),Z5775,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 Z2117 121),(R Z7778 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3254,(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5365,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z6876 u52 52),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,(R u79 Z2443 79),Z3645⟩,⟨⟨Z546,Z5506,Z546,Z546⟩,⟨(R (R Z1498 u94 94) u125 125),Z7203,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2694,Z3859⟩,⟨⟨(R u79 Z788 79),(R (R Z5627 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z7590 u28 28),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u121 Z2962 121),Z4796⟩,⟨⟨(R u84 Z1006 84),Z5816,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2202,(R (R Z7828 u44 44) u52 52),Z2202,Z2202⟩,Z3337,(R (R Z4983 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z5391,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u30 Z1293 30),(R (R Z6897 u44 44) u74 74),(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R Z2502 u110 110),Z3710⟩,⟨⟨(R Z594 u74 74),Z5537,(R Z594 u74 74),(R Z594 u74 74)⟩,⟨(R u79 Z1598 79),(R (R Z7288 u44 44) u52 52),(R u79 Z1598 79),(R u79 Z1598 79)⟩,Z2761,(R (R Z3997 u32 32) u96 96)⟩,⟨⟨(R u65 Z854 65),(R (R Z5643 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),(R (R Z7683 u44 44) u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3047 121),(R (R Z4833 u32 32) u96 96)⟩,⟨⟨(R u84 Z1022 84),Z5852,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z2225,Z3388,Z5027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5243 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1087 30),(R Z6760 u44 44),(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R Z2293 u100 100),Z3475⟩,⟨⟨(R Z436 u74 74),(R (R Z5439 u32 32) u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1384,(R (R Z7043 u28 28) u74 74),Z1384,Z1384⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3776⟩,⟨⟨(R u30 Z655 30),(R (R Z5599 u32 32) u96 96),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R u98 Z1759 98) u100 100),(R Z7457 u44 44),(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,(R (R Z2875 u87 87) u103 103),(R (R Z4447 u32 32) u96 96)⟩,⟨⟨(R u84 Z905 84),Z5749,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z7755 u28 28) u44 44),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3117,Z4875⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5342 u32 32) u96 96),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u7 Z1145 7),(R Z6841 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2404,Z3547⟩,⟨⟨(R Z518 u15 15),Z5489,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u84 Z1440 84),(R (R Z7134 u28 28) u74 74),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2646,Z3827⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5615 u32 32) u96 96),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),(R (R Z7529 u28 28) u52 52),(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52)⟩,Z2923,Z4747⟩,⟨⟨(R u84 Z952 84),Z5785,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 Z2125 121),(R Z7787 u44 44),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u128 (R u126 Z3292 126) 128),Z4946⟩⟩,⟨⟨⟨Z268,Z5375,Z268,Z268⟩,⟨(R u57 Z1248 57),(R Z6883 u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2463,Z3663⟩,⟨⟨Z557,(R (R Z5512 u32 32) u96 96),Z557,Z557⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z7217 u28 28),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R u84 Z2705 84),Z3863⟩,⟨⟨(R u1 Z814 1),(R (R Z5631 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,(R Z7594 u28 28),Z1924,Z1924⟩,(R u57 Z3019 57),Z4804⟩,⟨⟨(R u84 Z1010 84),Z5832,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2210 u44 44),(R Z7835 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3352,(R (R Z4987 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5403,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1316,Z6903,Z1316,Z1316⟩,(R u57 Z2515 57),Z3719⟩,⟨⟨(R Z620 u15 15),Z5541,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z7358 u28 28) u44 44),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4261 u32 32) u96 96)⟩,⟨⟨Z873,(R (R Z5647 u32 32) u96 96),Z873,Z873⟩,⟨(R u7 Z1992 7),(R (R Z7695 u28 28) u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3057 121),(R (R Z4837 u32 32) u96 96)⟩,⟨⟨Z1046,Z5866,Z1046,Z1046⟩,Z2238,Z3422,Z5045⟩⟩⟩,⟨⟨⟨⟨Z35,Z5276,Z35,Z35⟩,⟨Z1108,(R Z6777 u52 52),Z1108,Z1108⟩,(R (R Z2316 u46 46) u61 61),Z3493⟩,⟨⟨Z453,Z5460,Z453,Z453⟩,⟨Z1391,(R (R Z7072 u28 28) u74 74),Z1391,Z1391⟩,(R u98 Z2596 98),Z3784⟩,⟨⟨Z680,(R (R Z5603 u32 32) u96 96),Z680,Z680⟩,⟨(R (R u98 Z1764 98) u100 100),(R Z7479 u44 44),(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,Z2888,(R (R Z4457 u32 32) u96 96)⟩,⟨⟨Z909,Z5754,Z909,Z909⟩,⟨Z2083,(R (R Z7761 u28 28) u52 52),Z2083,Z2083⟩,(R (R Z3232 u61 61) u64 64),Z4886⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5346 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,(R (R Z6846 u28 28) u52 52),Z1182,Z1182⟩,Z2413,Z3572⟩,⟨⟨Z523,Z5495,Z523,Z523⟩,⟨(R Z1473 u61 61),(R (R Z7143 u52 52) u74 74),(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2658,Z3831⟩,⟨⟨Z758,(R (R Z5619 u32 32) u96 96),Z758,Z758⟩,⟨Z1893,(R Z7557 u44 44),Z1893,Z1893⟩,(R u57 Z2940 57),Z4768⟩,⟨⟨(R u84 Z998 84),Z5794,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2136,(R Z7791 u44 44),Z2136,Z2136⟩,(R u128 (R u126 Z3304 126) 128),Z4951⟩⟩,⟨⟨⟨Z291,Z5380,Z291,Z291⟩,⟨(R u121 Z1271 121),(R Z6887 u74 74),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2485,Z3671⟩,⟨⟨Z579,(R (R Z5516 u32 32) u96 96),Z579,Z579⟩,⟨Z1553,(R Z7252 u28 28),Z1553,Z1553⟩,Z2719,Z3875⟩,⟨⟨(R u1 Z827 1),(R (R Z5635 u32 32) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z7604,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,(R u57 Z3029 57),(R (R Z4813 u32 32) u96 96)⟩,⟨⟨(R u84 Z1014 84),Z5837,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2216,(R Z7846 u52 52),Z2216,Z2216⟩,Z3372,Z5013⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5418 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z6944 u52 52),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,(R u121 Z2535 121),Z3737⟩,⟨⟨(R u79 Z629 79),Z5553,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u65 Z1698 65),(R Z7413 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2828,(R (R Z4369 u32 32) u96 96)⟩,⟨⟨(R Z887 u20 20),(R (R Z5651 u32 32) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1997 7),Z7704,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3069,Z4856⟩,⟨⟨Z1067,Z5872,Z1067,Z1067⟩,Z2269,Z3428,Z5198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26448 ok26448)
