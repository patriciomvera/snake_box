import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s41331 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 101165002129428) (lf 90117)) (node (lf 103915728511117) (lf 9150449835259330035736) (lf 103915728511117) (lf 103915728511117)) (node (lf 990906280989720716) (lf 9371954901322555981888) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 958547) (lf 134702523793446) (lf 958547) (lf 958547))) (node (node (lf 81000834017446539126980612) (lf 1008900883591462956) (lf 936857579513495574) (lf 81000834017446539126980612)) (node (lf 105015777091751) (lf 8043681230626878980140) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509764628) (lf 1144026463994724428) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2105533) (lf 1130517868833275972) (lf 2105533) (lf 2105533))) (node (node (lf 83418980840614172431630340) (lf 918839886160166976) (lf 909828291207708714) (lf 83418980840614172431630340)) (node (lf 106115691421881) (lf 918844280247222324) (lf 106115691421881) (lf 106115691421881)) (node (lf 1810651) (lf 134700509380616) (lf 1810651) (lf 1810651)) (node (lf 3227925) (lf 891797393312530440) (lf 3227925) (lf 3227925))) (node (node (lf 10625756967207516225552) (lf 1117012562409111563) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15503777987) (lf 8412634131997808754742) (lf 15503777987) (lf 15503777987)) (node (lf 13208400242012121219110) (lf 1103496267847827476) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195211) (lf 1071978764487606280) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204359) (lf 3539325) (lf 7231916391796985692180) (lf 1204359)) (node (lf 7449600047) (lf 8412697165899917639704) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 8043735289215570313288) (lf 13893198023) (lf 13893198023)) (node (lf 2056419) (lf 134702523826218) (lf 2056419) (lf 2056419))) (node (node (lf 647199) (lf 105562176487476) (lf 999900282681540634) (lf 647199)) (node (lf 136352328261814) (lf 8265096202707324796972) (lf 136352328261814) (lf 136352328261814)) (node (lf 1745097) (lf 9371972926716181774420) (lf 1745097) (lf 1745097)) (node (lf 9445881521099734106334) (lf 1103512764549021776) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 18143619768329) (lf 1008916276754251848) (lf 882809992917844030) (lf 18143619768329)) (node (lf 5033746499) (lf 1144026463994478644) (lf 5033746499) (lf 5033746499)) (node (lf 15101321435) (lf 138001863180296) (lf 15101321435) (lf 15101321435)) (node (lf 3178785) (lf 101166210138120) (lf 3178785) (lf 3178785))) (node (node (lf 6778429475) (lf 125351439925259) (lf 6778429475) (lf 6778429475)) (node (lf 1646789) (lf 9371927874227233570870) (lf 1646789) (lf 1646789)) (node (lf 1892553) (lf 134702925594646) (lf 1892553) (lf 1892553)) (node (lf 3391829) (lf 76967961608204) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 774702701744422923) (lf 855768595756695574) (lf 4630618117)) (node (lf 35737416605713) (lf 918828887084269612) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448521) (lf 9371954905720602493000) (lf 14027448521) (lf 14027448521)) (node (lf 8121147495) (lf 1130512369932877872) (lf 8121147495) (lf 8121147495))) (node (node (lf 7600842271574581133446) (lf 125351036878859) (lf 122058139484192) (lf 7600842271574581133446)) (node (lf 1564735) (lf 9371954890327439704108) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 1117012562409242714) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 1071933684510195720) (lf 3195139) (lf 3195139))) (node (node (lf 12684845197) (lf 1026932874287022156) (lf 1071967774337515594) (lf 12684845197)) (node (lf 46734143692867) (lf 123152416636980) (lf 46734143692867) (lf 46734143692867)) (node (lf 1843297) (lf 137998104789004) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 891809487940616200) (lf 3391797) (lf 3391797))) (node (node (lf 127005875298467) (lf 1144050653854679160) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982156300426) (lf 8043681241621995257920) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13355938164155175485482) (lf 1130500273828397082) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3318163) (lf 909804095509102604) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1677860873) (lf 83569997447179) (lf 101166881308694) (lf 1677860873)) (node (lf 417827) (lf 8486322023603420708908) (lf 417827) (lf 417827)) (node (lf 14698586323) (lf 9150539935839179931724) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161204) (lf 138002669437008) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1204243) (lf 900819990360948790) (lf 909828290939273254) (lf 1204243)) (node (lf 140200686117047) (lf 1008906378532012084) (lf 140200686117047) (lf 140200686117047)) (node (lf 9224371956933029675210) (lf 9372063007504822370404) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260681) (lf 91262015422472) (lf 3260681) (lf 3260681))) (node (node (lf 4228112411) (lf 116557293109332) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 8265006136212335362102) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181475939) (lf 134700106776596) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 999903577189629960) (lf 3350935) (lf 3350935))) (node (node (lf 96218878664867) (lf 1008889885857579032) (lf 96218878664867) (lf 96218878664867)) (node (lf 100344827939107644646129676) (lf 8265096213702441074752) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718439) (lf 16845832224) (lf 17114718439) (lf 17114718439)) (node (lf 3359083) (lf 882806691430170636) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 6272640663966070390804) (lf 155659)) (node (lf 103365704237196) (lf 8265042148516679974936) (lf 103365704237196) (lf 103365704237196)) (node (lf 6376005711) (lf 9150620994035402981440) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 1130511269750145062) (lf 811091) (lf 811091))) (node (node (lf 11610988677) (lf 1026915282100977708) (lf 101165404782618) (lf 11610988677)) (node (lf 135802505322663) (lf 900814490588217388) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832803989) (lf 8486484175180238897236) (lf 14832803989) (lf 14832803989)) (node (lf 1153058959936684220) (lf 1130514570432561222) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 14295441557) (lf 105560230330379) (lf 855785096081817648) (lf 14295441557)) (node (lf 106115557171377) (lf 1026930672914726964) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832804045) (lf 134701314785288) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 91262015504392) (lf 3277079) (lf 3277079))) (node (node (lf 352291) (lf 1144034161448697946) (lf 352291) (lf 352291)) (node (lf 44535120453701) (lf 9371864823832450269238) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007335) (lf 1130534358286712852) (lf 15504007335) (lf 15504007335)) (node (lf 3391821) (lf 6124985642184786214924) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335435) (lf 3441023) (lf 8781442893991406600212) (lf 1335435)) (node (lf 16040468655) (lf 1008889886529028120) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 954873079279550536) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 1103490771766001706) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 112155286732811) (lf 7674737332057157451802) (lf 1302673)) (node (lf 136352328261784) (lf 9150539918246993887276) (lf 136352328261784) (lf 136352328261784)) (node (lf 2040033) (lf 9372062998708729348180) (lf 2040033) (lf 2040033)) (node (lf 9408965512754617893054) (lf 76967290437640) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12349284500) (lf 1035937874518523976) (lf 999903583229689918) (lf 12349284500)) (node (lf 6644392003) (lf 1035944469373550644) (lf 6644392003) (lf 6644392003)) (node (lf 17114603743) (lf 138002265882632) (lf 17114603743) (lf 17114603743)) (node (lf 3293473) (lf 909818389160312840) (lf 3293473) (lf 3293473))) (node (node (lf 827445) (lf 1144039658134208523) (lf 827445) (lf 827445)) (node (lf 58829979639883) (lf 9371954895824997842998) (lf 58829979639883) (lf 58829979639883)) (node (lf 136354878750920) (lf 134703462531094) (lf 136354878750920) (lf 136354878750920)) (node (lf 3539285) (lf 882782497342144524) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000375941) (lf 864774700399067160) (lf 12348293142) (lf 10000375941)) (node (lf 11879702701) (lf 1026915279751774252) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556881) (lf 9371972920119112007752) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798647) (lf 1130525564072607792) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473613) (lf 7113965575) (lf 999906875724562464) (lf 3288473613)) (node (lf 8523358271) (lf 9371972904725949218860) (lf 8523358271) (lf 8523358271)) (node (lf 51133398212635) (lf 1026943867457142880) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260675) (lf 747678904554258440) (lf 3260675) (lf 3260675))) (node (node (lf 103364428988556) (lf 1117004865827602443) (lf 7674728344649111994430) (lf 103364428988556)) (node (lf 55531042054213) (lf 1117018059967332404) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457348688) (lf 134702523580428) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359031) (lf 1071953475719790600) (lf 3359031) (lf 3359031))) (node (node (lf 1035927981061849222) (lf 7084324427007554584600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921925) (lf 900825485704495168) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693645) (lf 1130511268944838682) (lf 7315693645) (lf 7315693645)) (node (lf 3490145) (lf 7305658327697637818380) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1138699) (lf 94567060111404) (lf 104465953177622) (lf 1138699)) (node (lf 100067571941522) (lf 7379562415175108132908) (lf 100067571941522) (lf 100067571941522)) (node (lf 1728707) (lf 981896876067078220) (lf 1728707) (lf 1728707)) (node (lf 2105593) (lf 138004682702958) (lf 2105593) (lf 2105593))) (node (node (lf 1812127763) (lf 981884783653765174) (lf 7305766428382346068006) (lf 1812127763)) (node (lf 140200551833759) (lf 1116992771199516724) (lf 140200551833759) (lf 140200551833759)) (node (lf 9224371956382669815962) (lf 1144050653250650218) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 107756703105032) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 1117009265149542484) (lf 6375858207) (lf 6375858207)) (node (lf 7822338331541218279556) (lf 9150449851752004452406) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007363) (lf 1103475377126588436) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 936856480001851400) (lf 3522881) (lf 3522881))) (node (node (lf 95668988559498) (lf 1116976278525083672) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912724082829) (lf 9150539929242110165056) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718383) (lf 134703462531104) (lf 17114718383) (lf 17114718383)) (node (lf 3539307) (lf 7453376395475658784780) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548883) (lf 3187075) (lf 7231871355800711905300) (lf 548883)) (node (lf 3288719399) (lf 9150485864056349065240) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 9372062987713613070400) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 1130514568285077542) (lf 2023669) (lf 2023669))) (node (node (lf 139275) (lf 1035922481624170540) (lf 828755800259641370) (lf 139275)) (node (lf 1107986675685277862) (lf 8043699245025388494892) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1728711) (lf 8412724220483030745172) (lf 1728711) (lf 1728711)) (node (lf 69826438225983) (lf 1103512763877933126) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84022336846697872777953286) (lf 1144019867529101376) (lf 999900284157935664) (lf 84022336846697872777953286)) (node (lf 1153027620231151800) (lf 1144024264971190324) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 53332690034767) (lf 134701985955848) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424537) (lf 107756703186952) (lf 3424537) (lf 3424537))) (node (node (lf 3422904355) (lf 1035951066443415563) (lf 3422904355) (lf 3422904355)) (node (lf 1477224663142154308) (lf 954863183674900534) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16577781927) (lf 134701314785302) (lf 16577781927) (lf 16577781927)) (node (lf 3211601) (lf 7010429357724455305228) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597603) (lf 83571943604235) (lf 936849887495585812) (lf 1597603)) (node (lf 12819226791) (lf 9371972893730832941080) (lf 12819226791) (lf 12819226791)) (node (lf 53331750412361) (lf 8486484168583169130568) (lf 53331750412361) (lf 53331750412361)) (node (lf 958565) (lf 1130517867088445482) (lf 958565) (lf 958565))) (node (node (lf 1433739) (lf 116557561364532) (lf 891803990382395424) (lf 1433739)) (node (lf 172627486720042) (lf 8486484153190006341676) (lf 172627486720042) (lf 172627486720042)) (node (lf 2039961) (lf 9371954915616207143002) (lf 2039961) (lf 2039961)) (node (lf 17249067201) (lf 765688905285599240) (lf 17249067201) (lf 17249067201))) (node (node (lf 10404368998033136959498) (lf 1117002668079775816) (lf 936856486981271620) (lf 10404368998033136959498)) (node (lf 15235326147) (lf 1008926169741606964) (lf 15235326147) (lf 15235326147)) (node (lf 14967070927) (lf 138003608223752) (lf 14967070927) (lf 14967070927)) (node (lf 3457321) (lf 792726996127137800) (lf 3457321) (lf 3457321))) (node (node (lf 3691307043) (lf 1117019159478976523) (lf 3691307043) (lf 3691307043)) (node (lf 99740291233317385788735498) (lf 9371972910223507357750) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 59930565173291) (lf 138002668584982) (lf 59930565173291) (lf 59930565173291)) (node (lf 3473755) (lf 6272586616372495335436) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 981868290710913048) (lf 122052099178518) (lf 1105927)) (node (lf 11879686289) (lf 1144008871808237612) (lf 11879686289) (lf 11879686289)) (node (lf 15101206673) (lf 1117002666804592712) (lf 15101206673) (lf 15101206673)) (node (lf 17114783975) (lf 134703329247300) (lf 17114783975) (lf 17114783975))) (node (node (lf 5435957257) (lf 136348502523956) (lf 7674611237864660615206) (lf 5435957257)) (node (lf 8523341879) (lf 1116987273641803820) (lf 8523341879) (lf 8523341879)) (node (lf 12765570287955625001034) (lf 9150621011627589025888) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3350935) (lf 882786895388639240) (lf 3350935) (lf 3350935))) (node (node (lf 990895282450497676) (lf 981901276059746388) (lf 7674755369545411149892) (lf 990895282450497676)) (node (lf 97926681115943860034904068) (lf 1144040757645852724) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101321437) (lf 909804098395127820) (lf 15101321437) (lf 15101321437)) (node (lf 3359035) (lf 111063023042568) (lf 3359035) (lf 3359035))) (node (node (lf 319497) (lf 9150359763266782461976) (lf 319497) (lf 319497)) (node (lf 51132458688581) (lf 8043699256020504772672) (lf 51132458688581) (lf 51132458688581)) (node (lf 69826438324327) (lf 1130525562596212762) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424613) (lf 7010528436916257636364) (lf 3424613) (lf 3424613)))) (node (node (node (lf 614411) (lf 900814492534374444) (lf 114361557975062) (lf 614411)) (node (lf 30239992635415) (lf 8265006130714777223212) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 1008918473831350348) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 1103496270666399806) (lf 2056411) (lf 2056411))) (node (node (lf 14161191059) (lf 1035927976698888203) (lf 8191237165519779430438) (lf 14161191059)) (node (lf 1144019871287591070) (lf 954868679756480564) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6241869901) (lf 138001460928574) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 122052099096584) (lf 3162383) (lf 3162383))) (node (node (lf 122058542669978) (lf 1008926172627337306) (lf 122058542669978) (lf 122058542669978)) (node (lf 8412670172896167501956) (lf 8265042165009354391606) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6778806341) (lf 138001058529300) (lf 6778806341) (lf 6778806341)) (node (lf 3211591) (lf 936857579513495560) (lf 3211591) (lf 3211591))) (node (node (lf 59926672416811) (lf 8264961083723387158552) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510062301381) (lf 8486484164185122619456) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958065) (lf 138002668584992) (lf 1958065) (lf 1958065)) (node (lf 3309935) (lf 693635708220522516) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 8191102047635353419796) (lf 1204357)) (node (lf 4228243499) (lf 918817893981454360) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 8486421118188385828936) (lf 14027448523) (lf 14027448523)) (node (lf 2056439) (lf 1130525563401519142) (lf 2056439) (lf 2056439))) (node (node (lf 253963) (lf 1116987274916986924) (lf 7674611231267590848538) (lf 253963)) (node (lf 136902151184567) (lf 918828889097732140) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967005383) (lf 9371954912317672259668) (lf 14967005383) (lf 14967005383)) (node (lf 1720444884026638398) (lf 1130525565817438282) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10256632915856606773254) (lf 954873081225707592) (lf 7674728336952530599984) (lf 10256632915856606773254)) (node (lf 1597507) (lf 1026932871938015284) (lf 1597507) (lf 1597507)) (node (lf 12913153249393756454942) (lf 16845832200) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244315) (lf 122052099178504) (lf 3244315) (lf 3244315))) (node (node (lf 12013887651) (lf 1117015862219309152) (lf 12013887651) (lf 12013887651)) (node (lf 13490512069) (lf 8412697182392592056374) (lf 13490512069) (lf 13490512069)) (node (lf 1892581) (lf 134701985955862) (lf 1892581) (lf 1892581)) (node (lf 3342673) (lf 7674512144379207122956) (lf 3342673) (lf 3342673)))) (node (node (node (lf 73733) (lf 116557292929035) (lf 7674737328758622568468) (lf 73733)) (node (lf 1450033) (lf 9372062965723380514840) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 8412724213885960978504) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007269) (lf 138001058758704) (lf 2007269) (lf 2007269))) (node (node (lf 1695879) (lf 119856096297012) (lf 104465953177632) (lf 1695879)) (node (lf 1414164371210584090) (lf 8412724198492798189612) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 16711852185) (lf 9371972930014716657754) (lf 16711852185) (lf 16711852185)) (node (lf 2105537) (lf 891789696731021320) (lf 2105537) (lf 2105537))) (node (node (lf 981871590588432522) (lf 954875280517398604) (lf 936857586492899398) (lf 981871590588432522)) (node (lf 14161633475) (lf 1117012562409111604) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612319) (lf 1130484879725854732) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260715) (lf 936842186350477320) (lf 3260715) (lf 3260715))) (node (node (lf 56628003266595) (lf 136348770959466) (lf 56628003266595) (lf 56628003266595)) (node (lf 120410416439491) (lf 1116992771199942710) (lf 120410416439491) (lf 120410416439491)) (node (lf 13355938164705535475786) (lf 137999044313114) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3162463) (lf 7674539165976971395084) (lf 3162463) (lf 3162463)))) (node (node (node (lf 581639) (lf 1026904286984699928) (lf 891803990382395414) (lf 581639)) (node (lf 3691421747) (lf 7822239236948668891180) (lf 3691421747) (lf 3691421747)) (node (lf 5704933443) (lf 8265096220299510841420) (lf 5704933443) (lf 5704933443)) (node (lf 16577781943) (lf 134703731900490) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456909) (lf 139646432870411) (lf 7674638259462424887334) (lf 11879456909)) (node (lf 69823216672799) (lf 900819985864507444) (lf 69823216672799) (lf 69823216672799)) (node (lf 121510733373595) (lf 9372063005305799114848) (lf 121510733373595) (lf 121510733373595)) (node (lf 3383707) (lf 999880487445102600) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 1026937272333533268) (lf 8191291226307494019142) (lf 2214846487)) (node (lf 125908377182403) (lf 7379562420672666271798) (lf 125908377182403) (lf 125908377182403)) (node (lf 17248821457) (lf 1130525561656688652) (lf 17248821457) (lf 17248821457)) (node (lf 3506491) (lf 882809985133166600) (lf 3506491) (lf 3506491))) (node (node (lf 1400875) (lf 900803493190074392) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 918839884214009920) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438291535) (lf 134701583253536) (lf 69826438291535) (lf 69826438291535)) (node (lf 3408231) (lf 7010555458514021908492) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1663115) (lf 954857688331354156) (lf 891820483057057814) (lf 1663115)) (node (lf 11437512784544503578646) (lf 9150449846254446313516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544308438262509879364) (lf 9150611993433217990732) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056413) (lf 1103490773510832196) (lf 2056413) (lf 2056413))) (node (node (lf 1220629) (lf 1116992772475125814) (lf 7674755353052736733222) (lf 1220629)) (node (lf 35738356162593) (lf 1035933474257109044) (lf 35738356162593) (lf 35738356162593)) (node (lf 12839366271999406669900) (lf 134700106678280) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3293455) (lf 765696601867108360) (lf 3293455) (lf 3293455))) (node (node (lf 53330676293657) (lf 1035947767908483083) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027628456416746422278) (lf 9371846809433940754486) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1892455) (lf 1103490770289606676) (lf 1892455) (lf 1892455)) (node (lf 3424585) (lf 999910174259494920) (lf 3424585) (lf 3424585))) (node (node (lf 7315267629) (lf 7379562404179991855128) (lf 7315267629) (lf 7315267629)) (node (lf 990906280989769924) (lf 8412724209487914467392) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1712305) (lf 1103475378334548006) (lf 1712305) (lf 1712305)) (node (lf 3391859) (lf 891794094777614356) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 891794094777696276) (lf 155653)) (node (lf 103365905588394) (lf 7527172385566955733016) (lf 103365905588394) (lf 103365905588394)) (node (lf 1695823) (lf 1026926275271098432) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 138001058676774) (lf 974947) (lf 974947))) (node (node (lf 9887797121270329483268) (lf 1008900880973791243) (lf 936859778536783894) (lf 9887797121270329483268)) (node (lf 135802505339063) (lf 8265042159511796252716) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916741) (lf 9372062994310682837068) (lf 14295916741) (lf 14295916741)) (node (lf 2007261) (lf 1130525565414785092) (lf 2007261) (lf 2007261))) (node (node (lf 10268876947) (lf 981890277923356683) (lf 999900283755282474) (lf 10268876947)) (node (lf 106115691421873) (lf 954873077803057204) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101305045) (lf 137999044263944) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 909811792090447880) (lf 3162391) (lf 3162391))) (node (node (lf 87046201075363972919787536) (lf 1117012563684425818) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15503843527) (lf 8486421108292781178934) (lf 15503843527) (lf 15503843527)) (node (lf 13208400238163494748198) (lf 1130517865612050452) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3260747) (lf 666609712141336588) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335431) (lf 3359103) (lf 7305703368091958116372) (lf 1335431)) (node (lf 11879702699) (lf 981868288764755992) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 8265096218100487585864) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 138001058709546) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044590002182) (lf 105557411659787) (lf 1071957876719599642) (lf 81605370723245044590002182)) (node (lf 1116998273120780440) (lf 8412670155297269645356) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2040021) (lf 9150621005030519259220) (lf 2040021) (lf 2040021)) (node (lf 9445881521099734106302) (lf 1130534362313244752) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 18143619751945) (lf 1008916277022687304) (lf 891817192172601406) (lf 18143619751945)) (node (lf 5570617411) (lf 981901273039798324) (lf 5570617411) (lf 5570617411)) (node (lf 140202833862875) (lf 134703462531080) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211553) (lf 855775192826560520) (lf 3211553) (lf 3211553))) (node (node (lf 434221) (lf 1117018060974129252) (lf 434221) (lf 434221)) (node (lf 1712329) (lf 8412724203990356328502) (lf 1712329) (lf 1712329)) (node (lf 2040037) (lf 138001460477974) (lf 2040037) (lf 2040037)) (node (lf 3424597) (lf 747674506507763724) (lf 3424597) (lf 3424597)))) (node (node (node (lf 172037) (lf 83571943833624) (lf 999883785980035094) (lf 172037)) (node (lf 4362477585) (lf 954857684640104492) (lf 4362477585) (lf 4362477585)) (node (lf 15101206735) (lf 8486529204579442917448) (lf 15101206735) (lf 15101206735)) (node (lf 8121147447) (lf 1130514568956166192) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 125353654517812) (lf 130854232637472) (lf 1187857)) (node (lf 4362592311) (lf 8486529189186280128556) (lf 4362592311) (lf 4362592311)) (node (lf 52233044189259) (lf 1144034160576118874) (lf 52233044189259) (lf 52233044189259)) (node (lf 3219847) (lf 81365337014280) (lf 3219847) (lf 3219847))) (node (node (lf 14832328845) (lf 1035940071326973963) (lf 1071971072872398928) (lf 14832328845)) (node (lf 55531042021443) (lf 1117015860944044084) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690051105) (lf 1103473177566429196) (lf 53332690051105) (lf 53332690051105)) (node (lf 3424565) (lf 909823886718533640) (lf 3424565) (lf 3424565))) (node (node (lf 127005875364007) (lf 1144050653250650123) (lf 127005875364007) (lf 127005875364007)) (node (lf 981896882577490058) (lf 8265042170506912530496) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315742821) (lf 134702523695130) (lf 7315742821) (lf 7315742821)) (node (lf 3342687) (lf 6494001588452941152268) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4899086345) (lf 1116976279532273688) (lf 882802288551657494) (lf 4899086345)) (node (lf 417811) (lf 819749697295401004) (lf 417811) (lf 417811)) (node (lf 14295916739) (lf 9371900864724097204300) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161204) (lf 134705074077790) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1543675923) (lf 918834388870463542) (lf 936849888703545382) (lf 1543675923)) (node (lf 140200686117039) (lf 1026920777309929524) (lf 140200686117039) (lf 140200686117039)) (node (lf 9224371956933029675162) (lf 1117019159479009382) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326217) (lf 93461307113480) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 116555346771979) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 8412580088802280210486) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181492323) (lf 137998641659924) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 1071961172301299720) (lf 3375425) (lf 3375425))) (node (node (lf 783720904639398026) (lf 1026904284635496472) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344827939109294114897932) (lf 8412670166292385923136) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911055) (lf 134702925594656) (lf 16040911055) (lf 16040911055)) (node (lf 3391851) (lf 909828289194442764) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286731) (lf 3473785) (lf 6494001592850987663380) (lf 286731)) (node (lf 103365905588364) (lf 8412616101106624823320) (lf 103365905588364) (lf 103365905588364)) (node (lf 7449747535) (lf 9371981922920320254016) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 1103490771497566246) (lf 811059) (lf 811059))) (node (node (lf 13758472325) (lf 1026915282369413164) (lf 6272640667264605274138) (lf 13758472325)) (node (lf 855785096552530086) (lf 9150485875051465343020) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14295802005) (lf 981901274113589332) (lf 14295802005) (lf 14295802005)) (node (lf 2089087) (lf 1103496271203270726) (lf 2089087) (lf 2089087))) (node (node (lf 14295408773) (lf 105562445267008) (lf 882806693846089776) (lf 14295408773)) (node (lf 141300197695665) (lf 1035937872303685684) (lf 141300197695665) (lf 141300197695665)) (node (lf 1810645) (lf 137999849668616) (lf 1810645) (lf 1810645)) (node (lf 3293463) (lf 96760244731912) (lf 3293463) (lf 3293463))) (node (node (lf 2886000675) (lf 1026943869403299936) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 8043735279319965663286) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 137999044263958) (lf 16040911047) (lf 16040911047)) (node (lf 3457357) (lf 6272559594774731063308) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597579) (lf 3473791) (lf 855785094202769428) (lf 1597579)) (node (lf 11745452199) (lf 9150593950447406153752) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 9150539933640156676168) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 1130512369530224682) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 112159514787892) (lf 792724797103849504) (lf 1433745)) (node (lf 4228276267) (lf 9371900847131911159852) (lf 4228276267) (lf 4228276267)) (node (lf 1843353) (lf 8412724223781565628506) (lf 1843353) (lf 1843353)) (node (lf 17249067257) (lf 693631310173929480) (lf 17249067257) (lf 17249067257))) (node (node (lf 1269787) (lf 109960223342664) (lf 1071961177267748926) (lf 1269787)) (node (lf 13356277955) (lf 116555346772020) (lf 13356277955) (lf 13356277955)) (node (lf 15101321375) (lf 134704133701640) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 936839987327189000) (lf 3227943) (lf 3227943))) (node (node (lf 3557138437) (lf 126452897759334) (lf 3557138437) (lf 3557138437)) (node (lf 99739700883462732043010058) (lf 8486529194683838267446) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084363) (lf 138001997414422) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359067) (lf 909804095509020684) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 900803497418096664) (lf 107756703186966) (lf 13221601413)) (node (lf 12953460911) (lf 1035922479140732972) (lf 12953460911) (lf 12953460911)) (node (lf 14027432081) (lf 1035937872572366920) (lf 14027432081) (lf 14027432081)) (node (lf 17114800375) (lf 1130534360165761072) (lf 17114800375) (lf 17114800375))) (node (node (lf 5435957261) (lf 9060565044) (lf 936857579513495584) (lf 5435957261)) (node (lf 35738356211759) (lf 1035922479409578028) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909905995) (lf 9150612004428334268512) (lf 52232909905995) (lf 52232909905995)) (node (lf 3285391) (lf 792714901499052040) (lf 3285391) (lf 3285391))) (node (node (lf 120956615032972) (lf 1117004867103031372) (lf 7674737351848366751806) (lf 120956615032972)) (node (lf 55531042086981) (lf 1144039658134208564) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348640) (lf 1130507969470382092) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3408183) (lf 104465953177608) (lf 3408183) (lf 3408183))) (node (node (lf 1035927981531652230) (lf 7379472332187444281368) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51132727140427) (lf 9150485886046581620800) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315693613) (lf 1130512368456482842) (lf 7315693613) (lf 7315693613)) (node (lf 3514795) (lf 7453232280287582666764) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106507) (lf 94567328546860) (lf 107764488110102) (lf 106507)) (node (lf 3557187605) (lf 7527136367765052981292) (lf 3557187605) (lf 3557187605)) (node (lf 1728659) (lf 9150566957436944203852) (lf 1728659) (lf 1728659)) (node (lf 17249018041) (lf 1130511271360757822) (lf 17249018041) (lf 17249018041))) (node (node (lf 5570256915) (lf 1008906381418037302) (lf 7305793449980110340134) (lf 5570256915)) (node (lf 864796144030826654) (lf 1144014369366392884) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810525) (lf 16845283336) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 108856348950536) (lf 3260685) (lf 3260685))) (node (node (lf 12819095707) (lf 1144030862645379156) (lf 12819095707) (lf 12819095707)) (node (lf 8412634141899923931268) (lf 7527172402059630149686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 1130496974890811412) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 999906875724562440) (lf 3547567) (lf 3547567))) (node (node (lf 1417261) (lf 1143997876691959832) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 9371900858127027437632) (lf 121509793849541) (lf 121509793849541)) (node (lf 1144045712428351662) (lf 138001997414432) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3162479) (lf 7674755338759085572108) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 7305658332095684329492) (lf 77978150488493595035746308)) (node (lf 4228259887) (lf 9371846792941266337816) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 7822338331533634011208) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 1103496269055787046) (lf 2007267) (lf 2007267))) (node (node (lf 253969) (lf 94567060553772) (lf 7231889373497756303386) (lf 253969)) (node (lf 1107989974287311014) (lf 8265060173910305767468) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1827015) (lf 8486511196778003169364) (lf 1827015) (lf 1827015)) (node (lf 1720444884563640414) (lf 1130534361642156102) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10256524826167014998022) (lf 1144019866924613643) (lf 1071957878195994672) (lf 10256524826167014998022)) (node (lf 1153027620231151792) (lf 954875276826345524) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 69825498701915) (lf 138000520839176) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490073) (lf 108856349032456) (lf 3490073) (lf 3490073))) (node (node (lf 11476983971) (lf 123154631311456) (lf 11476983971) (lf 11476983971)) (node (lf 1477224663142137864) (lf 9150539923744552026166) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15503777959) (lf 137999849668630) (lf 15503777959) (lf 15503777959)) (node (lf 3244369) (lf 7231790286609372577804) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7158066364012550996100) (lf 100064618266635) (lf 7305766418486741418004) (lf 7158066364012550996100)) (node (lf 16040452263) (lf 9150620972045170425880) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 981894677043822664) (lf 53331750395977) (lf 53331750395977)) (node (lf 958549) (lf 1130525563669954602) (lf 958549) (lf 958549))) (node (node (lf 1695883) (lf 119852807651335) (lf 936839987327189024) (lf 1695883)) (node (lf 172627486720026) (lf 981879283881033772) (lf 172627486720026) (lf 172627486720026)) (node (lf 15101239497) (lf 8486529214475047567450) (lf 15101239497) (lf 15101239497)) (node (lf 2105593) (lf 792710503452475400) (lf 2105593) (lf 2105593))) (node (node (lf 10671579283) (lf 1144024265575612488) (lf 999906881764573252) (lf 10671579283)) (node (lf 13624729795) (lf 1026940568519524404) (lf 13624729795) (lf 13624729795)) (node (lf 17114587355) (lf 134706147213320) (lf 17114587355) (lf 17114587355)) (node (lf 3162411) (lf 101166478606344) (lf 3162411) (lf 3162411))) (node (node (lf 3691372583) (lf 1117019160754192486) (lf 3691372583) (lf 3691372583)) (node (lf 113813212455107) (lf 1035927976967716918) (lf 113813212455107) (lf 113813212455107)) (node (lf 59930564976683) (lf 138003608223766) (lf 59930564976683) (lf 59930564976683)) (node (lf 3490139) (lf 7010456379322219577356) (lf 3490139) (lf 3490139)))) (node (node (node (lf 73735) (lf 981868287690473483) (lf 792724797103849494) (lf 73735)) (node (lf 12953460881) (lf 7084369473998944649260) (lf 12953460881) (lf 12953460881)) (node (lf 8265082710607389065360) (lf 1144024264971468872) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2089207) (lf 138001864130628) (lf 2089207) (lf 2089207))) (node (node (lf 3288604689) (lf 136347495333899) (lf 828759099599880230) (lf 3288604689)) (node (lf 8523341871) (lf 1144008871808679980) (lf 8523341871) (lf 8523341871)) (node (lf 12765570287955625000986) (lf 9371981940512506298464) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3449251) (lf 891794094777597960) (lf 3449251) (lf 3449251))) (node (node (lf 120958896734348) (lf 981901273039798283) (lf 8191291225207982391364) (lf 120958896734348)) (node (lf 117111478853827) (lf 136347495776308) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101321425) (lf 1130514566540247052) (lf 15101321425) (lf 15101321425)) (node (lf 3391803) (lf 114361557975048) (lf 3391803) (lf 3391803))) (node (node (lf 3288653833) (lf 9371720692151699734552) (lf 3288653833) (lf 3288653833)) (node (lf 59928551710789) (lf 8265060184905422045248) (lf 59928551710789) (lf 59928551710789)) (node (lf 61030076833871) (lf 1130534358689366042) (lf 61030076833871) (lf 61030076833871)) (node (lf 3457381) (lf 7453250294686092181516) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1155211) (lf 900814492802809900) (lf 122058139484182) (lf 1155211)) (node (lf 34638307581975) (lf 8412580083304722071596) (lf 34638307581975) (lf 34638307581975)) (node (lf 51132995625029) (lf 9150593979034708475980) (lf 51132995625029) (lf 51132995625029)) (node (lf 893021) (lf 1130517868430622782) (lf 893021) (lf 893021))) (node (node (lf 12013756563) (lf 100062672109579) (lf 8781532975879558823974) (lf 12013756563)) (node (lf 9371810785588483047582) (lf 981890277923356724) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510321749) (lf 134699569741832) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 130849265860616) (lf 3211535) (lf 3211535))) (node (node (lf 35736342749209) (lf 1026940568519524363) (lf 35736342749209) (lf 35736342749209)) (node (lf 1630279) (lf 8412616117599299239990) (lf 1630279) (lf 1630279)) (node (lf 13134604257418382426180) (lf 1103486372243030036) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227975) (lf 999907975236206600) (lf 3227975) (lf 3227975))) (node (node (lf 3020251149) (lf 8412535036313332006936) (lf 3020251149) (lf 3020251149)) (node (lf 114912724033677) (lf 981890278997311552) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040730801) (lf 138003608223776) (lf 16040730801) (lf 16040730801)) (node (lf 3342703) (lf 747678904554274836) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 8781397857995132813332) (lf 1335429)) (node (lf 7449468971) (lf 9150503878454858579992) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 918844282260521032) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 1103512761730449446) (lf 2023651) (lf 2023651))) (node (node (lf 385035) (lf 1144008871808172043) (lf 8191120065332397817882) (lf 385035)) (node (lf 136901614297241) (lf 9150503889449974857772) (lf 136901614297241) (lf 136901614297241)) (node (lf 16577716423) (lf 8486529211176512684116) (lf 16577716423) (lf 16577716423)) (node (lf 141304358887615) (lf 1130534361910591562) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1253401) (lf 954873081494143048) (lf 8191237171017337569328) (lf 1253401)) (node (lf 4765294659) (lf 1035940071326974004) (lf 4765294659) (lf 4765294659)) (node (lf 105785658228184424664121374) (lf 134702925594632) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277083) (lf 130849265942536) (lf 3277083) (lf 3277083))) (node (node (lf 15235113123) (lf 1144037459715145824) (lf 15235113123) (lf 15235113123)) (node (lf 14027399367) (lf 8486484158687564480566) (lf 14027399367) (lf 14027399367)) (node (lf 16711999717) (lf 138000520839190) (lf 16711999717) (lf 16711999717)) (node (lf 3277139) (lf 8191020978444014092300) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630585349) (lf 119855827861515) (lf 8781587009179482718228) (lf 4630585349)) (node (lf 35737416622125) (lf 819749693805723692) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632502292496) (lf 8486511190180933402696) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007253) (lf 1130507971886301232) (lf 2007253) (lf 2007253))) (node (node (lf 1433759) (lf 123154362794036) (lf 107764488110112) (lf 1433759)) (node (lf 12953559213) (lf 8486511174787770613804) (lf 12953559213) (lf 12953559213)) (node (lf 15101141145) (lf 1035947768177016922) (lf 15101141145) (lf 15101141145)) (node (lf 17248821441) (lf 909804095508938760) (lf 17248821441) (lf 17248821441))) (node (node (lf 10403094669) (lf 981896874993221643) (lf 999907981276201030) (lf 10403094669)) (node (lf 15235375299) (lf 1144034160575987764) (lf 15235375299) (lf 15235375299)) (node (lf 17114587343) (lf 134699569823756) (lf 17114587343) (lf 17114587343)) (node (lf 3326251) (lf 101166881308680) (lf 3326251) (lf 3326251))) (node (node (lf 56628540137507) (lf 139647037456490) (lf 56628540137507) (lf 56628540137507)) (node (lf 981897982156300482) (lf 1144014369366818870) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13355938164705535475754) (lf 1103473178505953306) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3211615) (lf 8191048000041778364428) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1368199) (lf 1035911486239457304) (lf 936839987327189014) (lf 1368199)) (node (lf 434227) (lf 8043600165833586163756) (lf 434227) (lf 434227)) (node (lf 5704933395) (lf 8412670172889455689804) (lf 5704933395) (lf 5704933395)) (node (lf 2023607) (lf 138002266783818) (lf 2023607) (lf 2023607))) (node (node (lf 14026940557) (lf 864791193073483830) (lf 855785095410728998) (lf 14026940557)) (node (lf 96114251527134608588390430) (lf 918834384642424884) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610245066907) (lf 9150621013826612281444) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 1071938082556772360) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 1026937269984591883) (lf 8191291228506517274698) (lf 4228128799)) (node (lf 125907840344261) (lf 7527136373262611120182) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564942032) (lf 134700106694676) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522875) (lf 891817184522125320) (lf 3522875) (lf 3522875))) (node (node (lf 7181017131) (lf 918817891967991832) (lf 7181017131) (lf 7181017131)) (node (lf 44535388872717) (lf 9150503900445091135552) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 138000118136864) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3424615) (lf 7231916387398939181068) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1155085) (lf 981879282806915079) (lf 909834881834975254) (lf 1155085)) (node (lf 11437512780695877238806) (lf 9371810775139363586092) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308438262509879316) (lf 9371972922318135263308) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056381) (lf 1130514570298343492) (lf 2056381) (lf 2056381))) (node (node (lf 46732801155093) (lf 1144014369970962486) (lf 8191291208715307974694) (lf 46732801155093)) (node (lf 175926223028272) (lf 105560230330420) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305051) (lf 137998641561608) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 792718200033984520) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293649) (lf 1035947770391609434) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217785703672605851654) (lf 7822338321638029361206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 56631493189671) (lf 1130512368053829652) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457353) (lf 1071967769371164680) (lf 3457353) (lf 3457353))) (node (node (lf 103915728511147) (lf 8043645190834743672856) (lf 103915728511147) (lf 103915728511147)) (node (lf 8117504253868195217548) (lf 8486511185782886891584) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248690353) (lf 1130496976098770982) (lf 17248690353) (lf 17248690353)) (node (lf 3424627) (lf 936830091722407956) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 548869) (lf 3408249) (lf 936830091722489876) (lf 548869)) (node (lf 96768634470540) (lf 7822320290746845429784) (lf 96768634470540) (lf 96768634470540)) (node (lf 5436465227) (lf 9150611986836148224064) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 1130507971215212582) (lf 974931) (lf 974931))) (node (node (lf 11611021453) (lf 1008900883859898412) (lf 747682203089240090) (lf 11611021453)) (node (lf 135802102669479) (lf 8412616112101741101100) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916693) (lf 8265123246295321624660) (lf 14295916693) (lf 14295916693)) (node (lf 2007229) (lf 1103512763743715396) (lf 2007229) (lf 2007229))) (node (node (lf 14295408787) (lf 1008911876090232843) (lf 1071957877793341482) (lf 14295408787)) (node (lf 106115691389105) (lf 981894675969933364) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305037) (lf 16441933832) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 999883785980035080) (lf 3211543) (lf 3211543))) (node (node (lf 1335331) (lf 1144034161180262490) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 918834386655871030) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13208400242012120989734) (lf 1130525562193559572) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3293515) (lf 5682263784414951669772) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597575) (lf 3383707) (lf 7453277320681902964756) (lf 1597575)) (node (lf 11879702695) (lf 9150566928849641881624) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 8412670170690432434248) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 1130507971483648042) (lf 2056371) (lf 2056371))) (node (node (lf 1187979) (lf 109960223064116) (lf 7453340374375221149722) (lf 1187979)) (node (lf 136351858475160) (lf 8486457131592242069548) (lf 136351858475160) (lf 136351858475160)) (node (lf 1745049) (lf 1117009263874359380) (lf 1745049) (lf 1745049)) (node (lf 9445881521099733975230) (lf 1130534363252768862) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1261025489527668744) (lf 1026930672914726919) (lf 909831590682116158) (lf 1261025489527668744)) (node (lf 6644359235) (lf 1008922871206674484) (lf 6644359235) (lf 6644359235)) (node (lf 123710025195679) (lf 138001997414408) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244321) (lf 882796790993436680) (lf 3244321) (lf 3244321))) (node (node (lf 827437) (lf 1117018059967332363) (lf 827437) (lf 827437)) (node (lf 1663051) (lf 1008906379203444790) (lf 1663051) (lf 1663051)) (node (lf 1876169) (lf 134703328296982) (lf 1876169) (lf 1876169)) (node (lf 3473749) (lf 765688905285681164) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630683653) (lf 83572212269080) (lf 91262015504406) (lf 4630683653)) (node (lf 11215908654132681342992) (lf 981879282806980652) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027432137) (lf 1026930673317609544) (lf 14027432137) (lf 14027432137)) (node (lf 8523800679) (lf 1103496269726875696) (lf 8523800679) (lf 8523800679))) (node (node (lf 1140957193) (lf 126452897726516) (lf 891820483057057824) (lf 1140957193)) (node (lf 4362592303) (lf 1026915280154820652) (lf 4362592303) (lf 4362592303)) (node (lf 52233044189211) (lf 9372063002007264231514) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227907) (lf 693635708220506120) (lf 3227907) (lf 3227907))) (node (node (lf 12684796045) (lf 112159515033676) (lf 1071978769453793374) (lf 12684796045)) (node (lf 46734412161093) (lf 1144037459110920244) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 1130494775330652172) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506485) (lf 936845484885409800) (lf 3506485) (lf 3506485))) (node (node (lf 819750800901554310) (lf 774702702281457688) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981897982089117834) (lf 8412616123096857378880) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742797) (lf 138001058578458) (lf 7315742797) (lf 7315742797)) (node (lf 3408225) (lf 828753600296828940) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4899151881) (lf 1116976279800709144) (lf 936845484885409814) (lf 4899151881)) (node (lf 12282388643) (lf 9150404810258172526636) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 8265123241897275113548) (lf 14295916691) (lf 14295916691)) (node (lf 25233924212) (lf 138003608961118) (lf 25233924212) (lf 25233924212))) (node (node (lf 1812111379) (lf 954863185621057590) (lf 999900283486847014) (lf 1812111379)) (node (lf 140200686117023) (lf 1035927976698888244) (lf 140200686117023) (lf 140200686117023)) (node (lf 9224371956933029609626) (lf 1144040757645885542) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178765) (lf 96760244649992) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 1117009264881107028) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 8486367065097252634678) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 1103473178103300116) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 891820483057057800) (lf 3408193) (lf 3408193))) (node (node (lf 95669055742090) (lf 1035911484024455192) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724082885) (lf 8486457142587358347328) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911023) (lf 138001460477984) (lf 16040911023) (lf 16040911023)) (node (lf 3441003) (lf 999900281742016524) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548875) (lf 3506553) (lf 828753600833699860) (lf 548875)) (node (lf 1433647) (lf 8486403077401597247512) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 1116998268758081600) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 1130512369261789222) (lf 679987) (lf 679987))) (node (node (lf 13758734477) (lf 1035922481355735084) (lf 828753601236353050) (lf 13758734477)) (node (lf 9076653869361651925158) (lf 9371846803936382615596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 9150566961834990714964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975227999) (lf 1130517868967493702) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 954846693886673028) (lf 1116998269764829248) (lf 891813893100847152) (lf 954846693886673028)) (node (lf 869299194305118384) (lf 109958276907060) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1810637) (lf 134701583253512) (lf 1810637) (lf 1810637)) (node (lf 3326231) (lf 12348293128) (lf 3326231) (lf 3326231))) (node (node (lf 3422871587) (lf 1026943869671735392) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453641) (lf 8265096208204882935862) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 16441933846) (lf 16040911015) (lf 16040911015)) (node (lf 3490125) (lf 6493920523659648335884) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335443) (lf 3506559) (lf 882806691967041556) (lf 1335443)) (node (lf 12819226795) (lf 1026904285038542872) (lf 12819226795) (lf 12819226795)) (node (lf 8781650092566125297862) (lf 9371900862525073948744) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056518695862450) (lf 1130514568553513002) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695889) (lf 116553870114823) (lf 101166210138144) (lf 1695889)) (node (lf 4228210715) (lf 8265123224305089069100) (lf 4228210715) (lf 4228210715)) (node (lf 2040009) (lf 8486511200076538052698) (lf 2040009) (lf 2040009)) (node (lf 2105599) (lf 76967961526280) (lf 2105599) (lf 2105599))) (node (node (lf 6107160603) (lf 109960491778120) (lf 891820490707484740) (lf 6107160603)) (node (lf 13624713411) (lf 1117009263874179124) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862863) (lf 138002668584968) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 999890383049900040) (lf 3260711) (lf 3260711))) (node (node (lf 6778429485) (lf 126450951569419) (lf 6778429485) (lf 6778429485)) (node (lf 99740291179273090748661770) (lf 1026920777712959542) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030211084331) (lf 138002265882646) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391835) (lf 936825693675896844) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221666949) (lf 918817895927611416) (lf 108856349032470) (lf 13221666949)) (node (lf 106114751766673) (lf 94565113954348) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206729) (lf 9150620998433449492552) (lf 15101206729) (lf 15101206729)) (node (lf 2040055) (lf 134702926594110) (lf 2040055) (lf 2040055))) (node (node (lf 2214731785) (lf 7113965579) (lf 828755801064947750) (lf 2214731785)) (node (lf 69823350956087) (lf 9150620983040286703660) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909905947) (lf 9371972933313251541088) (lf 52232909905947) (lf 52232909905947)) (node (lf 3318163) (lf 101165002031112) (lf 3318163) (lf 3318163))) (node (node (lf 120958896783508) (lf 1144026463994478603) (lf 7674737355146901635140) (lf 120958896783508)) (node (lf 97926090784102505085681668) (lf 126450951569460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457250336) (lf 1103490769752735756) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424567) (lf 107764488110088) (lf 3424567) (lf 3424567))) (node (node (lf 8486322024707295297670) (lf 8412490000317058220056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162635) (lf 9371846814931498893376) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315497005) (lf 1130514567479771162) (lf 7315497005) (lf 7315497005)) (node (lf 3375461) (lf 7674593209172499939340) (lf 3375461) (lf 3375461)))) (node (node (node (lf 221195) (lf 819749699509993516) (lf 108863999754262) (lf 221195)) (node (lf 1387172460461703188) (lf 7822284272944942678060) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14698569923) (lf 9371927886321861476428) (lf 14698569923) (lf 14698569923)) (node (lf 2039993) (lf 1130512370872401982) (lf 2039993) (lf 2039993))) (node (node (lf 10403094675) (lf 1026920777309929483) (lf 7453367402570055188518) (lf 10403094675)) (node (lf 1144019871287656622) (lf 900825483422728244) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6510321755) (lf 137999045009434) (lf 6510321755) (lf 6510321755)) (node (lf 3293453) (lf 111055640641544) (lf 3293453) (lf 3293453))) (node (node (lf 14966579355) (lf 1144030862041055243) (lf 14966579355) (lf 14966579355)) (node (lf 8412670170696942895236) (lf 7822320307239519846454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 1130500273425743892) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 1071964470836232200) (lf 3195205) (lf 3195205))) (node (node (lf 3288703019) (lf 7379517368183718068248) (lf 3288703019) (lf 3288703019)) (node (lf 112713566560397) (lf 8265123235300205346880) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105583) (lf 138002265882656) (lf 2105583) (lf 2105583)) (node (lf 3244399) (lf 8191264172823892541452) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 7453232284685629177876) (lf 1106053)) (node (lf 7449485359) (lf 7822338305145354944536) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 8043699260418551283784) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 1130517866820010022) (lf 2007251) (lf 2007251))) (node (node (lf 385041) (lf 94567328989228) (lf 7305676349792728727578) (lf 385041)) (node (lf 1107989974220161190) (lf 8412634126500250615852) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023647) (lf 1008922871877861460) (lf 2023647) (lf 2023647)) (node (lf 1720444884563640382) (lf 1103496271471706186) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256632912558071889926) (lf 918844284206678088) (lf 7305793455477668479024) (lf 10256632912558071889926)) (node (lf 1153027620231119024) (lf 981896874993221684) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 69825498701903) (lf 12348989448) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162395) (lf 111055640723464) (lf 3162395) (lf 3162395))) (node (node (lf 12013854883) (lf 1117015861950873696) (lf 12013854883) (lf 12013854883)) (node (lf 114912455614661) (lf 9371900852629469298742) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143297191) (lf 134701583253526) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260753) (lf 7305577262904345001996) (lf 3260753) (lf 3260753)))) (node (node (node (lf 872488965) (lf 109960223064075) (lf 7305793440084505690132) (lf 872488965)) (node (lf 16040583343) (lf 1116976278525526040) (lf 16040583343) (lf 16040583343)) (node (lf 53331750363153) (lf 9150566955237920948296) (lf 53331750363153) (lf 53331750363153)) (node (lf 958517) (lf 1103512761998884906) (lf 958517) (lf 958517))) (node (node (lf 1302663) (lf 119855827861556) (lf 101166478606368) (lf 1302663)) (node (lf 172627486654490) (lf 9150566939844758159404) (lf 172627486654490) (lf 172627486654490)) (node (lf 16711950549) (lf 1026940568922259546) (lf 16711950549) (lf 16711950549)) (node (lf 17249018049) (lf 101164465094664) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698143899) (lf 954875280248963148) (lf 1071964475802632260) (lf 14698143899)) (node (lf 14161600707) (lf 1035947767908483124) (lf 14161600707) (lf 14161600707)) (node (lf 14967070879) (lf 138004682096648) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 882798990016725000) (lf 3195179) (lf 3195179))) (node (node (lf 6912663591) (lf 1144040757645852683) (lf 6912663591) (lf 6912663591)) (node (lf 120410416455883) (lf 9150620988537844842550) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 134706147213334) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539291) (lf 7305604284502109274124) (lf 3539291) (lf 3539291)))) (node (node (node (lf 188423) (lf 1008889888475185176) (lf 101166210138134) (lf 188423)) (node (lf 864788446912544912) (lf 7379517379178834346028) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 9372062992111659581512) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 134703463465030) (lf 17114783927) (lf 17114783927))) (node (node (lf 5436088337) (lf 136348770959412) (lf 7231916401692590342182) (lf 5436088337)) (node (lf 8523341855) (lf 9372062976718496792620) (lf 8523341855) (lf 8523341855)) (node (lf 12765570287955624935450) (lf 1117015860944126048) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3514795) (lf 909808493555515400) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 981901276328181844) (lf 7674755370644922777670) (lf 1302559)) (node (lf 117111747289283) (lf 139646433312820) (lf 117111747289283) (lf 117111747289283)) (node (lf 17248821471) (lf 1103496267310956556) (lf 17248821471) (lf 17248821471)) (node (lf 3440955) (lf 122058139484168) (lf 3440955) (lf 3440955))) (node (node (lf 401417) (lf 819738698689445912) (lf 401417) (lf 401417)) (node (lf 42336231399437) (lf 8412634137495366893632) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324303) (lf 134701314785312) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506533) (lf 8191120057635816423436) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1269899) (lf 918828891312324652) (lf 130854232637462) (lf 1269899)) (node (lf 65424633159703) (lf 8486367059599694495788) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 9371954907919625748556) (lf 46734814781461) (lf 46734814781461)) (node (lf 208914994790492) (lf 1130525565012131902) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 14161240211) (lf 100064887128118) (lf 7674737338654227218470) (lf 14161240211)) (node (lf 1144019320927797406) (lf 1008911876090232884) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510321741) (lf 137998104625160) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 84664543035400) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293663) (lf 1026940571136852058) (lf 53330676293663) (lf 53330676293663)) (node (lf 56629748359235) (lf 900819988146356278) (lf 56629748359235) (lf 56629748359235)) (node (lf 15369789637) (lf 1130507970007253012) (lf 15369789637) (lf 15369789637)) (node (lf 3260743) (lf 1071965570347876360) (lf 3260743) (lf 3260743))) (node (node (lf 7315234859) (lf 819738702179123224) (lf 7315234859) (lf 7315234859)) (node (lf 121510062301325) (lf 9150566950839874437184) (lf 121510062301325) (lf 121510062301325)) (node (lf 2105553) (lf 134706147213344) (lf 2105553) (lf 2105553)) (node (lf 3482023) (lf 792714901499068436) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 6494019607249497178132) (lf 1597573)) (node (lf 4228243495) (lf 8412670144302153367576) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 9150503904843137646664) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 1130534359494672422) (lf 2023635) (lf 2023635))) (node (node (lf 647179) (lf 100064618266676) (lf 855785094605422618) (lf 647179)) (node (lf 136902151184537) (lf 9371864818334892130348) (lf 136902151184537) (lf 136902151184537)) (node (lf 135254830104774) (lf 1026937270387376212) (lf 135254830104774) (lf 135254830104774)) (node (lf 140204310388927) (lf 1103503968455868496) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143619768341) (lf 981894678989979720) (lf 7674737344151785357360) (lf 18143619768341)) (node (lf 5033730115) (lf 112157300195380) (lf 5033730115) (lf 5033730115)) (node (lf 12913288357932668928030) (lf 138001460477960) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293467) (lf 765703198936973320) (lf 3293467) (lf 3293467))) (node (node (lf 1017911383730471075) (lf 1144037459110920203) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 14027399367) (lf 981884781439172662) (lf 14027399367) (lf 14027399367)) (node (lf 15504023753) (lf 16443179030) (lf 15504023753) (lf 15504023753)) (node (lf 3342675) (lf 8781316788803793485836) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1409392645) (lf 123154362793995) (lf 747682203089190934) (lf 1409392645)) (node (lf 4362477615) (lf 864785690750517292) (lf 4362477615) (lf 4362477615)) (node (lf 12396644407632502259728) (lf 1008916274808094792) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023543) (lf 1103489672657010736) (lf 2023543) (lf 2023543))) (node (node (lf 1695903) (lf 123154631229492) (lf 108863999754272) (lf 1695903)) (node (lf 1581245) (lf 1008900881645305900) (lf 1581245) (lf 1581245)) (node (lf 16711950489) (lf 9150621008329054142554) (lf 16711950489) (lf 16711950489)) (node (lf 3162371) (lf 936825693675814920) (lf 3162371) (lf 3162371))) (node (node (lf 12684845205) (lf 981896878281670732) (lf 1071965575314260038) (lf 12684845205)) (node (lf 8338874188302428700867) (lf 1026943867054456884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114587295) (lf 1130488178260787212) (lf 17114587295) (lf 17114587295)) (node (lf 3309873) (lf 855780690384781320) (lf 3309873) (lf 3309873))) (node (node (lf 88859811120685952352403462) (lf 139646433312779) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 9372062982216054931510) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13355938164705535279146) (lf 1130494776270176282) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3244383) (lf 8781343810401557757964) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1630343) (lf 1035911484024225803) (lf 999890383049900054) (lf 1630343)) (node (lf 3557187619) (lf 8264961094718503436332) (lf 3557187619) (lf 3557187619)) (node (lf 12470404363979179180050) (lf 8486457149184428113996) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2039929) (lf 114361558278224) (lf 2039929) (lf 2039929))) (node (node (lf 14027202705) (lf 864791188308672523) (lf 882806693175001126) (lf 14027202705)) (node (lf 106115691372719) (lf 954863182198259764) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245001371) (lf 1117018059967381604) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 84664140349448) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 1035944471588290644) (lf 6375612447) (lf 6375612447)) (node (lf 125908377215173) (lf 7822284278442500816950) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859683) (lf 137998641578004) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 909831583300042760) (lf 3277119) (lf 3277119))) (node (node (lf 7181033515) (lf 954846689523826712) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939109294114947140) (lf 9371864829330008408128) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584176538449985582) (lf 138000520839200) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3457383) (lf 7305703363693911605260) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9887652990688889487364) (lf 981879286095626284) (lf 936856480001851414) (lf 9887652990688889487364)) (node (lf 105015777091763) (lf 7527172396562072010796) (lf 105015777091763) (lf 105015777091763)) (node (lf 12544308434414017740820) (lf 9150621000632472748108) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105589) (lf 936856482484977732) (lf 2105589) (lf 2105589))) (node (node (lf 10182836929063844724740) (lf 1144014369366392843) (lf 828759099868315690) (lf 10182836929063844724740)) (node (lf 175926223028256) (lf 1116998268757737524) (lf 175926223028256) (lf 175926223028256)) (node (lf 14832853205) (lf 16441851912) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 101165404733448) (lf 3178773) (lf 3178773))) (node (node (lf 10625612834976808763408) (lf 119856096428122) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12027736546106405347334) (lf 8043699250522946633782) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029808136231) (lf 1103492969312894996) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490121) (lf 999913472794427400) (lf 3490121) (lf 3490121))) (node (node (lf 97318390292621) (lf 8412580072309605793816) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769868) (lf 1008911876761583680) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140753461969072) (lf 1103478676869480486) (lf 140753461969072) (lf 140753461969072)) (node (lf 3473779) (lf 999880487445118996) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 548871) (lf 3424633) (lf 999880487445200916) (lf 548871)) (node (lf 846773498580123788) (lf 8043681219631762702360) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465223) (lf 1035933474525855808) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 1103489671985922086) (lf 974899) (lf 974899))) (node (node (lf 13758505101) (lf 1026915279751708679) (lf 765696601867157530) (lf 13758505101)) (node (lf 105015642841255) (lf 8486403088396713525292) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832804037) (lf 8412697198885266473044) (lf 14832804037) (lf 14832804037)) (node (lf 1810621) (lf 1130534361507938372) (lf 1810621) (lf 1810621))) (node (node (lf 10268876933) (lf 1026926277217255488) (lf 7453340383171314171946) (lf 10268876933)) (node (lf 141300197744825) (lf 1008916274136809524) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843421) (lf 16844587016) (lf 1843421) (lf 1843421)) (node (lf 3227927) (lf 1071941381091704840) (lf 3227927) (lf 3227927))) (node (node (lf 319523) (lf 1144034160575987723) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 9150503894947532996662) (lf 1646665) (lf 1646665)) (node (lf 15504007367) (lf 1103512760522489876) (lf 15504007367) (lf 15504007367)) (node (lf 3342667) (lf 666609712812425228) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204363) (lf 3408255) (lf 7674638249566820237332) (lf 1204363)) (node (lf 12819243183) (lf 8412724187497681911832) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 8486457146985404858440) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 1130511270018580522) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 109955995041803) (lf 8191210137324945391642) (lf 1187975)) (node (lf 1116998273120780440) (lf 954857686116761644) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1843401) (lf 1144030862041235540) (lf 1843401) (lf 1843401)) (node (lf 9445881521099197104318) (lf 666609712007053320) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12416393365) (lf 1026930675263766600) (lf 936853188446388286) (lf 12416393365)) (node (lf 5570650179) (lf 1026937269984591924) (lf 5570650179) (lf 5570650179)) (node (lf 15101321423) (lf 134703730999304) (lf 15101321423) (lf 15101321423)) (node (lf 3277089) (lf 891803990382395400) (lf 3277089) (lf 3277089))) (node (node (lf 434181) (lf 1117018061242564708) (lf 434181) (lf 434181)) (node (lf 58829979623499) (lf 9150593966940080570422) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040009) (lf 138001863180310) (lf 2040009) (lf 2040009)) (node (lf 3490133) (lf 792710503452557324) (lf 3490133) (lf 3490133)))) (node (node (node (lf 565253) (lf 819738704125280280) (lf 96760244731926) (lf 565253)) (node (lf 106114751783085) (lf 1008900880973856812) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206733) (lf 9150611991234194735176) (lf 15101206733) (lf 15101206733)) (node (lf 8523800631) (lf 1130517867491098672) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731789) (lf 126450682724363) (lf 936856480001851424) (lf 2214731789)) (node (lf 4362592287) (lf 9150611975841031946284) (lf 4362592287) (lf 4362592287)) (node (lf 51133398278171) (lf 8486529217773582450784) (lf 51133398278171) (lf 51133398278171)) (node (lf 3252619) (lf 81366008102920) (lf 3252619) (lf 3252619))) (node (node (lf 14832279693) (lf 1117004866834595916) (lf 7305793463174249873470) (lf 14832279693)) (node (lf 55530505183301) (lf 125351439925300) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332555735073) (lf 1130496974353940492) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522869) (lf 999895880608120840) (lf 3522869) (lf 3522869))) (node (node (lf 1035923583015338118) (lf 6715389545532692463640) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 8486403099391829803072) (lf 1679437) (lf 1679437)) (node (lf 7315742765) (lf 1130507970409906202) (lf 7315742765) (lf 7315742765)) (node (lf 3440993) (lf 7231871351402665394188) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760533807327459983364) (lf 1143997877296545816) (lf 999895880608120854) (lf 79791760533807327459983364)) (node (lf 12282388627) (lf 9371765739143089799212) (lf 12282388627) (lf 12282388627)) (node (lf 1794259) (lf 8412697194487219961932) (lf 1794259) (lf 1794259)) (node (lf 2040055) (lf 134706147819630) (lf 2040055) (lf 2040055))) (node (node (lf 5570207763) (lf 954863185889493046) (lf 1071957877524906022) (lf 5570207763)) (node (lf 140200551833775) (lf 100062672109620) (lf 140200551833775) (lf 140200551833775)) (node (lf 9224362949183415074970) (lf 9372063008604333998182) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195149) (lf 12348211208) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 1117009263874179083) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167502018) (lf 864791191127326774) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 1130494775867523092) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 909834881834975240) (lf 3440961) (lf 3440961))) (node (node (lf 94569476931722) (lf 83569997676568) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510062301387) (lf 954868681233039424) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718415) (lf 134703328296992) (lf 17114718415) (lf 17114718415)) (node (lf 3457387) (lf 7453340366678639755276) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286739) (lf 3539321) (lf 7010510426915794632724) (lf 286739)) (node (lf 3288719403) (lf 900803495471939608) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 1144019866924957760) (lf 6375989323) (lf 6375989323)) (node (lf 13651122103079349665842) (lf 1103492970520854566) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7527046280383705464964) (lf 1035922479140667403) (lf 6494019610548032061466) (lf 7527046280383705464964)) (node (lf 1107989974287311026) (lf 7822338316140471222316) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1827027) (lf 9371927890719907987540) (lf 1827027) (lf 1827027)) (node (lf 69826975096895) (lf 1130525565549002822) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 30238247673875) (lf 1116998270033264704) (lf 909828291610361904) (lf 30238247673875)) (node (lf 9445602264933595545776) (lf 1117002666804314164) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1826911) (lf 138000118136840) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 104457765650440) (lf 3408153) (lf 3408153))) (node (node (lf 6644097059) (lf 1035951068658057312) (lf 6644097059) (lf 6644097059)) (node (lf 44535120437257) (lf 8412670160794827784246) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 16844587030) (lf 16577781959) (lf 16577781959)) (node (lf 3178833) (lf 828743704692031500) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597587) (lf 3539327) (lf 891813891221798932) (lf 1597587)) (node (lf 16040452267) (lf 9150611964845915668504) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 8412697192288196706376) (lf 1712209) (lf 1712209)) (node (lf 991349) (lf 1103496269324222506) (lf 991349) (lf 991349))) (node (node (lf 1302667) (lf 116553870114827) (lf 882796790993436704) (lf 1302667)) (node (lf 3422904347) (lf 8412697176895033917484) (lf 3422904347) (lf 3422904347)) (node (lf 1646745) (lf 9150593986731289870426) (lf 1646745) (lf 1646745)) (node (lf 17249067233) (lf 747674506507681800) (lf 17249067233) (lf 17249067233))) (node (node (lf 6107127827) (lf 1117002667811340360) (lf 909834889216999492) (lf 6107127827)) (node (lf 14161584323) (lf 1144030862041055284) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862815) (lf 134705073340424) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309863) (lf 1071947978161569800) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 1117019160485757030) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 9150611981338590085174) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 59930565173323) (lf 134704133701654) (lf 59930565173323) (lf 59930565173323)) (node (lf 3440987) (lf 693631310576697356) (lf 3440987) (lf 3440987)))) (node (node (node (lf 107762072780933) (lf 954846692946640920) (lf 114354578259990) (lf 107762072780933)) (node (lf 12953460909) (lf 1116987273641361452) (lf 12953460909) (lf 12953460909)) (node (lf 14027399313) (lf 9371981927318366765128) (lf 14027399313) (lf 14027399313)) (node (lf 16712130743) (lf 138001461477438) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473609) (lf 9329000500) (lf 7453250308979743342630) (lf 3288473609)) (node (lf 4228309039) (lf 9371981911925203976236) (lf 4228309039) (lf 4228309039)) (node (lf 52232909840411) (lf 1035951066711900256) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326211) (lf 855765297221763080) (lf 3326211) (lf 3326211))) (node (node (lf 120958896783500) (lf 1144026464867303500) (lf 8191246189211708604484) (lf 120958896783500)) (node (lf 97926681079912863791333380) (lf 1117019159478976564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401323032608) (lf 1130512367516958732) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3522871) (lf 108863999754248) (lf 3522871) (lf 3522871))) (node (node (lf 401447) (lf 774702705905336344) (lf 401447) (lf 401447)) (node (lf 44535388921869) (lf 7822338327135587500096) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 1130517866014703642) (lf 1957999) (lf 1957999)) (node (lf 3391845) (lf 828755799320117260) (lf 3391845) (lf 3391845)))) (node (node (node (lf 352267) (lf 864785690750451723) (lf 111063023042582) (lf 352267)) (node (lf 1499191) (lf 8043645201829859950636) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 8412724216084984234060) (lf 14698569875) (lf 14698569875)) (node (lf 2089211) (lf 1130514569895690302) (lf 2089211) (lf 2089211))) (node (node (lf 12013707411) (lf 1035927978913873974) (lf 7674728331454972461094) (lf 12013707411)) (node (lf 1144019871287656606) (lf 918839882200645684) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6241869909) (lf 137999850315814) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 114354578178056) (lf 3326221) (lf 3326221))) (node (node (lf 14966841503) (lf 1008926169741606923) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 8043681236124437119030) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930162520133) (lf 134702523645972) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162439) (lf 909835981346619400) (lf 3162439) (lf 3162439))) (node (node (lf 26941055131661) (lf 7527091320773662916632) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 8412697187890150195264) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958097) (lf 134704133701664) (lf 1958097) (lf 1958097)) (node (lf 3285391) (lf 8781559983183671934988) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 7674593213570546450452) (lf 1138821)) (node (lf 3154468903) (lf 8412634115505134338072) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 8412634141893413404744) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 1103503965637296166) (lf 2007219) (lf 2007219))) (node (node (lf 647185) (lf 1116987273641295883) (lf 7453250302382673575962) (lf 647185)) (node (lf 106115288719513) (lf 8486421102795223040044) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023623) (lf 9150593983432754987092) (lf 2023623) (lf 2023623)) (node (lf 1720444884563509310) (lf 1130517869235929162) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10256632915856673923078) (lf 918844284475113544) (lf 7453367408067613327408) (lf 10256632915856673923078)) (node (lf 1153027620096901296) (lf 1008918473160097844) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 69825498701855) (lf 16443179016) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195163) (lf 114354578259976) (lf 3195163) (lf 3195163))) (node (node (lf 15235080355) (lf 1117015860944044043) (lf 15235080355) (lf 15235080355)) (node (lf 13490512069) (lf 8265123229802647207990) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 138000118136854) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293521) (lf 7453151215494289850380) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409359877) (lf 112159246352395) (lf 7674728321559367811092) (lf 1409359877)) (node (lf 8781505959783715651750) (lf 1143997876692402200) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553310987325458780586000) (lf 9371927884122838220872) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 1130534359763107882) (lf 2040053) (lf 2040053))) (node (node (lf 1433735) (lf 119852807651339) (lf 882802288551657504) (lf 1433735)) (node (lf 172626681348122) (lf 9371927868729675431980) (lf 172626681348122) (lf 172626681348122)) (node (lf 15101239449) (lf 9150612001129799385178) (lf 15101239449) (lf 15101239449)) (node (lf 2105569) (lf 882782497342062600) (lf 2105569) (lf 2105569))) (node (node (lf 14698111123) (lf 954875276826345483) (lf 909835988728627270) (lf 14698111123)) (node (lf 15235342531) (lf 119853881704500) (lf 15235342531) (lf 15235342531)) (node (lf 140202699612367) (lf 1103463281961631756) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244331) (lf 891806189405683720) (lf 3244331) (lf 3244331))) (node (node (lf 30239724199971) (lf 136347495776267) (lf 30239724199971) (lf 30239724199971)) (node (lf 120410282221763) (lf 9371981917422762115126) (lf 120410282221763) (lf 120410282221763)) (node (lf 58830516477995) (lf 138004682096662) (lf 58830516477995) (lf 58830516477995)) (node (lf 3342685) (lf 7453178237092054122508) (lf 3342685) (lf 3342685)))) (node (node (node (lf 319495) (lf 1008889885857349643) (lf 882796790993436694) (lf 319495)) (node (lf 1466419) (lf 7527091331768779194412) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 8043735291414593568844) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 138001998348358) (lf 2023655) (lf 2023655))) (node (node (lf 5436219409) (lf 139647037456436) (lf 7305703377987562766374) (lf 5436219409)) (node (lf 69823216672815) (lf 864791188308672564) (lf 69823216672815) (lf 69823216672815)) (node (lf 12765561280206010400794) (lf 1144037459111002208) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3547567) (lf 936830091722391560) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 1008922874092453972) (lf 8191264204709729747014) (lf 2214846491)) (node (lf 125907840311491) (lf 1144050653250650164) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101305041) (lf 1130517865075179532) (lf 15101305041) (lf 15101305041)) (node (lf 3473723) (lf 130854232637448) (lf 3473723) (lf 3473723))) (node (node (lf 162730942447624) (lf 864774695634239512) (lf 162730942447624) (lf 162730942447624)) (node (lf 51132727140421) (lf 8486421113790339317824) (lf 51132727140421) (lf 51132727140421)) (node (lf 69826438324271) (lf 137999849668640) (lf 69826438324271) (lf 69826438324271)) (node (lf 3359079) (lf 828759097855049740) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1400971) (lf 954857688062918700) (lf 999903577189629974) (lf 1400971)) (node (lf 11437512784544503578662) (lf 864785693569187884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51132995510293) (lf 1026932872340865100) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105595) (lf 1130534361105285182) (lf 2105595) (lf 2105595))) (node (node (lf 945853788618653843) (lf 1116992772206690358) (lf 8191246172719034187814) (lf 945853788618653843)) (node (lf 1581121) (lf 1026926274868150324) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 81371712356360) (lf 6241820749) (lf 6241820749)) (node (lf 3260687) (lf 747682203089190920) (lf 3260687) (lf 3260687))) (node (node (lf 35736342700049) (lf 1035947770123173978) (lf 35736342700049) (lf 35736342700049)) (node (lf 56630151028807) (lf 9150485880549023481910) (lf 56630151028807) (lf 56630151028807)) (node (lf 134155788370116) (lf 1103489670777962516) (lf 134155788370116) (lf 134155788370116)) (node (lf 3342663) (lf 936859778536783880) (lf 3342663) (lf 3342663))) (node (node (lf 3288702989) (lf 9150404799263056248856) (lf 3288702989) (lf 3288702989)) (node (lf 121509793800333) (lf 9371927879724791709760) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105521) (lf 138004682096672) (lf 2105521) (lf 2105521)) (node (lf 3359091) (lf 101165002047508) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 828759098391920660) (lf 1138823)) (node (lf 7449468967) (lf 9150539907251877609496) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 9371864833728054919240) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 1130500274902138922) (lf 2023603) (lf 2023603))) (node (node (lf 385055) (lf 100059182432267) (lf 909828290133966874) (lf 385055)) (node (lf 105565532897432) (lf 8043735273822407524396) (lf 105565532897432) (lf 105565532897432)) (node (lf 1843413) (lf 9150611997831264501844) (lf 1843413) (lf 1843413)) (node (lf 140203773386943) (lf 1130525566220091472) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 13745439023113) (lf 981894679258415176) (lf 7674755358550294872112) (lf 13745439023113)) (node (lf 5570601027) (lf 1117004865827602484) (lf 5570601027) (lf 5570601027)) (node (lf 12913288357382577569822) (lf 134703328296968) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326235) (lf 792724797103849480) (lf 3326235) (lf 3326235))) (node (node (lf 434211) (lf 1035953265466703883) (lf 434211) (lf 434211)) (node (lf 1646791) (lf 9150566945342316298294) (lf 1646791) (lf 1646791)) (node (lf 2040039) (lf 16845832214) (lf 2040039) (lf 2040039)) (node (lf 3375445) (lf 693631310174011404) (lf 3375445) (lf 3375445)))) (node (node (node (lf 106501) (lf 126452897726475) (lf 101165404733462) (lf 106501)) (node (lf 4362477613) (lf 900814488306352172) (lf 4362477613) (lf 4362477613)) (node (lf 14027448525) (lf 9150593976835685220424) (lf 14027448525) (lf 14027448525)) (node (lf 8523817079) (lf 1103490772168654896) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695919) (lf 125353386082356) (lf 114361557975072) (lf 1695919)) (node (lf 1548461) (lf 9150593961442522431532) (lf 1548461) (lf 1548461)) (node (lf 1117015867118911640) (lf 9371981937213971415130) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3187075) (lf 999876089398525960) (lf 3187075) (lf 3187075))) (node (node (lf 14832328853) (lf 1008918476045942860) (lf 999910180299456586) (lf 14832328853)) (node (lf 1613893) (lf 1035951066443415604) (lf 1613893) (lf 1613893)) (node (lf 9371954918371161129118) (lf 134699569905676) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375413) (lf 882802288551657480) (lf 3375413) (lf 3375413))) (node (node (lf 100617059360931) (lf 139647305891946) (lf 100617059360931) (lf 100617059360931)) (node (lf 927853687049044106) (lf 7822320312737077985344) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13355929156955920744490) (lf 1130496975293464602) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3277151) (lf 765688905285763084) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4899020805) (lf 83571944275992) (lf 909820588183601174) (lf 4899020805)) (node (lf 450611) (lf 8412535047308448284716) (lf 450611) (lf 450611)) (node (lf 1745107) (lf 954875278302806092) (lf 1745107) (lf 1745107)) (node (lf 206716307161204) (lf 134704134553680) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 114361021636748) (lf 900819990092513334) (lf 891813892429758502) (lf 114361021636748)) (node (lf 106115691372703) (lf 981884780365135924) (lf 106115691372703) (lf 106115691372703)) (node (lf 120410684874907) (lf 1144039658134257764) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 2147663880) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 1035944469373550603) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 8043645207327418089526) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 1130488178797658132) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 936853181466918920) (lf 3309887) (lf 3309887))) (node (node (lf 90068884478223274941366282) (lf 981868287690702872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344237589254090412032012) (lf 8043735284817523802176) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503584176538181550126) (lf 16443179040) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3539303) (lf 855785093665898508) (lf 3539303) (lf 3539303)))) (node (node (node (lf 9887797105876965343236) (lf 1008900880973791239) (lf 999906875724562454) (lf 9887797105876965343236)) (node (lf 101717107957927) (lf 7822320301741961707564) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726246480931749908) (lf 1117004865827848268) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105565) (lf 1103496271069052996) (lf 2105565) (lf 2105565))) (node (node (lf 10182981044251920580612) (lf 900825487650652224) (lf 855785095679164458) (lf 10182981044251920580612)) (node (lf 175926222913568) (lf 1144019866924613684) (lf 175926222913568) (lf 175926222913568)) (node (lf 14832853197) (lf 16844505096) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 882790193923571720) (lf 3195157) (lf 3195157))) (node (node (lf 10625756950164884619280) (lf 1117012563415990362) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027736546106338197510) (lf 8265060179407863906358) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 65427854647335) (lf 1130514567077117972) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162443) (lf 1071971067906097160) (lf 3162443) (lf 3162443))) (node (node (lf 103915460059277) (lf 864774698452910104) (lf 103915460059277) (lf 103915460059277)) (node (lf 990904631520952460) (lf 9150593972437638709312) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974965) (lf 1130500274633703462) (lf 974965) (lf 974965)) (node (lf 3506547) (lf 792714901499150356) (lf 3506547) (lf 3506547)))))))
set_option maxRecDepth 524288 in
private def p41331 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5640af8db8a51738442be8e88a513204c37351758c1e19d48ba87f6a50f1b6434b528590261cd2941c157014601fc940c6f110221b9290ac419242949fe20884151d111b463bb80a30da21bea93ec6f5014549ee051837b0dea49e64008772a4ef06140f452758afa49c290ac0730ce24852939c67b0cee19bc312861905220c5c176527186420dfa937d1f5045a49b601681e8a4d708b40f452699bba05646cd52678ce2104420a925f9c86468c7204e69a3463a3a361c6c3245e482c92f8e691c45498e38381109cd321ec361925f046219ec33b866f00de498c18b82ed05e209bc0aa816f02d639a46cf526581d2495a931c6c324be38e2930c0790832030292fc2310cf619e43378281246a0bd292ed2590145495e92b80a2a4b7200438352598e0e200437a4e699a32015410a80cf1bc23714734812101d2495e37b9255a3360442929c0a30dea1b1c38381188e7b028c37c82450d9b1b3439e5251a4a237440b38d8aa4a3057c0b18db2a49f01b40378dbea49b035c0678d2ca4971744525524990221c0a361c6c30462016c0e282812495488e02a9222a40f481c36d4e699b3e399402a841701451b0e33d823100e6491c101887b0ce2006c01680312436493405480bd02aa05bc04783c5078e39a4016921b030a19ec1189247040601bc92480550d8637047248e4301d2105c26785b5075e48a4098471b8fde1c6a361c1d503da34a410d806f0ce210442da8ab303be1cd436186f30146034c6dc84cf1be5493633d82310cee19bc17882f505020c5a925ce3903aa3462924c67b0462491c101866f24920bd41408d9ea49300b490d80310ce202f40b783c51b36362c6d68db303da16d42678ab29cd339a46cb52178cf619dc33780a923f939a66ed8e1f1b7e38cc71680d3042a01b40748417099e001a43dc67b10f6485c0399243046239a41019247832607a2734d2431cd24916337830505020bb2921ce1d03a234d2920c2270cde189430c923f85ea0bc491ec305052148ee17b826f05d948e60af8110a46f08c414852178cf619e490b923582d6053a90bc87b245e089c337921705e148ce4098716a463046c0be522f8cf6082a916c8110edd48ae203805902c6028c37a86c70ee60de23c1c13101461c5c365c8130de5001e09887170e361b0c36586f30f06028c00383aa90f721ec73452298e361fbc3c146bf8d7e489e390817ea43319bc17880c105ee100c0be80a3240e1c82900c6250c32016c148920090f719bc90c887b1c960c1417892258152095243dd20b1c6e07b443d522381d24886051921f8dea487636387070225486e0b591f4a43321ec9058e37044e07b472552138e121fbc39652118cf619e40a652098e06204436d4e878e461bfe40986fe90f7482473483051c9621ec33781cf1c3a3a1c14082f4a41321ec3378e8705e121ee909887a9d0f08c41138e1d039e392a43dc67110fa21ec904920b1c6e188c30c80a902de05ac7528db71ba603a47439210a42f0c14734520b80ee482a90ac3e90781464603c91908e5f1b3439752138ce2188c30c816f02d63a946e984cf24233a6c907d1a30939483641387e390321f8a905c22d03c948266fb81591b6d481e40886f09d0f374c6fb920500da19ec33c8671099e2acc0ee8131029e053438b871b0092023c36186cb078e1bcc3c183ab01460c7406a8e8707e63a8a902c6710826103c901ce9323463a6a900c66f016a02dc17a51ff891604328fec31705e147ee31f91d90d2947e632291f78d2a1b6641186d9102b205433a51f58ce247ce03a8138a2d318fc8b442ef817e14fa176c2ef01760bb28f8c66f046a17ac8f7c0bd05e11d3e35685e10d451b5e36b874ea3db0acc8f2d1e50ea1471e8e38750a3d706540cb862ca3630af428691b08dab1b5440651e9a39e476641186d923b1479e15e863b0d11479636c88030cc5478e0438400a3c3190432f51df8c7e1a5a8dcd1b90ea1477640291db90321d02369c8070da61d9c17d51d99006197a8ebc42f0bf947561328032a3a718fc33151d18db21d8a8e7c6470d2d47360bc82fca3970bf413c87630e9320943a451c98a921e8440c87c4a38f209439f51c58a161a228c9c26d0e8719d48c98742a3870e0419e47fb8ff6183a8e0c44b0bf91e8e40487a2a37f19bc32586a28e271b5438951bd8f661f2c3ac51bb8f3e1eae41287aaa373209440151b78c1e1ebc40487faa36b20243a151b384a6092c06051b1810e053a8bec6210c2645f28d7c2bd0d1146b611581e2a35715248d4c80710121f1a8d3c647059a09da8d2c019005e0da28c3c333230d468e03c842106660f128d0c66f0d62467e15d8688a33b1dd48cdc7ef0e1146661c285870b1e18b28cbc0b3017200ca8cac6750fa2464e404881aa323108c1e2518f885603028c6c50507f91ee640887b8a3171414200518990221e3a8c3c07908420ef28c2cd29099e34c21cac41b00ba0e541958384a30719d417d881710321d928c0c50d057e1a228bfc6230c2a45f615e917b8a1a1a228bcc4f1074e17148bbc4d10cea1eac8bac825102945ce11781e4a2e320143e7c8190f9d45be2828688a2db13c41d384d6a2d713b426951698cc21a544019167904a208a8b2c62f0cc9458e31791618c86198a232c46308ca00ca8afc25f05860ac28aec1930456073232fc62f0cbd) (q (ReplayFast.packedGroup 6 0x48463318d8f00ea064417b86250c320c1414a8da3044a056c169819f0346491c0be8d9726161c9a6aed1f501da35726afcced0cc6064433d86250c3219dc18b828f259e357c6aed2c51aba362e0918d8e9abf189430c866303220a3c90082270522486c01681c7058219bc51b89e704b60acc3a888251006357c2cf8a349abf18d48e94ced8cc6064431286190cde3744147829102d608c41784663832219ec33b86631b8233b46dc8d0303a637146de82811b8e0c4c6c58121260d33b69088d5f024e3712331cd030cc64ba4331921119da064431286190cde362c1478297053236e40908a37146a4b744f34dd18cda0aa2331c663261a362c0908db88ddf1d8437746638cc6014c0c8826f0cde089c6dc82f1007203340aa8d8b0242019c36d88110e06045a331d2111abe19bc032930d044e0bc40b78dd11b8a049c33182a8a61b48446af81910c4a18646e39307024e0a3a983c66f260d4c2e3f7873903bd4c2697c8766a60f28dc16489fea42303e4908530585020c4a973c193045607a2972c38b1b9106460c892e70cee19ec97282c106262b9c0d1824f14c54c0e11281c48cc31984980c675100a206440b52fb82fa487690e8724a5cf0b4433b867b25ca0b04189866f16aa4bec0d192e6a5f7093c97247318fea1cc297ac5930939481e051920700cd4b8e0938310a5bb096c13687470ed6203c8e951ed8cf619e433b83130be6156a6b8c62f25e91b5636a87a6999f0a9418848f38cde0c141764191a3da19bc0c888f31ae2333c0b582f5045a2d9c182867b040638e657381a314c5333e5b383051b724b7411882351c72333a96ec671173a19bc5dd82f51b1605bc6e88513174a12ac96e89f49ae323cc57391ed11e6096c1598751104a200c9718bb9096227d46cf8d711bc14b8e31a866f23a62eea8f6ce4f11e62b9c67888f30cde2eec12d82b30ea2209440191d30cda2ee28f2d21d0e6d38e66e081d31a05333e3638dfe8f5b20643d648f391e6191c12f91ed1c720acc3aa875b10121dac3a6882f04ee06a40e881b5199e1a5c8f282a51a31333e8e792e30b3619c465d85130952333a971c671196a144c2548cc89c7323cc8f68b5325c6473c71c8826a5c719c459b851309522d028f6c6470c5e19844028e3990321d4c96848f384be19bc4798ce90c5e190c8f648f38cde19b47278dc502d60bd411882271c06073c71c41918cde0bdc1768cf10322097c15987510eb620943b58803105e23cc8b092fb25c62d540d485a319bd4b8e12f82b30eaa20243a692e3039e469a97fc59f16994bee3378ce9239e47963378ce90ce2330428984ab19a923ce33782f705da0a7c72746638ce219bc51b8a230a2612a451441918cde0bdc1768e4f1b8e01d46d18671032227d415386631cea05b409c80ed1aea04746f246638ce22e743378bbb0a2612a45d241918cde2eec47982f705da368c678811b25f62ee431f91e505660ad40c8826325fe1d9c40488070cc54bfe02a82fb05fa08fc11e815925fb077c088925b0e6d47963378bbb0c7e0bdc1768cf123c94bee57381a90b462eb297cc809100d4bde37c80a2a5eb198c22b84ef100a11ec3d0c8190f4135c608e8dc5259e35c2979c635023a09b2978c63504b609b2977c25b05654bb617b92e4a5d719bc56982c914ed4b9e33792e6a5d30c146e252e795a60b4453152e58cde4b9416182d1181d4b963378bbb05922d9a971d2d125c30bec8e8d1d10ea14b7e22385fca5bb048468152db9cde104473b52d780ea4b5a96cc16b05e94b5e0f381e5005a02ec8fa52d5806a00dc6a5813b1ae94b4612f82d105654b16090811f1ac5208e412882323bd49ce317825b23d947f66df85b51b9933be11c91fd0d8633bc0e78e02a3fb33bc11c867b0cde19dc11a927323f946168c28d02a4e708d467782390c3219bc31180bd02de17ac9699272a57f083c1088dfaa54310ac29f4cef8472073c36392c50b9e0b04950828119de364c6eb8d0b02424afa950c1cf04721b1c9688235251a482c92786710cde0bb417a82f7017a05bc2f5858d1b2637ec9508e1900aa083c39e92978826103c94b52d38b2a1272968c2390d8e08d4337816b05ea0a040ea8d0aa59f03b490d52c58472073c96286c6a59b049c0a652cb8b1a17aa964c16b02994b1e33792c6a58b08d433792c5258f0bd414b82f0a58b08d430c866f0c4602f40b785eb2587162c24e52c18cde17ac201873ca57f19bc4e991690cda274295ec4190bf94aee6f681591b594a369468d8b02ae363a95ccddb02b2365a92ad2550bb3015c37b872d014617640de52b783be028c36587348e67204439952b58cee475a959c1cf0d8d4ac63388e2d234638aa6a7c6710782353c1e3803500fd4abe400872aa55b03a492952ab9b2e35ac68792a9823e0442953c725254b200436f526f8ce234a48d18d248d8f1b0c93792a11b261b1c0ac8dd6a4df01a4036806f1b7a37ec0b5926ea543034c6eb46c78d86364c02a887b2532085405186f50d8e1c1c9508dd6a54709bc92952a1a542048468552a1a5264a7e02a8112a53b16d4708529b824205f294cc6710822105494bce1123463832929c05524a54a4e07080e925254a564128750a49b033c064924d242a33d2949d21b1b794a4605e82f49a9f19c403c91a30782353c1f48e8ca51f034c0678d06a51b) (ReplayFast.packedGroup 6 0x1f2514c121265633940be93070e4e28a43f78d670dd604ec6b1c07d1a891f5e0b688611b0a288c90287d6944719c430c862300de01c49078e2c8faf21840b6816b02aa014c3eb8e251bb603345118d630145288e43080bd0176186433786230442288c71b4d63a61a21846ed81211d051f5e986816b02aa014c97a929b0fae04846f28d63043200d405186f110221b940f9807ca5374bd4165930d02d60554029929b00064b54088821924b94bd6066928f018a4bd46ee529ba5364c6c0b5929b264205540298e8301454c8610c820f1c754a6e0b6816b02aa02f405d80530c3219bc311929b25ea3a0c05182190436288c73b4e8385964c340aa80531d061bd26b1cd410276358a97ac12b00c203340688df11a8248549908deca53707cc06282cb261a0554029807d0dd23a0e4008707022d361643082cb261a05b40b58155015202ec0298e751be638cc066812100de086474180a30de21bd440888010dca1c84383929b02220bdc17c800301c639246c28255027607ac03e8d589d0721840b68e3300de4c346f98121017a02bc33892971d32468c1e28e8f065a101c20a8e831d3e3a9401d838b242a35642f9875103de392294bc0bd017619bc20684111d1e3a94373c5950bd50b2e165816d04de074470c88611c6604ac03080bd017602d40578671038a00c498e83c51d4a16d474c42cba61a07440b58155017a02ec05780530ce24bd46728e051bae048494b932b24e237ec96b81e903d600c41e28e1100e20b2c40986e700fa3514996cd8b265307546ff42cb8de61c8c05182cb02f949c60e8929702d63814672812b00c2055405e80bb00a619bc037821901461bd44008773265238442da8e1d0bd615e4938858b1c194cae01a80371a8a04ec6b3532983a24a5c05e80af00a619c48d183c51c1a0c6419683790716382294bc671252d481620b931d24094c9e1108e36a64316d42f98df6a5eb09bc0b680bb016a186431192f503954c360b68db3261a05ac6d181d11b2621846cb82191b1e03340aa805300de028c37c87c10fe204ac03080bd017602d40578671263a36dc2da8dad078a00c499093258af2071a991c54508794c8634885dea63f0234104531d817a02ec33792caa63703349478ddca633105c90253178ce219bc1648ba0a62b37b48d18deaa6271c240aa931180a6048408b529b82aa4a6a987c1eb04a94c36338840f082636b48d18daaa5fb38ec1398d9a8ba7056433d867100ea04e4076867902a603640708217031601bc08887030e1220443f787210dee1cb40bf80a3037a150433880750272008433784030ba6030429f8229240a3a9296ec66f044e4b62969d25b0e31491e0908de08d97004c05186cb0d8148466e982ad1c6d47b61118dfaa3a71d843bb518982ae375a6c5c07303fa07926afd2810145353e37980a299db10f48c486f099cb03346eb4a2981c6364a4ddce1f12130ab471d486180ee4b9a403d30905fd1f5e08f8d8a8ebf03a43a9c121260d1d4602980c500fa019c3a0d2a50dd11cde07481108ddb19bc0b5822705e1161631791d286ef19ec33c822504aa02a406c82d3a3ea03b40a941a7847e0bfa030c1a70b0a18bc0ea86630322474c40388090ece01841bb82d3052e199457d46df844607a22c2c663032201842c282d305362d4a2c2c1a70322018433182d305360a5c60682c90ebd0dde12d86350322198c03082d3034e474c40388090ece201440c87530e82068c0cf81d5052e046c029826d06ee03342c2866585920bea2c2c909056e0acc10c81df02b61cd4409872302f90dde0c8826f1b1e0bfc0718909056e0acc986821925f9069e0c880610cc60b4c14d82970cde303c5aa8ce90c6a069c0ea82ff0ed21dac4078664834f0644331806105a619bc14b8c0f16aa0a6c674875f02b6033416286250c321bb414a81af04b626ec4de811b00a601d433d8671034e067c0d181a925d6337c43088250ea21f5c15b81d903be080c39b8735044a200440986df0de616642d280670146071c672840300620ddc3208385078a49fc2c248618c6a200c332475f84b60acc0ea92e08ddb0a040b592c703aa07441138dfe85a7189430c8129259e0a3a030c0530cc601d40c8826f0ce2189430c866f19da0bdc16980bb017a05540b5816d052a491c43080611452330c4de86ed0242368c6d98d9704320b6c3af87c10df21ca4051851103011bb602980751bca37cc6ed821905b61d7c3e086f90dda028c204840f0826353c6f64a2982d605b405e80bb0c3219bc3118a291bca37cc3488a231bed28a60b5816d017a02ec30c866f0c4604846d18db30d2236dc511d2d30bd5218633182d302da05ac0c88ced1abe0a6417b86710cde28dc51189e7146a21849088da31b66144c3488a2923da36da908c66f146e18d490880e325b948460c8826f260d21863388a230cde28dc6f28df30a261a4451491ed1bed0b4e0c88ced1abe0a6417b80530cc609bc338866f23ea03840768d5d146e218451189e7146a096c90893071ac64c341698110a61b059c0b291df05664c2e413873990321d4a169c03704b618d4381870910221fbc37e873901fe13bc8e988051032205c3a9867505660adc0fa819f05a6077a983c053019a05640be8111258b496c392521199da357c3318d5d13ce21843378a371b1e033490881d51b35))) (q (ReplayFast.packedGroup 6 0x3842165c2cb0736033c06280d10d8e370469e8dcf242a17cc9a453158dce39042f98e8ca5eb17e4721523b9cea39cc6a584cf262d369e7198d471c62133c90a8e2c8d8f0e6c06780cd0d8e37746d392451bc1369e1cd80cd0d8e218497a8dda87371b1c16580bd017619c46d3839b1b96468c3739348873748ec6d382cb0d8e21849278155017a02ec0298671073605bc9a9931526ae468c98e93430e2e204c379935901454d0e09880e9055a368a98ec0bb017a1b1c6d3816f26a60b2c430924f02aa014c99c934301454c5605d80bd0d8e0e6c373935687371b1c430839b262a02ec05e8da726a621ec10d931d252f4914711439ba62a1b1c98e8da7252e48ec1658861249e055402980a30736491443d82cb0d8e2184927815500a6028c37988130f0248ec338935d26be468c9a8801101d20ec46d653519bc20b2c3638861249e055402980a30dea20043839350a6bf369c72b535d8d8e4d6e4308e2287371bcc40987810e2e493c0aa80bd015219c4098801107360ab47368e7723460ec4737439b8dee1fbc3df86f310261e047128e2b2562376c7198e3707561a441e3851b0a821514718839b08a51bee37d80a2a64b36cc2678daca477369c36380bd017619c491d816f26a64c949aa935723461b9c9acc2ad25b54d5e0b78da70d8e21849a7535590c238ac3739338a6a74d4c10c821b1cda1b9c73b535390c2389471586e7264d4c9616586c710c2493c0aa8053014648ec9a186f510021c1c0b78155025e0ab49928de4a6871bd440087070de22044390816f0d8e21849a18e24a69f38ac1568e6ca6734ac42088e36a6674c9c9a9523b9b4e4c7416586c710c2493c0aa80530cde372494b8171266621ec10d80a30de21bd440888010e421c1c99c8db3247637ca99cc6c710c2369c6e482cb02e24ccc43d821b263a4a5c92781550ce2133c9a791a31bda4ce46d6534f9b4e0b2c3638861249e05546f58dab267304849115333a63a1b1c1658171248a369c05e80bb0dce395a94bc0bd017619c499993191d1e4a5c99753338dce17cc74784091d19480e3389202a43b19c47368e752346133c7374dc9a562133c7194da785961b1c430924f02aa014c98a93391b4e374c6df8dc90436028a6d3d34f26724c5416586c710c2493c0aa80531b4e48740519355267d48769a7931d05961b1c430924f02aa1bcc4098717026203a49998da29b4f4d3c99c931505961b1c430924f02aa014c0978da7014648749aac16f26a7389410d8e76a43b1b1c43082cb02aa02f405780530ce205c443d821b1bb6365c71984cf269638b438483c50fde0c64196877506f20e2c7134da7a69e055437a88010e0e369c0b7921d264b4d2c6d14da78dea200438386f110221c8498e86c705960554029866f02e249146f08da7247704840be923b0e6d369e99c86c7017a02ec05a80af0ce236cc2678dad078a4c941968da69cd70f14992832d1cd54d469a58d9e8a3f1a4428f534f8d8e4c541658861249e4ce40aa8053264e028c9a78dc9a6724c5436382cb017a02ec05a80af0ce24d241e29325065a37229a7c2cb0d8e2184927933902aa014c98a932701461bd440087070de2204439082ad26874d0c6ed534d823e044a9a5c0530242044a9a4c6c710c20b2c9a3c061268b47f46e943b18b6a0ec29a1c2cb0d8e21846df815500a6365c0908737058605f2993c219264d4d06287933f86e64cf630c862309394c9637a88010ee60c64018805307164c941bd533b84de071299cd3150d8e218416584151ba638dc43d82ad1ced4cde1e28e2ca66b49147325333a48a367a98ec6c703aa4ccc71d931d0d851b9e33786e6a6670b2c0ea8dc10d8e21841568e1ea6631b441be52e586320cb49728378a65f468c74c52639002498a996c1210e6d49fe93f8e93081a3a6a995c6f101454c5e90a8e6ea62b4c743635313a642084c712530d8b163902983d307043e088470253079c3a087473b4e699cd23a6297ac2ad1bc94b0e1cf8384a537004409846c78d8e07446c952938ce2104420a9314a4e316d4712521d82de37923fcc8190ff2183a363c1d10d8d48161568e328d8f1b1c6eb4e8385864c5a38cc6710cde2d7c1688bf68d8f3a0c0e886c70e3209bc4798e028e331c6474181d125261d4a363ce8302de074405e80bb0cde37fc36385eb0c32188c9614e8383a238147418d45059636f405d82ad265a37ea741c2cb1b7a01b438c8121019a055405d80af02fa1c9c15687ef1bf61bac672c1e5145307ac514471985ee1c6467282cb0cde09bc17682731b8e03a409080cd02aa014c741921d02fd3a0e33d86790596053c337826f05da09cc6e380e902e204840aa80bd0152014c2a081130e06204436d8e83070e124c736838b071a39ac73983f308a53a0e09080cd1b0b014c01c806699cb0bdc337871904de0bb41618e04945300d403e47d78af217aa38cc1d10cf619e4165814f024203340aa80bd015e014c3388dbd00da03a439b87030e121c1c40887ef10021b6c37b871902621f5c70891a3078248541f68e0d1c2a38241c6803b00cd1f5e03681550c4a18642678e1902de0a5470292ed058a0ea405142cb82aa02f405d80af0ce205ac0b681d1261a0b2c3eb8ce51c0a38646eb932b24e237ec96b81e903d600c41e28e1100e228a417c8dff2626362c3f78d450dd6) (q (ReplayFast.packedGroup 6 0x4a5e1c68da7025e17c473b84150ce206ec33782cb0a7e1504029876f86420de421ec76f10221e3c21e412f837619dc20e842b0bfa0b2c33780bf1b4e06ec213936b037610ac20e86770bfa0b2c33780bf1b4e06ec20e812f1ce60bc41828e609ac70e340299296825f06ec21180bf1b4e0b2c337812f1ac639bc17a82f104de0bdc6f687531b59358e201806d1b4e06ec2158e771ac6086c029812d01461bd44008773071a4a5e19083789ac706ec215841d0cee358c2fe4e7b842a087c6ff4d639b4e358c43092971c49358e6d38403017e01b4165866f025a4e5473d8d631b16389417883051c45358e6d381bb085639dc2018d471ac635129cacda7037610ac73b8423080638b47088d63843e358a73dc03506420f3c03f86e910021dcc73d4da79b4e033406780c51bba0ab49ca5399883a109c746539780b6089406053959bb6362c6a04d579aae362c7184da7855a369a9c0c66f08164e04901539380f219c41e2832d004a0f041128dc9018203648c546e784661b9a9c8c66f27014e3e2498e9287370584036839aa717109c2158e92a6b30e34994c5531d2d4bb620e842b1d4539ee02993589b4f05840dd806d0ce24bb403c91a308460f140188da71c4e4b9c98e81e904464dd420a8e7a9c4f0e94095867b0cf24ac42038e311c1348540a74da78ce2108c03c83c5065a0c6401891a30582014c6d392e7263a07a4983822301461bd440087731cf64dd4029837906fe0e2c2be8e089b4f19c433782cb084614fc2a08079078a0cb418c83c1078e0e9402992b11c4e4e2c1c5876f0ee62044400878f0dea10dc0518e31041a369c99352ed83764d0c976849324fd4bb6976822102c206ec036805301461bd44008773265221847169389271b124c715538990c2014c190938927170b2c02986710cde14fc1bc838d14514e2620e8e3126b30e341bc5329a5da08840b093791ac64ca40dd9359270f124c706535989264d62994c22102c24da40368d5926514e162a98e149ab30c8402980a30dea20043b98d589ac701dc1118d8b03ca07ac036805301461bc440886e5007207446b15379844201b40b09378a5db06ec9a182c10c4a186471b8e9b00ee4b9c70e938507520a546db92ed01d209cc3a98df6a70b38dc03b92e71c3a0b04983816100da0e6c6db53839c6e01dc97381d11c394d0e337842b26864e0611992caa68717c49bd934309264dfe9be8e89080a17bc746537d881a101c2f78e96a6f7084c10e8dfea68717c40b0806d00a6028c37a88010ee64d0c9ba842b02c201b49bb93799bf60e6c6cb53778cde08bc2c585eaa6eb38349acc1d31c814d0e338866f059610ac29f8053262e0c841bf83790af20e342f5822f1453154c718439b81d209cc92941bb873606ec51482ad1cea4cd69ac9334945306ec5148e3300f24d0a514c1bb1452033c72480d10bf23a7a6c5c2231b1528a61cd81bb1d3228a473a9375266b386499a86c2a6eb06ec9acd375059619bc113935905e128a60dd8a2910c24812514c1bb240a06ec70c839b1d4a1044036816100a608840518a2926eb074c724527581461bd4400877324e935662be837e945301dc37888110dca06ec03682231b1607945148d58a6e739cc9228e60a6e3028c37888110f1e1bd4400877300f219c41c68439078e0de418c83c2a6df03346f8536d9b9237c29b5ce6d05e20c1472b4dc980f219c46e45365865a03642004dc9883203746e483c4837719c40dd91a3267939de43d8e76a64b15f49b34e7b9c3a074c72546c7878e10e21cec035010106ee26786c726d6133c0dd82ad1c5906ee1cd931900da058c363820d00a6133c1118e43019e028c37988130d8202c49738e111d3608b47378691017e02dc9b2812f26ce15e494583951cf60e7401d83850632004c0dd925326494d9e05186f926c71f043f885dea5eb03346f646c78736133c74d86c71c5a086c9b2931902c601b402993630146033c97a5363899e1b1c71681630596014c33793628d8f133c36353658736133c9b293671c5a0ab49b5ce6f0462089c9b4ce1103a6390a9b3c677044617f29b2c4cf1d2e03441cd8e9b2632058c03682cb00a619bc3638e2d0436028c9b1c6f510021c1c1568e6f05ea09bc992932d1bd9369e03c84250ce2369a9afc40500a60c849af536180a64d7e1c6837aa6bb02141055359860a39929abc8110f1e10e29a4c38d07163a0299bce430b1a48ee0e98e10a45746cc18292009b4f0f14012867100f2369c1e0521d80a60e341be439b825e0e6c90e8235269239d290ecdb3059619bc9a48e7505ea0bc413782f70ea637ca6e4c02501810e6e2f7839b00da19e4338933700f210941e083c506320cb4200807b1b92083411a923b245648726e4d33700f219c421283c10cf20f141968401004a37229a8c1ed19dd4cde1cd84cf025e0b2c33793251cde08d417a82f104de0bdc3a98dec8737133c33882ad0736008c00f8025016e02e40f49336a6930ab4719807726874b9c0e88e189b930b2c04380c09b4f112c060439b899e0ab46d38dc900ee4b9c1cd931d80ee08bc0f480310ce210941e24da7855a17bc26782cb0cf219c498b8079084a0f041e2803106320cb4200807b263a4d0c6d3822f03d14d0e036922b81a20e34915531d841a084c06081e901b2387a98bce2d0d8f01dc973839b83a2) (ReplayFast.packedGroup 6 0x147c9c14ce582c2058c73a4cbb885210ac99e4bf1a65a36ca0ddc6f510021dcc9af9361037639ba21ec2cb0c4a1864337923f087926162f98e608e5715144b8922a8e2f0b2c337822705e20c146f046ef8ce201dc938897c887b10f437785f91ce51bbe21e812f05961bbc38b85f10e56124c3bbc12b0cf619e493f8e091d191cae165812b06e6105493f8ea31b92088c9084717880619c42f893191d4a1054208932f1d1d1bbe0b0843d00da014c37787170be24c1c05186f510021dcc39586df270e1bbc21e8717059617c498386710cde14fc1cd85531b611cae338866f059614fc2a98ea28e2f04bc33886210c3219bc05980bf083a109c215842325da4e6470a8e970b2e15f465d8cbf0b6a0b249bc8bf1049e0792377c43d025e0b2c338866f0dde17c438b8e191c2a387434880dd130a262406082ad23d91c5e0b0806d00a610f437785f1260e028c37b87ef0f7e1c5c6a082ad00ba0b2c3958e9f1c6603746eb472b82c204bc28f4717825e0b2c33886210c3219bc2cb8e8f1a8215f44bb8cbf055a1a4494d8e328ddf058421e806d00a602cc05f85f1260e028c37888110dca1bbc6a2841b055a38c46728d568ddf0584036805301461bdc3f787bf025e188430c83730b2e37940b0806d00a6028c37a88010e5602fc059812f0ce219bc6a0857d197e0ab416886911c6649dc0de443d9b4e1c5c70286ef059619c433793170a7e17c42a08ded071a10f43bb5317825e01b4213842b084639b473b8e6f0afa0c849af8d4b25971dc495ac8130f011c5e38b8da7880e102c20285f124051c5e37787170be24c1c2498da69baf01dc11180c09b4f17c4036816100a6028c37a88010ee61ddc706839b1b55358e03c83c08eef014c1c687768e2f0584377806d00a6109c2158423260e028c37a88010ee607447068d631c211bbe097806d00a619c437791891bae39d47368163234639bc2f893071cee028c37988130e2e1e046d38d4aa31319c420484051cd1375e0b0812f00da014c2f8930701461bdc3f787bf2312386470e86910a3615146eb518980da058402980a30dee1fbc3df812f055a0e6c8c493829d1f19c43378e8f1d261a444c282ad1c564a6e111807703ca4a2e12880c09a970ec41d58e25079e362c6a551898a3e36ca6f2ce190a3e38726d3c12f00da4a6a6a2c1d11c191bbe0368053080e0e3437785f1260e369c73a81631a89369e37785f1260e0e34203806d00a605846a2c0a30dea20043b987769a830ab49c1477786e60de41be831906424e149458e9a8ddf0e34203806d00a61bbc73a8e0502c617c473b93070afa4cc2377c40700da014c0b086ef260e028c37a88010ee61bcc409871702c20e34203812f00da014c94d83788ddf10940b080bf01660e34203806d00a60eec0518219043a4c5c6fd83211b1607941bc8d4503d61ddc1e786ef07390eee02986f510021dcc1bc81bb86420ab498b412f859619bc0dd8da7025e030c06680cf018a03446f28ddd1a82089c17880731be20c1420e9188825f19bc097932907764ad411892cb0d850eee994939f077606ec165812f025619ec33c93a501ba4e849cb53a589263a32994d39f0ce206ec33782cb025e14fc9d2855326514e9695a9241859649029d1c0c1274301cc0a747038bde39da35fc6bf0e054e7e097939f27224e8436192b4a743369c09781bb0cde0b2c1dd939f272239dc205886100da089495a82f504de4dcc956c4931c5636ac10d92aca73f10bc1658677273e4ad492085fca47f089c91f539f825e17c41dd92b5273b19bc11a939b8bd6162c986936b83a6383295ac3bb0376369c6f6c4931cd90eee0dd86710cde0b2c097853f1b4e0eec6f6936b27221b0c95a539581461bc437a881110021b6c3b98067000a0de29b5cded077604bc6d381bb00da014c9b58e77082a1b7c73d9394a6d737b41dd85ef265338540e98e46a56b154c7394e8184664daa6f6c3bb0ce206ec33782cb025e14fc2a08da7256a1dbe1c6840700a64dac11a843d06f20c6419093851cdd0eee1b98671037619bc165812f0a7e369c036805307764e4c3b78ded1cee49fc514821b26e6028c99485b51d014dce095928c9d030c84112805b0596014c37986f5102620043c08773075a0de41bf83c7070e0e2c2bc81c7003600a4018939701ba3a049b6c49f06d128a643086710cde28a429f4ded8be64dca3b7c3bb044a0b2c33881bb0cde04bc29f939310c215046d3806d00a6101c1c6936b1cee1dbc7378e2d05ea086c6f6826f02ae4ab46d6476f80a604bc0dd86710cde0b2c29f8541071a101c3b7536b880e19bc2f5857926d54806113936c8777369c09785f11cee105403682cb0776480402981bb0dbe4e563b988010dea04b405146df882a0dcc338866f059614fc02986df06320c849c2928b26b20df29c2c671252f01e41e252018cde083410d821f260e0bc46fd8e15060a01dc06e9189a402030236fc4150ce219bc165853f00a60dfc2be93848777369c09785f11cee105433881bb0cde0b2c29f854100da014c1c6929707764e542be86df04364624051539580a604bc0dd86710cde0b2c29f85411b4e17c473b838d27291b7e1b98671251615f403c83c51bf600c436f5395882a4dae21e837c877710541b986710de21bd440888010f1e1dcc21b837906fa0f1c18c83bb2515)))) (q (q (ReplayFast.packedGroup 6 0x1f5c484841508224ce403b92e70eee0c4c94991a3052a39bc17c8718930b19c473449099c6e01dc97381d31c391f5e9338e4a8f030ca43c08e250fae4ac41d2840f268638ca3ebce2726f91e06201931d26ee4dfa3afc0e902be494a39bce8306261c6236fd29d1c390ca60ea83288a3f06ec1568e72875f074c70a4329864e0ca439b86c303a237fa194c32700da014c71d81610e6e392c11080a30dee1fbc3df83291c8238ec7258161025e124c28f8e4886530c9c71d816100da014c39b8e4b0442028c37a88010ee606ec09783af10c20ca470f43af9c96391c1d7841d0dbd1cde19381bb0bde391a0ddc3270ce206ec2018407081610148c4920327024e7439b91a31cde0ab49a147378816101c20292031cda3a2498e82ad1c4d1bbe338925e837710bc19386770bfa06ec165866f0dde08d417a873727220a047044737864e1cdc3af939c8e6f390421486e727391bbe0dd86ef10c24e44214934e8ddf06ec39b86ef055a0c9c0dd87370ebe146c9bb93748ebf10a49b54737864e39042149377137506ee21783270cee06ec2fe43af86e6186431085970ce219bc71d8dff1c963924348857d197d06ee1d7838d025e19c433785cf03760b0411a85eb0b4216642cf8c37185e30d4318916883770ebc9c882cb0ce219bc0dd816119ca14fc2a0876e837706ec19482ad0ddf074c7024329864e24220ddc327065206ec9bd82111c0906ee19483af00da014c33780a30a364c7411787d70375146e0e98dfa86530c9c71d8e1f263a0ca21d7c42f064e19dc1d785fc887b39ec92143bba57e085c6ff4329871a0c9c036805326f60eec0514327825e0b2c338866f047210f402d8225064e100c19486ef26aa4c5498c82ad1cee104428d80dd018226242ea897c8ddf0ca4201822506e61034209851b1b9217cc93f451b8ce219bc74f8e97272614fa194c4030ce219bc203840b080a4624901853f0dce4e4c7444327a6e60c9c21e822510c2016c11c806d02560b2c029867b0cf219bc194851b05e20bd417b826f0e6e4c5443d875f0436028c37a88010e0e1bbc06e93a28ebf376c3af8d968e6f01b4029872b083e086c05186f510021c1c377841b1b3d1bbe0298df1265a36c228dc329064e10f4112886100b608e409782cb0e6e4c54377851b055a1e02377ce731cee03746e486ef01811e06338866f1c6e3894718869101ba262406047378e560ab4739841b1cd9107e20f8ea308363a4a395ce31083638aa20fc41f08523a32194c327087a089403682cb0cde0ca417a924504de1cac4c2887b0e6e03a49a093351452086c929472b865210f41938861025e01b402983af10f64d0499a841d084638c474b821b0e550f2e1e580a28e6f10f41658225064e2184097806d00a636c46cb8dc9043636b4395c0a307620f2e95a86f286530c9c21e822510c204bc03682cb00a60ca42f8933301461bcc4098781079637840368053087a21842f893331a890ca6193843d10c201b402983290e564ccc05187371ce6107473a47378de6204c3c08327087a2184097806d1bca481420e842325da0ec474b472b8856107c74f4329864e10f41128861025e01b4165805306524ccc05186f310261e046d383cb9c4a39cc73b8dc9076239ba194c41f1ce60ab47184327a6e60ca421e822510c201b4165866f064e0bd413783cb0e564e4443d92ad00da014c7198bf104364972395c3cb064e10f4165866f044a0bd413782f1248a0b04194842f10c204bc33c86710cee143c39b855b1cee1b9c3958dea87970c9c21e82cb0cde0ca403680530ce20e341e5934119e221ec99a821b0a7e028c2a08cec99e349146a58e64864f10f46a083270a3637b473a46ef8dde39ba28dc861240a0ab49c6432780da014c194843d044a35049a980a30de6204c3c08861025e19c433785f10a3633c47128e771cda468c1938e6e9a830ca421e8861025e01b416580530ce219bc6a085f12666028c37988130f0237847128e771cea0ec429f93931cdd378621e8861059619c433792050a7e4e4c1568de09a970e3416580530ce219bc29f85411d013506194843d044a218402d812f00da014c33885f12666028c37988130f02146c7128e77076239bc03c8e6a8a371bdc3f787bf087a21840978d410d22146c15685451bb50ca621e822510c20b2c337832905ea49149b9826f1a96382439b887a9b3f36ac9968dea97e3014c5f88df28e6f01b40298e230436028c37a88010e0e367c92387369c1310a472b4d4b865210f4165866f044a0bd4137937300da014c1c683af10f64d0499a84230796086c05186f510021dcc3838d4a87630c841d84d4b86f2004419081191b590f2e21e924526b50ebe311861906e610ac24e43299c120ca40b08ce5084e39b2194ce09087a218465d9333025e01b402986710cde028c37988130f0238646788e251cda39dc8d184271cde39d4193c5b51a96330c1d7832706520abc34683cb079a45d270cc43d10c232ec999806d00a6028c37b87ef0f7e38240978d410a3e0ab471984271c553826704816102be368a704c43d10c232ec999812f00da014c05193410de6204c3c08e091cea39dc2118e6f0642352a704c43d10c232ec999806d00a6028c9a082ad1bcb218471984231bc31bd4400877310c24e247164da780da014c6a2c0a3055a1bdc3f787bf025e) (q (ReplayFast.packedGroup 6 0x392a28fcd570782044c983851f0ce201d4165813901da038401686250c320a5498d837324fe19bc368933f0a7e129c2a984ab1aba33c41c693591d4638540388d588da302fc0f487808a3f0dcc93f812f1ba637346de851f02b636e228fc071025e37040678d58822732ec9c88d57078232ec36885d300ea0b2c98d8671027203b469e822f01c24dec029851f1bf6364c6b38e1100de047c08987090fde1bdc39b80a28a3f32ec338866f0596147c29f83c10da2174c03a931b02720084070802f26f635ec0e98e431c824bf46cd8071070a494c22684051c8d35ee36881d31af51cde3128619052a0f0409780610cf619dc1d487369af70f04986451f878232ec36885d300ea0b2c3388139004200bc28f8e0d0b164b0a28fc3c10ba601d4165931b0ce204e4070937b03a60f0472192fd1b36147c03892529a7b19bc9cd49858996130c8ba46d199764e4465d86d11aae0f0498d86250c320a544c2822f1a7a4da26abc16502b6363a69ec321081a01c49bd867100ea0b2c09c80ed01c2014c05186f30dea204c40086c10e0e146c69e8d93269a359a69ec67100ea0b2c09c80ed01c2014c0c58013006e074c6b6451b8a36387a4c2c67100ea0b2c09c802f003219bc2f585a10b3217bc99f853f093e12ac1b68d5d269233c2368ccbb27220f042e9c12f1b8204bc0e98dbc883f4c849898e1e878304bc03082cb00a619c42f883c11b8e368c73b807502724b5401780ed1aea047c20f806f043616d473791a3078a39b42018419084606ec7398e75071a059c903441f878228a41118e24878317c416586790ce2107c2e98861044a1cac6bd86df085e01e41e083c526ca4e5a2e9c41f025e0b2c33885d30da201e48d183c51b9600bc09c46d18ba617c4983841f025e018416586250c3234f4395829504461b449c789850b6a124c74449859c5a365c0b28d448da3088c09780610cde1b444dd8d45256226147088dad0d2209cc0ed824914cd35163388075059604e407680e1025e01840298071082216d46fd8d6b1b2e047c13981110e121fbc37b80a3019a376a4ddc6d10ce201d4165813901da03840298e371d4a355c03793190e121fbc37b89bb014534f609782cb1b961b7c02e929a8ba7107c09782cb0ce2174c03c83c5005e47d46a245d3883e19c433782cb267e14fc2f8812f00c2189430c8d4b0e560a5411185530956129c0dd8d5d0ba633c41c693590b6a38c2678c66f13da0b4450945d385963574097806100a636dc71b8e1d1bee09cc2e949bb819a37da395c67b0cf219c467846df825e4d1a20fc5f1025e01841658671017e1b7c4dd86d11a7a21849938dc9083e1cac2da8dab1d12106c74b4dc9817e02e42f888611af619c405982cb027200b407089bb08060dcc981826f1bba37240dd8db11c6201bc9294ddd8bf210b26e7cd970ea6376a6bdc12f00c20b2c6e78dd31b9247f269ec12f0dbe26ec36880bf016617c403082cb0ce24c1c99f841f1a7a04e401680e101da07a439585b51af636ae8d18dc91d1935ee3c081bb08363a2269ecdcf0836372a4ddc0bf016604bc03082cb0ce2107497684231b9e3a5c09c85b5005a07a471846df880602fc05c80b30be20b2c029867101a21b7c4dd86d11bba21849938d3d027200b407080ed038e37841d291a3256236ac6bd806f023e028c98186f504de498a6f0c42f0b2610b26eec6df13761b442f893071bb926ee05f80b3025e01849c58493084626ec2da8e889bbb034420180bf01660b2c02986711a7a04e401680e101da07a43c083a523464ac47068dab1af601bc139811f24ad1e06201812f00c2014c3c0806f01461bd440087071aae16d47088dad1b4e35fa6abc0531b6e36246d38e1c8f03100c05f80b300a61e046fd8d9700e209cc0519259255534f60688403017e02cc097806100a619c46e58dd3234647f46e68d8b03ca01c469e81eb014600e41e7928101011b7e05f80b9016617c40978061059619c46ab8139005a03b40f493270dbe071c2bc933f0846367c1c680d1080602fc0598053064e1e046d68d7f00de00dc08f92068dbf02fc0598671059604e401681e901da038409780610c4a186414a933f08461b7c6cfc1651b6e36b46c1c5b51b2d1b7e99380d1080604bc03080531b3e360c03780a30dea200438386df00a615f46db8d891b4f09cc9544d9f86e61864310859701a2100c05f80b300a619bc1938e9b1c221e046d68d7f031601bc139811f24aa2eda6c1ce370afa37ea6abc0d1080604bc03080531ba608846a58861249e47f421186d126e1352e0978d4583a236f26a0c0a30dea20043b9921c99e301d409c802101da339667280c099db4d346c14ce581b2054a5f8d22d0db528a609782cb0ce2371c712871780ea1c5a4ddc12f059619c46e587171c551e0609782cb0ce237347168717a4da04e2368c16502d236ca194c0a326ae1bc2193c05300e21b449af412f825e03340678ddd064e04bc0668716864f04bc06780cd1bba04bc06780c501a217e47238e73055a355a0ddc0d126dd04be1938329025e06ec43d86c30fae1dde0e99298837717bc0dd451f9c86103c72441bb864e06ec19484031c8e4e441d7412f825e0ab4194851f037619c496d8e77234610543bb451f8bde147c09747199d061c62097c32903760c9c097867b0ce2189430c86770f02) (ReplayFast.packedGroup 6 0x4e62da84110432018467f80551a0e056c038866f052e04e451b80a3023a031c67d813b19e91bb603a816d03750b6e03088611a1e16d4208821919fe0154683815b00e2024c05186f310261cd409c837703d606240ef41398dee1fbc3ae86f310261b0410c806119fe0154683815b00e209bc03a867105ee0b6c3488d3102da124c09c8d2501c203b41908cfb0312010c00946e780c23462155c3af0226189430c829505551a3e2d382a08777015402b8d92855704ac0c8807500c219c43378d0b1a52341c67f8057043a01c40ad82730be234d420885b51a1e4b5c6c5822303d207ac67a802d018e00fc04091f5074e05b45d086911a61044e1dd88610556044c37388611b8e36e40ad8dbf0432370406982f91b821a3c6e58059046621846df924f03da163496046e785560eec43085f102250aae1d783bb10c20aaa36fc8130de6028c2fc80928da3028c37b87ef0f7e1462347c4290dcd198e03b91728c4708bc2f5408383ee020a2e9c41d0bf90eee1dd851b883e01840e78d0a883f018468943c58dee028a1ddc3bb0783018468143bb875e19ec33c82cb05550ebe0308d1c8597362c0a742ab80c20ab468741dd81ba106c06041bb81ba107406040819abe0202097c68f05562612089d3450cc5024e0308d0701aa34b2030c66f0596044c0dd809304620bc417a82f704de0184097928d03ba108c395412f80c2024c28d811280c3044c04982cb0cde08c417a828105e219ec33b8317025e044c04982cb0cde08c417a826f05e20bdc430872b00c20774215887a825f024c43081bb24a21dcc36f409382260b2c338866f012601e46a58139005e0f1405f842305e20bd417b826f03b9024e08982cb0ce2352c03a8139005a49ac6a58113012621ec030c1bb025e018495c85b52575024e08982cb078206ec04982c10ce219bc2e7823505e20bd417b826f24d2077421587030a7e4e742a0876f075d07763388075059604e407081bb03ba1d4c0b38df283bb363c0ae8db28377044c0dd83bb03ba107c28dc6ef0d85107e08981bb07760774165866f04620bd413782f105ee218403c8671083e04e42e9872b01c210946e7821b10f5107e16581bb02260eec31181dc8777044c16580cd01a2480498d41dd837601e416586710782352c09c802f078a02fc2018425087a107a0ddc113025e018416586710cde0eec430823105e20bd417b826f03ba06ec97a851b00ea04e498d80e10be6373c2da887a83bb044c1dd823110c21b4433886ed00ea0b2c09c80e1022619bc17a826f05e20bdc097806103ba373a376c12f00c207746df46d182260eec165866f04620bd414082f10cf619dc36883170ba719c403a82cb0272038401681130cde08c417a826f05e20bdc430805b00a61cac6ae8dcf015a100c03792190146174c6c746d182260eec16586238cde08c417a8281025e37121ddc1130c4a18641dd851b2636147e376923d25b9146e066812f1b710eee08982cb0ce2189430c866f0a36083417882f505ee09bc28f807502720a4401680e1060a07a41dd8dce8a3f044c165866f041a0bc40978dbd04224ba46e0451b82260b2c3388d4b00ea04e4016926b0a360f04089812f00c2147c43d87770da1147e28d840302260f0433782350bd64e7420693368a3704bc03083c10226352c20f822d046a1b4443d851b0b6a48ea20fc67100ea0b2c09c80e1005a044c029866f05e20bd40f482f704de35746e7806f01461bc437a881110021c84383817d0222363a1e0d241022704bc16580530ce20f040898dc71b4601d409c931b005a00bc07080ed083e39bc8d183c5078639b405f8403084a106421183c7145207a49998e7500de059c39b80a2883f04bc0898da31b8e19c403a82cb027203b46ba811f01c2008401683c126360184038851f1c0a2184712841f0b6a39dc11986230e12059c73a877388564e42384c0530ba6028a311c403081a1b9c73645d380a61bd440087072676044228fc3c10226074c71d41138782044c2e98861083e1bbc6ab8671234601e409782cb0c32188c384851f1b951c2633891a300f20b2c30c86230a3e1c2239bc0530de21bd440888010f1e1c1c39b8ced1b611cde1c684388e1304bc0298dc1249e374c067841501461bd440087730e124b949c247098cee4af2377c4252721174e1e081130ce2468c03c82cb0c32188c2e9851f827200bc1e284230939044e097806102261bbc4308d9f02261bbc43086df0ce201d4165813901da03841e0931b264e147c02987091d1236b46bf8e2d023e01bc39b80a32632124c74c473780a6487a384c1130dde218436f867100ea0b2c09c80ed01c20f0498d932700a601c438480a324fe103c20884931d491c26097806110c21cdc02986f510021c1c38485b50f011c2637a88010e0e014c67846ef9aae0f0428f870924761bba384c113260e0f0428f85d30e1207644dd87d7082224224ddc0710ce201d4165813901da038498d805301461bd4400870703aa014c6cd8d6d1b4e37fa384cd45271e26ea28fc113078204bc030851f10c24c6c6cf93270e1132ee17c817c8e131b7c3388075059604e407680e106e649fc097806100a61c2403880a30dea20043838737197616d4678d34d1b1132ee0298781a69a35aa39bcd831b6d1c260298e2d1b5a35fc037811f24411b467218e1f0b6a))) (q (ReplayFast.packedGroup 6 0x133c0034de58d0e0fe26f0c4ff09cd37766b19297065a462a6edcddd02be376a6eecddd2082059c8534ddd82ca05840b490429bb7058c0b090769b9f4a243b84dc9807a0154063807d0556371e92486e49b8b141c0a9437b80760e2c1bd8bf197e2019a6e0cfef0afa3fa2298c5311b73119c2704db78ca61a8a698c07d1a6205fa6d9c16504e604426d8c46709f614842704dad9b5a102420991549b5b456c20391569b5708043444da78a1a023a19bc6550d410cd619b83350c59368e28283f885970b2c8924d9f86620da26cdc41b0709365e0868d938a16053a6c7c2bf04a9362e3e987af09a136262f386a09b07115c2684d7f87320e126bdc3090d1135d632986af0a521a923a0c035071e0f6c033874100fd35b62fb86889ad71f4c6b3c4ed0edd357e05f84529abb1ac43514d5982de0baa6abc5090d11352e33684be8bf717ec3444d2982de34a26a2c31b06f134f615f82089a6b05fc03f8d31a5121c8a696c33106d934a611a918e9a4b1c043744d218dfe03fa18ac31503bd04be09781309a3b096c1584d19a53e466c3644d138836114a687c147028a33b2183c3070551342e34f85ea9a0f09bc1504d0380620daa67fc6e10e4e05fa67dd2c5253d33d63e4922699e34a7c96981308bbb1e1c2ee47ff81fe1ffc37e49bb93760baa676c5f50d1133ae13782ea946f0abc8ba4a2986560e12511c2ed05d6194c4ddc2350d41261632986a09213057c074929e91e700f403e482586560e641b64821a3364a7a40fc7ab09a120762a084be9037496c3ee481981b60fcc047481786560db2409c6e91023496c94f48098cea1da417e433186620cbc31648018d5e194c29486a08fff492494f47fd8f021f0c2a4472d8e5a466c08c47fb82421cda149c65b05290a2e145861f05251fde07481188feb058c911400780e2001a040c06b01011fce32192728bb3087c2ec47f1818e4a0a3f7c05d23310c9e20683268fd7102499147e78a1e288a1d8c07107610e6e10e839a8ea301ac3a847e184724aca155c1590555077602e81dc8fbb05649a5439d80d60e723edc06123091f5e055921680cf014c03341df80de077a098c06d02610dee02c837a80fb01ac03e43ad80e20eb21bcc05906f10dfe02c837e86fb01641be41bd80ae06f208cc0550231045602a8114822f015408b411180aa04421d5c071075501fe035807e84db18d4136447d8c6611f2240c633090111fe319847e88f718cc23d44798c6611e22b9c6310ae51f4e40487fa8fa320243ed477990121de23a6c8090e991c4640487108f9720243e8477790321dda3c4c8190f111b1640086c48e03200438047c990224caa35ec8110d791dfe40887ea8ed720443bf47698ed61da23adc76b0eb51d1e3b587468f871f2c3e447b38f961eca3d3c7cb0f4d1e363e5878c8efb1f2c3be47c18fea1f9a3dfc7f50fb91e2e3fa878a8ef71fd43bd47b78fea1f4a3a9c8250ea51d8641287e089f31d8427c445d8ec211723cec7610fe51e6e3b087c28f331d843cc47878f821fc2367c7ef0d9d1c9e3f787268d83204c360476d90261db233ac8210ce91e0640f86748eef205c33a4773903a19d23b7c81b0ce9183e3ff860e8ebb1ff430747538fee183a27cc7b709f111763ce845c8d9f1e6c22e40138d9e004a364c6c900251b1636280128d831b0400946bd8d7a004a3a7c22d03d11cde074805524711cd602d93028e5719bc3a7471980ee46b21dec0790779023e039808e838b016c0e243bf80f20efa1e1c0790785073602d81cc8393016c0e441c780b6071a0e5c05b039507a603b81e883c701dc0f141e580ee07920f3c07703cd1aa633786a88d4f19bc35346a38cde1a8a350c66f0d411a9633786a489c719c427144e58ce21392273c67109cd138633884e0870b01741c245778c7215da246c63b091913a633884e882270e94089471580c249ba384c05b22b91c1e0308d348e07018469846f980c234b237bc0611a511bd60308d248de7018469046f180c2343a377c0611a151b7e0308d068cf3018467f45b780c233ea2d9c06119e9147e357868887530aec101414b8bda1a220a4c14b0d0e052218ac0e900aa4792186c53f08ce139a16dc3150d020c32165d0e104e641ba089c0a30c4a186428f8113014623cc373411382261864312829082731d843c341138cf619e416581130146089c337830505e205bc054928d077601c40308d0b1a62343c2078217031609540f581df0dbe1cd2089c67b0cf20b2c089412f90221c52089c06105b5028e37380611a3a018469481390146218433b867b0626044c0308d13251e33fc683816505f204bc67d80e3023a018467f837780aa4bea097c0611a1e344c675867b0ce219bc09d80ed19ea081c8fa81ef25d629bc0b68a7b0b6616dc0978d308147018468e80611a52044c09c86250c320a5433b867b06261c640958191075201c49bd83bb00c2344c9478cff1a0e059417c80a30de220443909231053d0aae071811d022104e61d781130256189430c8139051e0aaa09cc113025604e4155c191055621840308d2905b7343c2f885b51a6904e613782ab044a218402d811300c219bc6948d0719fe343c038815b00aa08642f88d35082216d416d86ed1a621a4409c8377181e07ac2ee87ed0fe21fcc40087c10ec21c1c37c873b0146077c0bb800f0221) (q (ReplayFast.packedGroup 6 0x7c14e88f9248e21b447488e18a024962436c4a310d922168cc854a90db21b447382bd11d602cc052802b002e12b447088850a1a238c229836911eb10cc1a29130910b18cc27688f500e601d40a880f91c8d007e95588851bda007a8b0c5052561007e92388eb22c2007a307c60f257f1e9c23c52ad80e6009c00b8075021a05426f6c885255637b48b0c50b057a4b526f6c01f22c122c628683fc803f097c31780b3016202bc00f807300ea0af40a781491bda13ac28080f9116209b43a38675250717344a251618c5e01cc03a88f5057a458447384f30f021e9c0a781490a0203e49415161857a364e03980751b2522164369161110a21e294ec4fb2559221632182bd248e4b14442516190da142c317807300ea0af40a880f922c221ac94cc80523b64bc214ec29d25324a7493b92bea5ab18ec71852d3a47a09b295fc86d0c860af492392bf110a21e4962c4f30cbe20143d0807300ea053c0a4850101f24a6c43e52c38b8a2252960c25904d94afe03980750a16054408482a4a48f0af492352bd88224d9a95dc78725ed4a7614e929d253145a631782d122d14ae60e881cf1e613f660f981ed1fb14ace0d181a511854ac603c8073088e0ff2956c07900ea148c27252ab816202bc03c866f05ea028a4a2c5c712894a7615e80b3016202bc00f807300ea0a940a4814f1bda03e408484eb0a0222c497887450e8e1e9c94e8939253624f294ec62f253922c631788ab116222e42e68e46853b0a7415e8d96a5530e9c2dc529d8b9a19d294dc45708f54a0e23d845711d116f60ed85bca20f01e403a84fd2505417e0ed83a720be441a94cd277219f433c44c529381f20522867c1a311a9417e82f8273219d4a3623d928b84da1ea63a387a89b2f01cc013801700ea365c0a4528388c2139a940c07300ea053a93fc6b10d4949de15d927380e601dc10452718b8e076c15b85bb24df1f043ab526d8ee61edc2b9526b93120b4447444e980f201d4233853309d149a643585c7119d498e3219262a4cf497c13c523d8e8e48f2931c2790cbe497e36b880e91eb171c47a525d8a26134a92cc07900ea495623384e6a4a30af4188524780e601d4283814ea48b1f4c41452438576093c18b4e4788ae391c3b75241936a11e291fc62f0cc148f6407865ea47708ac0c981c6a473012c04751f98b8e17448fc52318b8e076c40a9295056148ae33e8677033706640cd862ca44f0afc751522180ae061c35e4d7f865635fa90fc411064248662be837ea42f0efc94b84ff12854846038840f0f91481e06480d31d59481606c81fd011d480e32286949047208c4015171a2e2197a4a0d203122a0d244a0520386960d144935201868e0e9c8a851fd8c5e4c048b14bf197e20de28f6c4290d4147a61088215203547961138254a35b4a2403f51998f861e028c7c0d1080a45728c4d0d521e6033c208915ca30b01dc11680c0a2eb08c40e2517381e647ca8aec0552441455e35786a0a2ab14a417650a78ad219643165041884241027fccffd09263fe283bc15920df497408b5043893e129c1b44e1fa36a1d9a4d8c2d123d12646286808d02a525e611382f492bf06d486d48c78d6a1a2242ec5030d111fce70f89790fe626c44af8991208613b43f989b11c9212c4463885c92bf1fcc4d88e1f12f212f425a885d12be13bc72488c781f6231a821c4a312bd387e70f85010ce21fcc4d88ea58c6e3a92820c33307093fa63e587e486e30234105436786ce00741b84ea58d661a22751c0db011d3a7e02583ed065a0da24dac7a70f01223e40285848fe7223c40287f30b0a26d2702c5c31c093a6e3d087cf0ae6182423c4e9988c2123274bc2c905693a4e1af848c9d1f171c40a87610b793a3632d849c9d13096416682789d071dcc3e085be911f1ce44474e8186be15da73dc52109c539d63aa91b525e139ce35b86889cdf196c1474e6d8a1e138a735c13d0d1139a63e285489ccb144c26a4e579bf61f1a725c7a7101a197a724c06d00e237cc22b87af1c8f1e8c23d4e438c1a0ada720c5c70b7d38ee11682f09c6f201432f4e318d721a223f9c6ad0fe53846085848c9c1b159c2b28032935b10bc2a4499f88f603e40a9494388ce138a447c06d00de38323f9c88f132214a43f948f184924a2a3f9c7f311e226b23f9c7f30f6a1d6c35382c11c2123c63f987b10f821ed43ad806d00e201bc2e785c10c160ada3f9c88f132201b44cf85290fe611544d688f112f245b44a18e2b888e156a478c4670fe7223c4c88529133e20fc034806d00e223c44af8df312f2138c3f981351c4e1a9a6f9c4ef1be51fce44789910a52267c41f806909c604d471387f30d41389e2f485e7018211442ad4e258bd20302711d30905f923c6447849f13211fce32589b1118e1954478806d05821fca70ac6530d49267e036807109d613ec281899e911f223c70a850d128617144d6499f92f237cc4af488f9c2a223c4cf85c31359223e70a866f0c721a2415f888f0b8e26b270ac66f1c2a13ac279895f0c761a2470fc2bf118e068c4474e159c2a01b403788c71c3b205412d9295056d386629986a49c2b18d44634e1180da01bc15a4e0d918e382612d82b69c0b01c40378df69bff1ebc6fdd2f90cbd37de2b085be9be7115c26b4df1845a4b62354c6530d5137b628691b1057a4e8a6f5c15701d2) (ReplayFast.packedGroup 6 0x488a080d1e7070e4d042178435086610c41c68de10ca612fc08d8025002a0db42cc85750c724da402d81271e8e123c299862d04ae1e7c1ba81011d923b0c762857b02b20e6c9118ecf043e1a7c76d437580b63c2476f8ef50af6057c1cd92231e1e087c34f8f1a8203095c0128015070e0db42cc8389071a10c421a805b0a8e0404770857b0086061c2bf8edd01ca0dd410f82111de617c4772479f816a00848f9457f816a00840ab91f31db90dd60288d4f0df61b048e98375107504061c3805b00a2038c0ac929f0e1a496c8e9883b06ea15fc080927d00d601c47578e9f1e510406021815901c64a7c92d87250e0a1bfc8cd8257016a016c028802101361b240c48101058a4b148f98ef68203010c0cf8100858b115c23c879f252a05f416282b08aff038c94f919b04ae15ec2bf915c907725744d7837f22ca0c8440187ab1b0625da2bfc05106ea06e402186c88af701c4036883f107220ec6f9857b0afe18cc22b91b69e8f1a842f88f469bc34d0425f811b004a00541b6863906d24da402e805b1bc23d547968ef11e32143434493771ec220cc32d82950c5612729bbc0b7016a41be18082f09bc34d04012801506da18e41b49369017202dc05a853f09fe1a246f082bd05e1378625f811b1bc2016c0288f211dce4d947a5935b02ca09cc8374de1817202d429f848f097e009400a8369024e378426e8e9f0291378627f8de102820ff29bac0b7016a4dd29a4c80d0f864d228f3d36923cd4dd618082f290670144139821d106641da9b9c2bd02120a8a9b4c0b9016a19bc338853f0e05479e243936923ce4d049b8c4a505513d1e02d8f2d039e3d1a94cd29922c94dbe1399256a6d30e241c68f4d09164da29b5c6b9235d4da621884352002016c790935b1dce3b34071936102b23c32692c07f1a4a03fa9b2c06b00e220dc75a83ed1ea14d868ae84a510614d6e10f82111eae17c479d5359a68e3d3a9a4c4f30a954d06336931b89464c6c01080150962043298dd34909624d0498d84ad00ba009400a884b071a0e3c2d1836d22594d26256934126924d5e094884aa6934d0401280150962213c2d1836d269221629aac10d20014d3e02e934f26a70e341c79034a69f01749a6ced307123b429a5c4ed250d4d261a48f4c86870d0c3655347871a0e3c8964dcf9b9e01fa483c4f308f10dee18d837a914322840d48906a68b017402d8f2703aa435a86cc05b1e56075486c5343839e3b92994d329108d4d0608d84a30cda412699d90019fee4004766811d1dcd40067868ff7a00204840918ff6a003400408f90488e5b1cb40de533f9dde047476b533b8042005408653399de23c6408e8ed8a66f3bc41398f60a66b0b348e7933385f61da44174991857e2642998d1db04d94cbe490884b02f223fa996c0e322b94cae09081231ff54c6e336931aa65306d442d48bf8a1614341b44869917e21a40d181a911114c9e28086888f531ea4978531b80b64c6c991d0e3264307447a9531b8bf24c6698a81d1262f073c79d531580b63c840ea90d2a62702dc05a82eaa61b41c47a98121217d4c1e02e81d11e9d4c0e02e8f4f03a6443297ec05b05c20a2a26cc0b9004a0f9c26c83bca3971a1410440058dc21dd41c68379000a019a0b0c15f02c2472a97dc6270c56067297ac0f301de0532976c50102a54bae21483849b131ab46c452e9815a02ac68552e787da4b9619683bca5bb19543514785842a032493e44db89b647ca1d6c3ad0bb61e1c3c247f782be1fda96dc469067618b296cc21703794b5627f83b50a614b160af80e9023a33c239dc1df0e764aee3ce85daa5634aec2ed52ab82f24a3671191649b8b0afc0a78dc524ff03b48f9526b884a0cec1df519f8ee61f042dc513d82560aca45fc1a5034622fa89ac05b038e00a406050cd900a1f3c2b94fe18bc219443504fad8b9a0f727d4c45f1cbb196c31649238b92248a723c6bb233d37b61a489bf8ac215ca4c9c65b095e25124c4c6050c0e4a324bec5070ab5253e32a82e124fd251623384e120821272491c3470ae5247e2dc920d0d25246e1a48e9a87c71dcc3c583e291f313b428984d091eb0afc046820690e744d47ab838b227921b679090dd0716437a1fdd0cd21c216d4873429da4ee007e923801f07f621b414e88728e57194439548e389e618cc12f82d1246121ce44c80b1005226e40ed81c500ee21cc2cc89b3036a4332470c1f71f9d21ce44c81a5134d0fee14e80b3014a01cc015801711c6128c47084ad07f6114c1b4887312ae248c4b8893f09de115c1a284791fc21e7c3d584d1079e44c2439c29d0d6a12b447184a30056005c1fd83690166029422988e1057a18dc955891b10e623d443a894511f224f2439c873123e253c47cc45711f1246e43c891b12aa24e44a7843309da15243e28e5d0eed253e8bd928291f313cc319807300ea1e043d3814901f211ea471c8e111f2143428584eb057a0a7435a864d0a1e238c436859f129e1a842f88316929f02c4057807905ea0b2c4be894f10fa2624935895512f618cc8fc494f874e24fc289894e92fb264c4be8513137d23e615e86b50c6e4aac34448eb80f201d4474c50109c9239e4738fad07923ea2473c3cf07aa41f21fdc50d07f5238e058802903890fee03c807311c60e8c1d083fa91c701e4039802b002e168c1b683fe90db))))) (q (q (q (ReplayFast.packedGroup 6 0x3b6c8f480d3082a15f43ba837f001a00448ae47758eea49e48cd927d00124a7a858c3870172029c229805b1d923b0c02e8ed300a212fc284845f091a3b1c1f283f302b23b547538071081a031c2fc85ef1d963b6c8f492748e2315049b493411e5a0e1c02e87111a463d3c09384bf210b1224837d36b0551400e80a86888e233cb40809341200615343e392f90e22049482681271e1941368b28862a04b049c1545003870e02e40538f2d2006114c1e39369268217bc2fc90290796049c25f863b09124094676502980b64c5c7905025827a051415e82a900b60144790935b1eae3d3477e8eb5082a011c812501da2ca0e4c3be880ca00704047a98d2b070e4da49a08127097e12248018f45203717dc34483090551400e02d81cf1e553cb608083872682016c79690030796049c25f8489203a0e2c80d81d121dd406e31d93692682406a812c06d0fe140769a08127097e122480e502180ba016c0e890b0a03b18ec9b493412022406e6769015857a0aa2808c05d00b6074487a500b857638c2801c1012006017481c85f92046016c0e99012a0130744809500382020e1c9b4838b1ef20eb47fcc05b1f03074480b4f79804a005431d863906da35da1d6c0b9014e114c2f783ad00b6224e80885f903a640821d6c3c70bf20f941f983f119da224c15f83ac9127016c8058f89057e224a7bac1592109224e02d901b202a02dc01181e3201207bc2da8892875b0eb40e99028875b0eb40e99024875b15f410f8415016e008c19083ad0b6a078c0e9901c9ec344e47a3c38b22613cb60808f0780b63bdc782c1d121c53bde2fc8ef69e03074c8854ef783a24c52749c05d22720e7602e805b21be17e4981410180ba016c080839d1e9e39ae0e890de8aff01ac01a807f0dd21b9492d87c90366044221ac4dd07da05221cec57f071e04041c3934100ba0e7421a83cb11df41e409090c4907718e43444435873a15fc0808435024604847fc443580ba413408f9002873b15fc1c78101086610d41c3805d00b6009400a883b11de12941ce836d1cd50e767498387004a00541ce83689d270e3c02e805b1cd70744875439d8c724da405b80a700ba016c2ba81d120b243dc8589013092a123c071862d0fba1c1494493451cd60a5c12a81eb0bee0e747e483f71b5539ae010802304d1378627f879e91df0e3c0808433070e4d04431884d22ca201440588030f9e1efc8b388ef10b212fc480c45f0a123a4a477c90110b623bc2e785e110ce26ae31f8692920319042af81d10b0523be02e805b0cae165c2ae85730b86217a41dd34101f2049c4319165100a476c97888428403080412a478384e6087483b457f820201747b98783086210d42bf811b024e3b4c789805d1dd60564071805b1e4e02dc05a915d043e08741088f751eb63d0434f830505e11e0e02e807100da3dbc78085ab89ba1e7a2bfc05d02023c4c080805d1dd605649a08387097e016c7938431086610d4217857f1da6038c08e9361043e08447ba85f11e8115fe02e8d2326d2122c244857f109a05e49b589008aff0174775815926d24d04200805b00ba3c9c7758d23028a04ec3448f010d7217b403680e905463dd4137821f24a515ee04684008797049c24584be820310d42198431071a040435c85ed0bee0e1c33f86ad0afe1e0c2d583cb0af516ae260805b00a23cb47708f2f1e3e137410a8f2900e20c841d581390df6056478443cb88ce13042d584dd07963bcc4d58eec8b5702dc05a805d1f0212742be865b0cae0bcc99b88ee879713042179341004a00542d584a506d20db41fe85991bc205641e5857d011a20ea1e5c0511e923dec108807106420f2c1d54de19bc215f478d4de1935e25749a491648b5713049a084bf091616ac78d8f1513570c8490f92cb075516ae2a385ab1092218c433890da2ca200c8b3888d8592477a2d5c179023a24344888cf71db63b5431f821f0afa0c841d685ab0cc115ee1c4838d086210cc21a842f26823d347b5857b09ba12941fc884d120205e47884783870e10d4218838d0712040433f86810d5a17b42fb857f09824da49a080b9016a016c4a1830d0f063c947748f6d1dfe087c735478389820144446848b1356378410f8ef71dbe3b0c76e80e500da055c3c14ef79cd63bd4762815901c604749b04e6b80a201b4074815f0f0537867798f071db64b1478d49ab80b63b8477b8ec9258a3c22446c05b004a00541b684bf1d3e166408d820b107622347708ef71e5e3c7c036815f042a488a446d3430afa3d247608f07042201ac1ba483b935625744d7888d0c6613cc8b285c7260115fe05c80b500b60144012853f1e5a3bc47c0821f0f3e3c14036815f0df6474c94b921f1ef104061c4838d086210cc21a9341017202d401081011e9a3dac2bd883b0a7e15fc3458ee900b63c94028806d02be0e6c7ac869f1eda087c992483b9a3e3dac774805b1e4a4da405b80b508c213f4246853310763bfc1cd8f5920de1a2241dcd1f1cd515ee1c4838d1dd20e1c25f811b024e3c449a7815901c64a7c38292b50af613049628eff09ba3d9c19083aa8af73ba40ac805b1e4a02e405a80210a7e15ec2bfd1f31dfd15ee036839b24463d6410f869f1ed904061c68431086610d421783872682016c8f384bf023637840808f211eaa3b9c9b2935b0a661e7c77e837582be) (q (ReplayFast.packedGroup 6 0x1504254849f10c6213c8b288050f4211f422d845710674a7c3dcc5190f361c32138c38d0716063c1c380b9014e01743dc8271024e12ac2298f608f73016c449903684e309d4287838d0716104c0c7838700ba016c138913120fa39f4877866d02ce41bc25f8485093a196c32990c700a20334090883110c620cc864886684e302e4053906f08a5063e1c38025002a063c1b484a5002a0e1c012818f04e219b41b4848304ea143c02e849d0cb60a920c7c271004200544c7818e8f0b05740b38ede8b6f016c79580d51e1110ee3b482fa831f063c21d85b7088e3b5a2dbc27104ea33dc0c7843b070e155420983c70a0a35ec0b385b7088e1e1481345b78b6e36ac18585f91f3200d406287b89af73fec6bd85f91fe935ee761805b03a63fca21dc18f0b6e09d467b841304e20e1c2aa833f00b610ec1d68ffb202e059c6bd8f9907ee36ac0e990269b5702dc053830b04aa17dc6d54d7b8b6e0e1c2aa833f075a0f1c01a80c50f0a409c28687b906170c2c6bd47b980b6405c05b80a700a209542f881eb2076087c040478580b6074c80b443b88263b5c761843b07ca0fcc0b38ed51d4e016c76480510bde17e476d8ecb243e49e43c2478f857e20ea21dc06b00e23a9c1f68ed4831f33dc1c68275078e104c77e818f1d86059c05c80511d8e035421d878f0f7248443e485191daa01ac26092e71d4d3bf667b838d04ea15147634cf799ee3f941384ef783b6457a36ac6d522c939ae02e8d158c4e186c24e499b827a33b2138c271133617e4814499b9dee09c602e827109161a6e766902f071a40c2138c05b264609d47358387002a47a4010838d1d9a3c3406a854504e212ac08642718dce3c347738167004a00541b483c726ca345402d8f2108261554028869b0d124cec09e811b09623bf43c1899501d209c494f91fb0e1a1e6c28e469b9dce345402d8f2100a219a425f8995023609c43c18f5723f63d2c34d899a9cd7017489c805d1cd63d3a8f4c387004a005445f51e78c5646de30f849ca19309c48fd50259d1640561c78e789047208c2c250098a0a0da2798d0fb083d3c1605b802303d6078c0fb81ed1d611c4691e92c08aff07cc7984555804a005431d863906d909d62bf82750e2215542a985571eaa1c0c697936b0cda40922aac71104ea3c142aa8f7d1eaa0e2409390091ed5155613a857f0e223c1405b80a700b615442aa90c90712405408d8127096e1b9c7908ee71a2e3c34344813d1dfa03a48db8217043a08447998f4b1e7607ec1818254a36f0e247a68387004a00541b483c726ca03547738159080e457280ad01520123d3280ac021002a47fc80a513ba6a21bc280ad11b0de61a243369014a237008400a911a9dff02dc011933b09160afc0f18f348ebf085c0378021002a043431d848b0d123ba409e93731dfe09bc3af511b8c76043287dc0b900b600949c2811382261bda864c71104ea15fc76c8f52a1633ddc1ea8ebc92b3250449a834712b13c16388857f1e0a09d283fc4ef25353c1602e8f4f1db3049c83747118afe09d4388849f07160e3c19f805d1e0a154c76c913a9e0b0174010801511de3d82388c57f04ea016c388855320fe049c7828e6b80ba016c1c68e6aa0ff09d42bf906f893e4cea811d23d25e1406685f838d21793fe6862838d218d1c4638890c91ff24026245933a9ff3049c8604fe589163b62388c05d00420054388914f2276263e24588ef824e0432388c711070e0e3447785570ab2127c4c74f818bf2446a4c7c98f22663b66093933a931f0334030805b00a2009400a836d06d218e41e383e507e64cec3448127027a42848729073227e3f94074815f073523be02d81d121f51c460108015023647fc02e8711071a23ba388c71120fa048486347118aa641fc09090c88aff1c449a089950afe263c320865f100a476c97888ba8aff09d41c38025002a3fe438882750afe3b6402d8f811e423d341c48f530bf24c5a7c0d34104ea4da41c381271f0212fa76cc387004a005476c8ff989163c062cc836c9db30e2c1c6805d00b6019442a81271d273d8486e85f91e0115fe13a8ed90afe4d041c3805d097e049c7a793471d2515fe7fc8711094a15fa440c2bf11013fe613a84890c764d049b4805d1e9e049c8374f81891218ec8374ed984ea4d041c3805d00b60f2c98390de9d9f181c1364ec5900a476c960427584ea33de02e8ed300b64022192c5f903a6408a13ac27507160e1c1928cf71ef216dc1d64cf7871a3fe22bfc06510a90c9613a838d06490e6e206857e864b016c19281d120310c9602d85531f010c8e3cf814884eb4d043888ed904ea12ac4ca883d0236016c7648ec319ee02dc05a8051031e0c8c76b84071d8e056406a878320ee09c4767826f1db61a7c17a4323823643dc763427580b63b247618cf91d9a16dc13a85290a4215442a985551d8e3b5c0ac80d5080e063c3cf86891d8a01b4074839b24a63b3c137937484eb016c7648ec319ee014441e899521623b5c2038275064609c476d85f11d96016c0e78ec88647035476342759d860564763418f80b63b2410f82111db617c4765418d831e06343a942718afa087c93e927906fe0044192832324a609d41388f2d8cbe1d4c40147118a82040479693410e223b5c8588ec702363b5c87bcec302b2016c764805d1da601442fc85ef1d96) (ReplayFast.packedGroup 6 0x1f227f2c0b9014e114c0ac806101c6016c1f983e91c0e43b42f78dab00e243cc86a821523113f361ce838d0716063c0308811070e3de47f28fdd1f9a07446d590d89f9b3fcc1c6805b1f993fce336838707160e347bc806103a243646b683091d8e341e0f58d069fbb0e3402d8fdc9fcb0e741c6811b00b606e47eec1d1216506e61ce838d031e038c1c381b9090e0fdc3ee8025002a0da41e3803700b61c1494488771f9b07447e641b98a1a06e27e4c7a108f106e61ce838b071a016c8778159019a063c01b80e3017201440128501077a4544038840d06421f748ae87050e1a1b048e981b906fd3de62aa8e7e9a4334843824f0784223ad6069915c9c171ab43444811831e03e48008f071c163d4c0c78ee701c63c340ac80d50202204477381590e4a05fa705cf071c163ad438691d3073a3d3418d805b1e4201742f78873082a486275acf07031e3b9c0718f0d02b24a7a705c18f1e0e3b9c02d8f211a2e1b9c1ce838700a2378475a8e0b078e0f947a8840d06423c347b8c03d00d6038c0ac8877018e1ba4372925b0d8a1f240db81109edf056440988769c170e1c05c80a7004a00547054de18172029c00a83f308a6489c35b82750d110fde012801507ee3782783c39d071a3c1a7b2d145227e16d48814f3782b23c4e071929e9e0b05740bf4eff82ce4a7a705d36d08a533de0fb807c9127142c4c7439d912640841ce8eff112504062a08100873b224c1ce838f19ee074402e86f5070e016c01280151c1643ac45f8d6c873b0e7480888929bc3121c1b44cf791260af415f80b7014e095477f439d9126017402d839d02b2074482c4ceb9bc233b21cec893031e0e1c05c80a719ee114c1ce8ceb1e263cdc2868f049ec3496c07182ab03621b1279bc0f90d06054a789c0b9014e0e1c229805d07ea3c142fc81d31c7d3c1602e86f519d933ae05c80a7070e114c449805d0dea063c02d8e0b19d63f2475cc3f519d933ae02e805b20b2038c05c80a708a60f1c01b881a873b0e1c05c80a719ee114c1e38893031e048c0668037016e02d402e805b00a20e7475c85f903a241647e490d710ee05f437482f705f2496c8748ceb0555341e6838dc8903721dc40d86e8873b0e744494201816e029c100439d8d0e1a1402e86f5016e029c1ce8eff0616080267bc893031e33dc392812300ba016c0e8905901c62042768c5571da13ae6449818f019a00dc391928900ba1bd434286871d7201f40f5839d1d8e3bfe0e893449d8f02dc053830b04a93ae602e805b1f92074c2fc8fdc99ef1504449818f024603340bf489380ba1bd40c780151a463bac0718f13023a056494f925b0e4a224c67b8f710aae3b1c0638eb90ebe3b42763c54100ba3bac0ac811d02fd33de2a0805d1dd60564071811d253e496c39280d502fd224e02e8eeb031e3c4c0ac80e3023a4a7c92d87250e0a0e1c4498f7101aa05fc080c5450201224e05c80a708a60f1c944805d1dd63c4c071805b1e4e03e405b8051004626444448eb907e60fa47b28f6f008a0c7444981e31e6d224e037818b0d81222601e8877818e01fa192c68b05e509d601280150a064022138c6270919063e13a818f04e20c9443b8893070e222405c80a708a6143c3368cf71d8e43dc08d84bf1dab14244c7c45f0919224e43b8271031e09d402e805b00a21b9c68b8ecd1e9e3c847738f4d0826059c18d85ef0bf221cc79d857d06fe474c7698d0f1d6921de138818f00ba21dc7a78f4d07123d4a43bc18f04e2224c43b81270cda0e1c76a82750a1e017419284bf090a127430c898e9db701747888f1707123c4a76cc3891e553a4e75e83891d6d15fe79f83891e890c961388275064a15fc763888910ee3a4a769c06b0422032437d457f864a09c47864325864a09c40c7827500ba05742bf86e71a2e3b347a78f4d08260e2418d8f530aae3b4c76c8eb5028a3b4276cc05100d6031c9ad86fa9da701747a7841323a60dfc2be85ef1ead15fe138805d10ee15fc769805d0dea3a4a768c5590d1115fe283857e9d933ba44acc3891ddd15fe13a818f04e221dc44483250afe1a242ac8ed9112523be1c3895891274d3c76b48898a1e017499e48778042005431d88ef19f115fe28786870d02156c20980150afe1d7e22392268aff1a1c340855b0cda1d7c2fc80b700463cfc75982bf10ee078c2bf475f8d0e19ec34080d31e0a222476881270ebe3bfa444c2bf10ef39ac24f857710ee0d24444432584e2016c7908ed91d9109c602e805b00c209c419290df2026016c02e8e0b1d250c9613888931db64c1c2ac855700ba0c943368061024e446c8014efd8a1a123276dc893070e09c413a839d00ba0c94030850f19ef049c67b489391260e3c1388061031e017489c9039204a3a4a76ac4891d87141c25f4e938cda049c0108015210a043273ec65310cd224e138818f04ea017489690351cfa3a4c862805d225a45342049035024e41e409088929d2701748a6812720f23fe42a2812110a939f60c7827100ba41e48628121085e44b481a8127072219b46bdc77b10c60eb6405916484e30e341c5818f00ba016c7498387031e0e2c1c68271024e12ac1d6427184ea0e1c0c7838b071a09c42878d7b088e41bc81b4d7b875a018467bd11b00ba19b425f8485091212744c7d36b0cb60a8a1d6c0611ef20eb481b489382ce))) (q (ReplayFast.packedGroup 6 0x3cac78b840d064205640638325078e0da423880ff265a1bf492486bd036e0aaa07ec201070e0cfc08d881b078e17e407e425da332153a07ec03d00d6038c02d805106ee3c2478f8f2902b2031c43b840d064234d469286e90dca1bac27987010d8a1dac3e4872701fa09741d5820f05890dde01e807b064a3c2c78a9207235a1dc490f8eb4864b00f40718f6e84031fb408d80e3070e016c1008de11d763ab47578071081a17e47498eb284031fb41c385551e2e3af41fb82011b563d12100cf77081a01c402d8f2b023620da050c097070e009400a80a103ff12941b440a1812e009405c938507d602841c380970aaa204418580b7014e363c6b640a1812e0fb41cd805b014201ac75781cf1d65028604b83ed078e0e1c050839b073a063c0ff8f171e163ab420380d70402059c0af8f190b563bd2100c03d00b63c24108805103ee02020ffc09707da0f1c1c380a10736046c0c780e3073a016c0ff8ebd1d5e3acc2038e9283ff056408d818f01c60fba050c3e51035025e1cd88110236063c071839d070e02e40538201064a13640ff80a102b2025c22983c707d20ddc75b83ef902622221bbc3870172029c22983e9078e0564071831b008a0ddc20a83ef251221dc2f78ec086ef02e4053845307d2056402d83771d5e3acc10880d326590dde05c80a708a60f1c0ac805b00a2031c7b8932d1e3e085468343018c2a184424e40978236136405080e30a82154c1bb831b008a0c040ac83c707d215fc04b84131a6a3afa2bfc05b00a215fc78f8f711d6515fe0ac80e300b6034c69a8eaf107e3afa1bbc15900b63c9479f8f6b0422034c209915c860302e401283be81430284071838700b600546828f091e1608441bb83010aa63c640b3841322ba481c1f49226860334141bb83010d0202e405b80b5014e114c2f783e91e3610544a3879f2626137417882830d410dde01280b9270a029c768845307ce33b2050c0e306ee0c6c41c80a1012e105467d857f1d6232ec75ac5ef1e353ac62f78f489a0f17bc797457f8bde3d8a1bbc0e31e223cfc7ac815901a60be41bb41ff873a0e6c19284d90402046c0c780e300b601440ff857f081a0c8441c8f251e223cfc7ac821102b2034c9b7483981c6016c028804510723c246838f0e90730114071805b00a220e479e8f1f1a0f36cc7c087049073038c02d88371e46084c675483781c63a4a2bfc05b00a23c547948f431eba0564069821104e6495c20a85ef1ef507fe1ce839b064a136408d818f01c6016c02881ff1e2a3ca47b38159063601142bf41ff90220e741cd832509b2080408d818f01c602dc05a8051081a0c8441b830110720504683804505d609bc0ff870505561cdc77a41ff80a21b040ff818900b6061c78e41ff816e008c0f1c1ff03c5341e20680e300b6341a749c1591e0d20e634384d90236038c1c380b9014e016c1ff84530aa612dc41c8d079e4a3cfc1088f1119d7056475a48398d0e0ffc47792930f3e13843138576906f0e7440887ed07360c9426c82010236063c1c380b9014e20dc41c8453134714341ff494780b63c247858ef5240e08440af932c90731fb42ab8559096e1a2431c8d1f07fe23ba41bc40d01c6016c41b88390aa63b446978d051a12344441fc1671e0d20e61c380b9014e114c1fa883f02b2251c41c80d31a2233aa4a3c05b19da34241088d10907f34146754839881a457241bc0f9070e02e4053883708a60fd40a6483780b6154c7688d2f1a0a34246888d0102ce034c10892228fdb02dc05a92c70145136605c802500e213649c286f689b313643ce80710fda0fd41f48d2719d91fb63ce83870172029c2298837096e3b4441c83451a3d13663ce806d00e201ac67985b31d563aec26c8cec8f3b01ac03780b700461e7475882bf03c51e760368071002a050491383e91e050c961ce839b1db6046c0c78325016e008c3ce806f03d23ce23cecf69008a0c6c0ac8ed901c601442bfcf8107df1c1494f4325873a0e6c100857f1db6034c0ac811b031e0404184c17f02b2038c67d4201873620441ce818f0bf23b6c336832521f61a14343830904023b1c6838e92864b0e741cd818f102217e42f88f61082a3b642be8edb02b243ec08d80e3002a0fbc7b48d1f01aa04046b6832500de01ac41e8f351d6e14149024325843e02dc05a805124ae1bec13782730f3a3d642ef830506490fbe1ce839b102217e42f88f611db219b476d90fb071234ac6b6883f0b321fb400a806f00d601c479c8ebd1eee0fbc90247ed831e0e7408d80510fda268c1a3850d128d3d867bf83891ed920fe1ce839b031e20442fc8ed90cda3b6c0ac811b01c6014420a857d043e20fc4d787ed1ed203548ae47ed843e15f420a80e3063601147b087ed0bbe061c364919b1dfe36cc4114ed980b63b647924fc3857e3b1a1cdc39b1f9a016c0e885f903aa42aa40dc0b9014e009400a8453096e0da21f8c1d3216d0e6e7e6839d0716063c01b811b01c60e1c05c80a700a203340ac881b0aae114c1e383f107ea0f9c7e381d30bf23f6c1cd91169037074440d4f81830e1b0235fc15901c61afc77f8f809bc315546f0481b9f9a0e741c5818f023620441c384ab1fca02e40538453078e00dc071805b0bf2075440d8fc29f8f02e40538453078e016c0288fc70bde17e4035887721e643543728415042a) (q (ReplayFast.packedGroup 6 0x197a050c4f507bd025e05380151b4d001e00381b9012e20441ce818f01f204040c681e3031a0e1c13a83f707ea028213ac3870716136433c8ced070e0e2c26c838d0cf2016c82d8dab03a641920c6c387071a02e4053805b08a60632080c0070372025c1ce818f01f20e1c05c80a7004a0054080827508a602841b4848702a509d60c78101000e03e40f1c50d02a5040604b8cfd000e06e433c839d070e040405083f71ada0c92080ccfd0cf20e1c05c80a71d72114a003c1b9012e0e740c78387017202d4053805b00a2040419f838b008a3b247708edf03c6114c2fc85ef078e3b9477980d3042210542be827502820fa476e8eed01ca055c00384cf257a1304778868b0a7d09d602d8ee10bf23b941088edf01a60f1c0f1868700a23aa41ff87f107d63b743c2879f09ba3bc2080c1b9012e19e41ce818f070e02e405b80a700b6014401183771dc23b7c0f18ee902023bbc2298de1078e0f947548eed007a103419088770dca1dac1d584c10f3e3b743f8821703d23b8a080c09700b63b84408839d031e101c06a8043030e0fc4772821102023aa415f8274820304040fb888087e31a1c34286791f850dde02d838d031a016c2fc81d103aa414a0dcc09710220e740c7838703720fc41c5837709b2155c2ac86790d1113662aa8da486ef154c02d837709b2057482e85f903a6419a26cc05b208a17e40e9904686ef0e2c01b85530cf20e1c02d805109b2412c82290511bc217e42098fa1208e01ac062837689b30e2c1c3805b09b2147482b85f903a6418a28ec67900b637847d185f903a63e9a26cc123019a1a1401b85570a8219e469a8d31078e07ac76381d50716009400a904320c50fc60dc8553012e19e41ce818f070e33f477887851da213643ce83f11d5113662098679002a378491381411dd20f1c1f48edd06363bb407284cf075648a409843f1812e06e41ce85531de21e142098edf031e00f406383eb80b63b8402885f91dca0dde1088d4f251233da13ac1e3014e014400a8141011e3b741f680e51dda3b7c19081570d95078e05b802300de01ac77181e31d5106e604b81b9070e204433c839d0142155413a866d0956406c192cee500b6073c77041b9873a025c02d838d031b074482d40a19d920e2c1c6907c812f0e7402e80a1031a0e2c1928ff9037220441ce818d07160e3405083250cda0e1c7bc805b21de018404b815903a60fac88c91530aa2406a0dcc811073a06341c680a1064a19b40c7811f006e025c07c8387097e413422f880d091a1f0c0dc8376864b025c0c780a1102203e41c380b9014e0c942298ed51a950c960c7818d023e0e741c580a100b615042a9832502b203341f590f103a61afa1f5c541031e063408f839d0716025c07184131dfe127c38684a9109e1e6c431851906464592192c05b215e17e41f8418d8142025c0c780e310220e7407c8015031a047436f83eb09b215642ab8d050bf23c2c344875f1a0a0c9226cc18f0142063408e8eda87df0e247be43259d5a481c19243eb81f20e1c3368893097d063605080971022063c1c3818d1a9603e444942c58a1612320c6c097031a12a4431418d812e02840c780e3073a127c4279165100a1e840c68389080e0e6c2a088510a423dac0b38832831b025c050916510161dec401818f093e213c317883101c60e7402d805107260c6c0228475069221641f588670c7e06347958553058906368b3818d0d92466c77f8db30d2d0fae04b849f109e0d2442c80a10a520b1673585768143025c408818f067e028433682c5023a218c80e88110cda025c0c782c5023a05640718387006e0fac25f84710ffd0fae2a082c5019a063c408866d012e04740ac80e3253e496c392818305ee0aa2162c387004a00541f58f01102219b404b818f01420b1419f83ef1af60e4a1f7c18f006e127c0c78811012e0284162866d070e0ddc8d4904c87d7204433680a1067e025c1ce818f070e009400a82c510c6216c320865f100a202c40687a10ef61f0c1c9803706ee127c8218fdd109e0f946d88851073713bc22b847886ef038c42a84bf0a9a11c46908efe858b016c08f8f091e2e17e4162432580b63c24108806b0dbe01442a08ed10aa64ce40b384131da6494c3cd826f04e61474787868b26e90c8e40281b789de115c7e440fda3b21a4a050c18f0142047408080d502b20c22050c39d071a0e1c2aa881101421b7c75683f71b563c2c02d81cf1e1102861ce8097031e204405084870dbe19b41c683870aaa016c784901b0589028603d838d085e0e1c2aa80b900b6009400a836901424e141f580fd1e1206dc3408d6d058b073c78541b787d603e42ad8521064503f61c38d4a81430e1c012801506d210bc28682c4812f0e1c0128015012e22fc0c7839d10220e6c050809701fa06dc03d842f070e1294162c025002a0ff41b441b7873a063c408839b012e028407e842f00b606dc2db8f090202016c784815902360c220dbc4ab073a063c408839b012e028407e84070fda046c0718051096206dc0ac80d502024a7c41e899524b61e0c8ae87250422060c100c6d322c906de1c384070aaa038c05c80b700a23c54756807106420fdc6d58f0b0086061c06b8211002645748e9816702ca487c1bf8f191e1e3c6c2bc8d0a81fb046c071838700b601440128015040201ac01e80fd1eee) (ReplayFast.packedGroup 6 0x3fca8ffc0f91da947a6320923ea2b317243c051538b9248fa7bed15322b20e2c7be51e38b9604028eec4f509da319a8ecc56319b546fe8df84f109da31ca8dfccaf09ea31aa8dec6590ad618b28ddcb1709e22cc2092c065024946d63178832a35b1ae44be4e658c5e39928cfd19f09da13d463651a9974613b45cc519f98ea13c46585199886615228c4d18917a613c45f6518989da13d45e8515198de13c4655514d8b8e2aba8a2c1a3158140a62e19028a25b12945175117859a458c78188030a86459c8e750fb999a13d463d4c5d991213c462e50f78ba23f249069202a1e7323c2788c62a1e317142e18c5aa1db0cec1e14b8b971613b45c650e9953e13b455050d98c6a1dda369c6d30cbd43162e390c4a1af190433050d58b9e433611c85fca19346ac2c250c78b8645c44df50c59f92483482650b78b961dda7f0c3491fc142ce1a487f1215f4afc3ea50ab836a4032842c44b20ef14348f1506f89de13dc6335067a32a26fa832c4ef09ee2c52831c1c50b2d417607d847aa0b7159c2bb505989de13dc6364dfb9bf63f2282bc5c70f01414e3208f48a09b17443228692a097115c8084f2d84b23cb2821c34b1d353f867f087a508f140ee27784f31661319627784f709e6319281ac4ef09e632c2817c0fb107940a62e38a72a04f4a2c240502589ee1dca810c2590c921d4a80ec5c30b8e2922572c64115c9406e31f8f4884bb05e412e50178cb20a42809c769034d40463199240a0132d5c2e88b4e9ee33dc457f5003a49629427fdcb450ba22cfa7f9c64b0d413f962e7919e9fbb0cec7ee4fe18f6e26fa7eecfa1077d3f6e21785cf0bf93f363b987c11f913ea62e18fa89f4302fc0568fa09f93158c2e885b89f8f171c2e28a409f871dbc3e5818c98ef037412a4a9998ee172c2e48a9898ef2b142e68c769f53171c2e28a949f4f03e441e4fa38c3a138a7d0c2551ec13e066ae859686770cec7bfc32d0aed3dee2bb85a506d1262611c8202907b262441e4f79839e0bea7bbc4671d193dc62e88af89edf17142e18c6e9edb17142e18c789ec73a6c4474f61883210942fe4f5d88320efa41cc5c9020111fe41c847e9e9318d43304ded8b8a37b27a1c33308420efa79ec5c30eed3ce65d0916319893cd622b8ebc9e63001c4904f2f8ac2170c8cf4f1f8cde3c7a794d297087e100272bce570a953c7e329862c9c2300bc94b43618a120d847084cf799ee1d5278ec2bb118d3c6e3f287cb137d3c663178631169138563568e149e2b0b0c67d4f118d562152787c00712653c26003892e9e0f001c47f4f03859a33ea780c00712553bce317863511a13bc6016802f03d202fc94b4ea9817602f47544eef82d60bc2776c12b1c113b8e017801d02193b6e31c808d057e14343448ed98bee082a769c0f904d90d6e1ad857a9da303ec1364ecf81f635c26fbc5c31bed201e403865e9d93267c8b24ec78c8e0b3434a4ec581f204ac0a8499f8a1a20143d0899e9d831ac43504ebf8cae165a75ec5630c823cb265dc5630c8a32ea75ac2c90b0a46e468e4eb3a37a37ca758c7a70fa93abe97891dd0b093ab6212822f1d511af62e786bc9d5307a40189296907b197c40291db0f4220f26fdc63f1bf61f92749c80522c939963bb876f100a46d4767865e9c934b6c94b49b5936a11fa711c66d1e1937fe2e888729bdb158c74148f988ae23e26f0caf315e22bd457e8aff1ba7115c47c863f1bfd3736235862c9b97115c6f991bb08f1371616088229b7f11ac7464dbd9d3620126d5c46b01ed369e28988229b1f33542898cc09af71adc2ad4d5d8c221a226a5c023016e07a269ac24d0415231e31b88c69a6346a48b24cbb997634962b185d10b81348605b80329a173b148b14d078f8220ac34a4cfb9c46458a67bd2f90b0932ee3e987e4936318bc3198b2c932b093c1fa494786c6100245fc05520ed229614b828a9103001c4524877800e246242ac64b0d4920fe9858694907b11ec41cc60d04d920de31f866090674c048b248318c7e190c575481b8f064daa409c5071b89204632389b08fff031c698400581a20012193c0d1064d020e01f80828fe3170c6f647ed8c763ea23f5c4ed1cc91d0606587408faf03543f543b1881a0ec23a8c0350ea10eae20283aa873b05b41ce457b8a1a15ea3cfc6b924851e7616691ce8f3713bc72442ab80aa0aaa3c2c0d90fad1b2e036867100e237348d18dcb00de36fc4308dbd263a374c31086190d951e0e01180b703d2008405a91f5249e19e41e080e900ba1bd4012867101724a5c37b840d1e62016c37782110cde057c051928f25460bd235fc6b10d7d03d60b680f4837316240dc476b8b9a4b0a3afc6ad1fc11c6635591be8e0301b40378e088d9715f42cb87f28d8b18d43b946bf85c24b7235ec2c125b916de11281ca8b574e54000800d17e115fe3298d5c8ab318ac1484557a412019a2aac42b02de1a7c29f455183164b622a6c5331285136e35786a481eb03d426d451d80ca28e226cc46109c50206065840b01010fde2b5803281fb18fc07e43f58d7217f21d5c31d07920eaa1f8c58b25d50fae0c9871887bf03d426f91f2866f0bc419b82ea873b108c26e853e86ef141c15f8e72864b0af413ac6b1062106e630d86130c42189c8f58225038d063e03680e902be1b2a0c6c5c90ae50406320855f219a)))) (q (q (ReplayFast.packedGroup 6 0x2d5c2e2863309e638729f4c62f22ca201440687390f86382427a8549079a10cc70e8b109c1338245904f398a7e0c8c7468c57172a20149f48f3919d231546548c8319b24d962e29364a86b50cca1a5111a1ca44440e98f54a86b439c0e79112a8671a4488481cf21b550c60ea81cf1e411de697c877927d23154641851d285f10cc1c9542da2be3824575542985924aaaa04c48b0299188e15f94090c7208bc31181e9017a10940188e3b014650a41b4542b8cb611ac133862ca853142c0a5540798ae501c5ff540596862ce42899404a84f196c14853af82e23a341764c6d98da459462a8cc51952320c8e48cd898db201440687a10f8631b41cd8c2d18c6466464c4c6d996231b49d78548a8470234458541fa846507a41fc2c9107e0ad2a12c6351c39508e5d09421104e1ce4a11915f1725508676394210c8a2ed2a11c7390f420e6c8af8b9ea8430b2434a4ba1859247ea5cac7390f422e841cd915f17292e868af8ba0a80f504ca03541f81e2504ca0bd41717ef161440287a1073645a45af43239822302c5f58bf706464782a0ec2c905613cee86981d11e7542ae1508c0916d22bf45f48a0101f642aa2d5c0590b55506e026810ca8333d540e890e4a82f45a45ae541585920ac49858698a8272fd42898bfe81e3315c0785411973e2e1c5c98b7723922e9a078c0fd280e2ffa077c0ef01e218b2a07c4f71c3950368f98148a8171404270433d88d20cf28d3c25f036a469aa04c5f10405501e5ed8bf517d247245e55405a80a501c07e8b0f165a2c7c8e48b38a80f2c4459d8b2123922cbaa02cb4301fa2d12894c2c92405440e89490a1055a440aa01caf515da2bcc5778af10a264722a00c64118154ffe0da8cd09ce7141c73953fd810a053a9fdc0c1010a204a9fcc46f09c5081e0428206a1e70b348fd5059a0b243ca1d9d18d1bba0ecc8c85387894a274a83ec34920cd41e622b84ef270d3ba683e8ee9071a41e29fbcaed27eb158449153f3966e4f9458e53f1964213c459d53ef800e21c289bc1d9226d4fb61c685aaa26f0e942df512f959a06b45a75101a26e3d44887912f22020e2c0f68a8aa7d715842dc53e9a606197a9f3c23f08754f962788660a7c7089c17953e1859a0bea9ecc34b27b14f7e294875ea70f4e1c40a53dda7ba13bc2788c60a7bb323427b8c6aa7b7143c6bd53d9869230729eac34b27a94f5e29686a6a7ab0d2460a4e278d5e141c71386a0a7a7144c2a553d18ac616ea9e7c6b906252e5e2778b96999f144c66751c386aa470a907cdfb241d4f3635c91b3062d4f2e205821b07894f1e9e38aaaa4cb13c493243f78ad20fda9e4c6312791477e2528b2a999f1ae4401916723be0b0466753c98b9620da9e3cab708ae18bc5288f2d14cd4f162e585c315a14f0e2898a24a78313cc3188832a77f115c79653bd8d5a1a8a1d6c7b707594eee35692dc9e373c6c9d44f2d8c863cb29dcc5c315654ede2e585c3154d207e40f87cca06b40d464c53b58116078a768c2591da1323e27984ed191d1f2e3e587c6a76706a452853b18abe1fe29d7c433186d4eb627990e89a0f341c9d453ab8ba229d29d4c5610b754e9e27984ed190d4e9627984ed16454e8e1a4839a9c3f473470f826ca74306d42c0539f894a279a9cec3a707b92a667d48a98a73705340a79399809204329cac0fb204d4e4e05e8452a723173c2878ff2a71f08bc2bf538d8c5e20da809c179202619d26fdc4231ac5130e2618dfaa7170e9419f83f8a713166465153878f56134a8e4c345086647241cd47af8f5e1e8c1cd528b81f64a2c83f425d886609728b6c3a722da135430493838a1e16e42e78ff2a7031404752537f868a40429bec50d1d494dee27a84f316254de63bb88270d314dde21183bea6eb143c2a45373825605329b7c0fb20fd4db69138836a4bb1eb492e5369852e39ba734c50f0d4931960bc82fe98af319462b47a588ae0d1421987a507360e9c3d092d91cd14d9622b83a70f4b0d14219847907ba1e2c3d253618c864d429adc50f0ebd4d5e9ab85cd0b8a298a9abcb850b8e295a9a8ce4b07354d3e8d5865ea57f4afc2e685c5154d4afe62f85c7151d3f1e7e392bf14994d2622b916c990b006c018836898af321427a84ed18ad321662c84f1190906de0db9226a68718148085227a44e17142e38a90a4bb115c92e533da67a17142e38a92a67b31c42e68abca677144c5374947a002001c9ab46d58a1a022c4a3447d8daa11f299bc2590c8609da999c4f309de32ba996c1a315414c9611f82faa63b32bc22b8c96a62f13cc98ac4ef17d93fee5a08b4516863fec07e484b800e212a989c0871d3e0fcc21680c0890313cc2404dcb89de372a983c44b07f94c0e31f86430c822eda980c5650aed4b665aa8513166d4b2e6b192c7884610947f952c3816a14fc73552bf8b9a2c7295ec4f509da2c52951c071231d464e31a91929e533ca41ff527589e22a4a743c0ff1d0e05fa932c8150f5645b2927c6391c15492e1af9243865a0efa920d2410b8a171c54e524195a61734640523d80aa4992914d2290b8a171c54d522995a2173463f5227956617346344ed388aa18347695223a6661a52261c585106e200c8b384c32099487e2e688369da73b4c24652198256135a906c6431e91481e27984ed19152b2e0808acaa40b0cb41e14ff38d56) (q (ReplayFast.packedGroup 6 0x47543f6491fa006293240cc04b103103ce79d80a119a615d431c891f07e63a041ab85fd0cee03ca11bc90d066103ce9f7804b067e01cc25f92f519ae08dc095813b07c2115409482a10cb618b407991d487c338249e3922b066218fc32f88050e721e84164882305664c2c12d8a46846f335c25f811b07e614349f7804b00e64b3411b83850922125c05f80bd080618b41788ddb220641d413283e122221a448a19109224a43fc84e9069041e035c0388374a0eb00cc070826707c244443489143221244947a590ff20d2083c95142378a1a12fc9668cd702360fcc9f7804b067e01cc9b89313236e00cc11b82ed04620994a134237841a08dc0df91111bb6440c8a1840927561a44882907522823d5c851806f01d2463a9d5d1091e96448c06b805327d946de081846b236e03da9b8c14d275e03e422a8e09245611f47578a42a5eb01cc24a848f0c5a4bd409d80f3025200cc13282a0a5eb143496692f5006647ac636491f9e7602842ba804b0c723a8c2fe86770cfe247c1ac891f247202ac05480ad0096122c241814d2756502c8f9802d038e4dc463653aba7de01cc29f8495094a04dc31682a900660654636491fa47202ac054804b06d24694018832f038e247ca0591f3029a0f2c636491f8a1e0be68cf82f90662243456885d115990cc69d58a7685f303f45688a9b159a0cc455f92290ac6191417c891ea33f2b0456a8acf24824fa48f44f3b8142334c2ba804b0c7217b42f78ebd011e143474083571e7635ec21585eb0466467aa00c2a118d9467e255912b855231b279dd2eb00963af4047850d0b9e44ac05f80bd08560bc4051868902820514272919f067e3cec0e5865b23d6115470493c7a45618fc07e865f23f620143d0930b059229c2985d3ad0a2611e454f522b95a22b345278abf1552158c322825b0c6a4eb4307519fa5d6119479d512ba5d6012c75e808f0a1a17ac05d8233046a028c3448141028a0c3479dd3ef009601cc79d803325f646dc0ce4bf797422fdc536511195aa2b4c5678563278d3cee6df82a11d8704a425f4ebd815602b42f54cd38aea028402581e5015608bc04783f31d0217f434086b70c720794055822d017e02ec0f383eb19a5382656a8ad314a22b3c12d8d6d8c5e3af2669c04b011e14340168cd319ae47cc25f92cd18d9335e233940a99a7028c29f8467092a066a63acabf0a262ad2636d4311e7520b61b4832b1d191f1e13380328c47107422944658466071a216d1f101450f868519105055a44aa198c6930d3219141648c0885f320b43e1916709ea152421983cd185618cc40a40f1a616500460840a1811a0afc025833f00e601ec31c862301e20e9474f832d0a16492c1e180b9017e02f4211867108c20bc42718e730d1204ac09b80330bee080c0ec923b033618f425282a9222250d405041e19eae075488940a183c2197c40287390f121f8c70480a119ae334c2b185c50b7d028627a83e1014107866748c8319ce33645ab85630b8a13d431a8e8281e30afc31c80f103c239cc16ac2a90dcd07860f082d501e20afc285863905521b9c6b642cb82f213d419841e1857e080c6a5923b03b20b541ac850b01e2012c0468623010a0cfc03986390aea0be405f81e1045a114c232803301464bd43f682a90c5a1254888943505950be615f850b010a023417c85f519da114c05180bd083a0cda17cc2bf040617f417c867703d2066491d87ed08be0bb4153842d24551de61688b68885b1254a1a941885f307a419f8677033248ec0ec808d0fda117c91582cb8c7a0a9c17684952616502c8cf82cb0ef21d543e3940f286e0cc479d843305f2449a165cba918ea0b2a198c4330a9d0b56078804b011a0afc31c836900623b0c0ff8203097e07a4739822d014507fe12485f7038e044c34440f1894a0afc0ff8203049208e4025808d0c4618e41b48031038e17e42fb81131ce61a240a1850109d6012c0468369065e0cac012808500e603c4287842d275e0302078c33f023631b4198940701e2500c2c28823100a202c40682210e721cc43e18bfb0a92152c38082d5081603540be87210f92015c02981d697f72ff42e88bfa866331b448682c905f61d943b187a122ce50ea0ffc04b011a0cc405f81e9006207fa36cc6d9282a03f412d8afca82b096c7b8530b98222f746008c0f1e7318bc27a85c50cc132c6164869726160ad2198c4a5066131d666b8c75074e32c2198d23b03fa0764025808d0c46021415f833f0c720da48d2803106560cbc0f480bb045a028c73984530bfa19fc79c941f09ce502c095850f092a0cc412b94150db150ce07e882305a241365b385d116c91b66a198c0d15fa2ffc6048bdb0c6a413427a85c50db150ce2c2943310093dc67b88afaa82b076415cc25705723feca0a8eb519a2174466a42b985724dec27984f51d6a318215cc90d05920ae43aa875b0f4620bca1dc6970c0a191423c8ca2a8671ce415b541fa3e614fca1d8e8d054250cca0f5143a2861a44893543ba59a506279cc08d03b201ec79c84e7281604ac2878e1ca87310cc1f15437a2be2e22a07d15f16f13876a078e1d27d313cc27a8c629c3b4fa4a1b916519d232a46418b570b8a18cc70e5437900a203439c87890f8638242a483e187c210cc2e28c52a81f335c64c8c75168a1714319940ea7d34fa46748ca91906) (ReplayFast.packedGroup 6 0x23c00c804923e605325cac3851a290bbe0f3850f05f20b245ca82a905424b34149816d05de071a88ccc572231447630d86290c4e19fc275850d0572427606c909d04a90ae688c85fd01b6114c05f80bd05e2071c15c8c6ca233173c232911d017e02f41789118a23b173c2f5823522332e8491494050c6a20548b38293284143fe05085770ace40ac0ff85990c721884314861b218a143431390ff22070fe48209191093943fe7878073218a022c019850d19da05040a280f6a18b323c8cf9241236a4492834ca6d14e2374c537504d85920bf25b3d325149d16f628085851e76201428787392816138c1d2812b0b7a4b4482645bd8b0a20143f1916926ae2d9c2de8a52a0370edc1fc501994f2504c60690c518113d167a2911907164472798d0191e1907fe0508639057e07fc73986210aed07fe834856720560224046807303fe414c0198f0f1e0221dc44080071e12245479885c509e6406a855d197258600ca0ffc08d205641a41e185670c36189c04482bf0b3218e4855820303fe051c0a186290c4e01cc88191411e1243fa8a0c6290c4e450478390fea28318a4313890d0a1e39ac87f510380e63c3c87fc0f7006542ae0f4909d817602fc29f83850939414e2809052a0eb143c4865069814215da829c46f026e414c82fd37709cd414e280940b09c60efc09b9196a05702849804e1d826a138a6ffcbcb181a37fc6044dcd9ec2358a6b5cb1f161e4d9459c4cc3a5b2144c646c5d116692e4e31f92670b0902862cc80a08ef32ef46748c8320be3312330c6590f8e18b228ec2c90ef10ae614982a082e330b46298c4f18822c4427985c720a63152050c0a103d62064025833f00e618e42ba8171047203642fb808f04aa14341f6835f06ae02dc05d80bf0446089411381130d1205040a282b91af6143c84e82a1095636c428e8f3b21564cd41648ae9172627dc07d902a8a3b0a843308c55087614747994661a606197c40287a103462da215cc30d09ca0cfc30082b90cc20a845ddcf4b03a2436a330c33f057211f2300cc8f1c3a180430286611952115c6624661a2ca198440285c70f42329c1cd8cc2885b0b0c0ed8bba82e305c435b842d1d3e3d849254c89a1fa0754799442d814207ac40c81710d6e17f42838575009601cc31c842d1af610ac6448ebd0bd6023c05b8c8c9913141c05081eb103235ec215804b00e6079c1178023191132361198357213a5002644c031093e0da4043852b01812da6597839b167505c62ba80a103d605c474f832d07da48e405580ad270a32241508b6884bb13d412e4c8983d641d2191c2c9264a474415a4171814207ac0b882a106460d7c91c80ab16d3072c636432382e20a8417680a1067e32241918b9508fb11f4164890716d22ffc4718c0c88fb3cec287869119ae11f25cad0ff03da4422191c323177a32a46088b5719b233a4161863309e609649184323897e07ac150804b067e32341b4850d0646495409d812886474c0c32f88050c5e323c191866103ea2e52646d1b718d932260b882a117ef48ec636447d9742505a0b8c17100e6012c05081eb06be48e4053857506b2441405190688513096c91841bf88c2502a0b8c575014207ac40c804b067e01cc31c910300b60fac8db83690f8e14340b882c105020a248c782310c5a3bbc1788455017a05bc2f584e50bfa1a040a680f903d645040df91d5194a325c5fb8c8c837f208c23e8bed1912144c95141718146028488180730096016c0f591b70f8e0da42ba833f0c72196c6e6862d006611542478467092206fc70e817123aa4e246528c97165a323432285630b8e18d412d8d6aa3ab4ccc8b5d0110b8e322e0d18b52920f0b245f4417183d60cfc0399165100a203c3d087ad0ed22fb42e7931302e204ac81a8823120e4c945fd49078a26241c644cc8b0ba2322281ac691206a0b245fd5035a2d640d25f6d165100a1e848fd80fd23aa4a8c1cd82c917d94a8e9968b24a3ab144c81ac90705922f7a70ecc8f206a33a470e8ca8a06b18bc8b291d51009323e6479034a3ab1e8423c87770b8e329a8dbc03106ae071c0559238a207440c05081eb1032463c0259105011e0d5c2ba80730c7223fc905909ca31f19dc8f885fca2830c8c8889165224b068c5ab5111a7ce203a882c0ab01520bc2881c2b9014123fe43b8f0f1de6001c47f892912423c0427982c923f138762e390108573012c039829305720d5c3e3882d8346220215cc62b03d6012c19f807b247220b405480ad0a1e14fc28084e7025638747b890a305721b62851c1a31ff7076c5a94f7181fa24347b2c1a31ee13876287833f1c3a03cc21dc1db19d103ce0f592410c5e459440281a31ff64fa43bb40a18142012c07980d9011e0fb412a82250226088c11480bf017602dc1ab835f0a1a08e440c833f00e618e42ba85f70d1205047b28d7b213a143c6d89111087629e499a8a64a13b1f1c0ce80331b9b196c6e64f65870a0fb4286830d09ca012c19f8073213a00cc0ce82650542444421d8ad1157e2ad45fbc5131ec910ee11b858517ee203c1988691087542768db84be9e6b18bc79a40f3814203cc74f83ed247202b49255075a472029c025807320d31f1c3f64237846e03f279dc90d2865382698186608f8f09943e34ddb8bda10b434440f38142206479d85fd0d021adc0794cd39b7e))) (q (ReplayFast.packedGroup 6 0x52407c8cd90066067412b826504da0b0c5754cd9820612fa216cdad19b200cc095819d04ca0b0ca16842d14cd33666d684e325f600ca57fccd90ce22bfc0784cd999b203c60788245079633bc2cc80a118ea03ce8cf8cd70a1e03ca63ac90d178f143c66b4aff99b209145cf808b0c7216642f885f907fa100436a833b0aea2f1c57f81a314f52f1e82080791e0e31d45e38ddb8f8e2fea6d6c13727f135ae11181e497f7119c72e4bc79e760a842db9143178e15145fd916916c12f1e79890bd218642b42be8bc699b309141e58b9f0116263c186c5f907f90b4e34482d3029d03c612283cb19062e7c050867119de03c418684e481e309142cc80f119b20282677c33b077d0f2e05f83ca99b304ac15c850f19b2119ca058f431d19336623385bc8143315c0504cc58b0a203c3b486649983076c1584cbb873a0522657c0a9272532a688481f71fbd320e05d922498eb44148f24b9f8a160914283850d0a0213ac050c599218a3bbc16480a096cf2aac6f98ab6879702b412a424581161ae412285070795091604582450d72142c1e5498f86764a5a0f7d20b19de07bc37843cb8c720af41e54819824e05223d2c0ab017e114c2fe472382d647ca122c6b9057a022c31c824507971a24310857706631e0c0a7815300ea132c07692cf009a028c144c32d00650916286850109d6022c15e87850b321ae43918311058202864d883cb1362091499e883719aa2afc0508b42848b26c44c792290662091414487a481434c746398cd1195e076c12d80a08e47022c39182bd0f0a140428689b109d60f2e920883319520f2c66c47238e4620623d2cb2d163e2ce43d28b0e931f208c289936c923f006c0188f7a9033022c15e87850a1a26c42758599131e13ac280850d103226c448f883702564afc7e38fa70291263e34686cc923f26c440c8585106e201495f925d244d20664d883311032091459c82898512330240cc8190a260b44a08481985a22e7a3c2c24f04151ca62078dac879733a462a8c8326ca3312050c3a71975022e04586b9057a18e4050850b0d12188433885771d02012c87680a30796142c15e8305083e21cc39484cb28110f2e3cf8785011d024e0498328848b48a41988513250e181c322923119c5028604582bd0b32091428085070a1a051c1e5804b06d200c439480a08ef31ce468e40a19032028491c43cb8b3215dc2b285670e520f2c76147298d72093c101874f06250f2e1e184eb03ce0f2c18286270d721ca42fe80db08a6188c68980bf017a3a3417a4729887608d405e82f50e470a5c25f43cb8aba1ae418981b9097e26c414b83cb0e461de456a4723a48238221e5c9b107961b3419881a316a635ac596433195362ad45548c7506611b3655f81a316850f2e41b92bf244e0f2c7e3468da67a20da21ecffb149d0f2e9df9356848b166435c82bd05ee01cc31c86890c421e0c37385771d3e028c182841f0dbe4a3c346814d0782055c33c80e9079615040c087230e5248cc36681310fb621cc0f5808504060914694923b087921ce905913a8d1b3a7c051921b0996469404681e7227517b62da81de899700c4016867123e6486c05e93850145028606c8ebd07e9022e04580a10996142c03986390aee189c31085650ace12343448109021604142fb82a9263200ca266c5ed0be2376c3448f612709132e045850b014205144c74331a3922a2a0ffd3ef264a3c1a045c9b10116141c0ff80a10b3218e42bb855d0c4218a42b285671ce6079c0a08e7b20b23794198922927ba132c2668675102a1da48b382c90d2e2d9c322860f83462b32266d3dd13622f6c5fa8bcb15fa30245f4834504b6191422b860e89970f0c35b850f12fa17bc2fc8d9b09560aa46ff82a927ba48a44d882c90cea20543b4875b22ce2d9c88084cd0d1a096c68e87532146132c55a44cda40621cc6264331a20617bc2fc8d9b0662208c07e823705923d92198c9b109560aa4266891f23f63d94198491f8d223224439911303da29a2266c585100a18fc16491fb21564444266825b123d133639c87f9099a0aca888cab30ba22ac2881cd7b0a1e12ac79d882305520b047374de5888e37948c88d7aa0b3440c6bd919107f24162881c44720b3416487fd12515a941669209059106626c631a89b0a15744442c24e7b8c4e141c73d502b8462071a21dc2350bd50ae636c82f8811702842cc81ff11fe0ae481580730aee159c045843a91ff23fc9f7443b8876186c3138501128a1404287937709ce0be409590ab0db31b647b881db181942ae48690a3064510ee30d862700e63c3c21d808b811600cc84ec1370c52189c25f810301ed10ee280843b077e108c4a2443ba33e140427084e70a1e04ac079924119b22d5c21d93e9284904ce099814c887710ec56a4cc399862d0a744c6471d110bbe1618bbc857307fc2cc90ff05723bbc28682ee9ddf315ca018d1503460be268ac1a3172b4cec53842b9a1fe02842bb8567205607fc2cc911d05720bbe31c80a10aee188404585672056166403982ef19da05040a286290c4e03dc85542ef8c36189c88142b9814216640ff902b0aee186c313909d18ae02842cc81ff205615dc2b390ff223a18a488c82ef0bea0ae2177c5fd0d020bbc882808f00923454777814c85df450431482ef1729345605580bb1a29450605680bd1a2b) (q (ReplayFast.packedGroup 6 0x3ad40ffc1ed05f502863a681a315e213dc577408181423c3c0408b9f01160c340ff83ff00f20cec7948461091a0d8408285fe83ff43fc92081ff0c5e2a742168ac083ff18bc0ff883309ea1332186c0a101020cfc1af830d224a0c340ff847d099b45145a2447d8c5e1734216c4f510650c3656a8a9d15822a348b2843310161dec1c98065270d07fe0d18b20814316640408b9f048a022c050835f07fe01e419d8f2908c212341b0810502120aa42ff805b061a31b2050c081048a2e7c05081ff051211f42668461091a03e416480f10eca1d8c8ed916725e22d3c5a99009240507fe0508081048a2e7c2c2880322ce10b48838461091a041408585bd03fe06fc287888c83ff1614407876903fe1a322dec8e1173e02840408245085a1184246810b020a441c3388585101e1da40ff86d906763d0c9bb80330b7a159c66946d988c206fc273850f02561b62470cb9f01420204122842d08c212340858105220e1614407876903fe08dc28781bf0d1b0cec2ffd05b006510b621688e30c5e46243a6442d8d1a2e5411b40a1810209145cf808b01420a2423e84cd0592118421681bf09ce143c09580f10eca1d8c39c91670566181c34b442d8aea441c1b283590c72492c1e5842c899b48a48df82c901e21d943b1877722ce17fc31a869519861a5a050c081067e091426688e1037e143c486858510161dec7b880a091c32384471868c91ff07b468e48e3859242aa346c62f046e0b248fd91110a2649d434648e18b0a202c3bd862f231202843a6c8370c0317342e38bd8899b09140408b9f0116492c1e58f610d02122c0a9442d9e120b24252842d05520bb4654447d857229e2191c10b02a503ce0ec8d1c814329ac5348a7108660e4c03284a51391020604090ff014202047848b9f0116166407983ff06763ca403c85770c36159c84e8033097e041c65d8944851329e45668ad1059219142b185d10d2a20a441787d10ed23de42c040f38b32028404082451e1218e419f857506c60d5c07982890d9a0c8c27981a316590c8e15c89b1064618348b58907194a47e49c4432383462d4c16492308513226453c8acd15a20b2432285d10d2a20a43a6842d234e2992079c33f014202044d88b9f011603cc1fe842f05121b34191851309da15243e287c30f42415c1cd8ca48647068c59c42b983462bf2144caa9156a115c91540f3867e02041228b9f01160e944c79019017e02f41e58f6105e21a040a7812b05120b247ec83228143020405090fe81e30b2499240a181e202041228599173e0284079862708fa15da079c0f3245226c417c8815252a502c273850f02560ae48518e9688fb0914040859901e202845cf86390aea19c491489b105f2205494a846719ae49542878495025618b415c825710310be617c8c9709ea318217cc4f309ee31ca079cbc705f103c619d83c3173e4ddc2cc80f1011609145cf8cef084a10641e585fd0d0215d4079815287c304ac949439591c243f2144caa91b962ad2079c577009a03ca0ffcf07059207fa0b8c079051103ce7bf8f7a810309145cf808b0c7216648b288ff100a202c40691db0f421eb43bd87c301e602041ca867107c20ffc1fe833f06ae0d8c2ba842f19da11f40b8839324b24954216813d0542068c7fb812913d511f65558ac109e64dd466b442d8ce2376a1f0c24522ca20148ed80810fc616641d2842d01162e7c39c87a10f5a03cc1ca81a3155629ec978825b01f603e44e98cbb1286264c0958a6705860aca1cacb9f01160e541ff833f0c0233121cacb9f01160e9419d8f29067e2da4300812b16cd02064719075072a335c1ca8599173e0204078c5770c362512040c0f3072a1664820833b173e23ac33888e3048a23fc078808b0c720d8c1f285750102376c17682a1059232a2040c0810d0217f42e78ba0810319c41e384cd1bb608dc17682a122860b2411b9165101e1da417e91fb05f63f7c891815d042a00fc02c8080872b238c07982450b322e7c0458c7507fe0ff419f839517da0f84095847d21552fb68b2880322ce20143d0823717da2ac4888912897db0e6c2898aa087c34594402873907c234548b288050f5a1e845f6903521550f868b288050e720f8468ac60d10330b24159447d858211f432d84bf1d1a18ac40c828e98eb03cc0788b9f01160cec94b80bd1ec21a040a78affa3e603b40f148e381e609142cc8b9f01162bfc4718cd70a1e31d2471c2450b3231d428788e298eb03f47b2823691c71664820808b048a2e7c0798aff22ca2014233894302563a3439c8c7503462bec5788af511c62b5a63ad2d114a52bfe8b288050f42166457f83a507fe0cfc63a8d15034608da63acaf107362bca439c41f10e6028a57fcde1034641a2079c2450b32028457f8c7501e5336653684f314e131d657f8245014231d4122859915fe2e7c050925502562f1c15c4aff848a02840788b9f01160cec6778f610d024ddc57f8dad0aee159c8cb8153020e12fa57fcaff06d12da65b4929325e13316555839b156d2bfe0268152873b02940588254861b029c05b825481e316640788b9f01160e74186442d96a22d54528856303b639021cec24507960cec9c2929700f223fc57f80f11ad608e45cf808b0c7217e48b284010daa2014407857523b61ce43b482fb198a0e746ed85b6873b4a5c03c842d073a) (ReplayFast.packedGroup 6 0x15dc42c4329a6720ca480381211ff90ca608f812320a10bce279883c814f029c326865b0cae194c78489af09422342053c0a70042005432e82f306522124783865b09420a8c9aa4329814e0bcc2578f0685e7125445d800705e60ca447288db095e257a472c8510a2639f2194c65b0c7a22ec32f880f0ed21974053805b023605e417f82a31e1a074c85642f38a0218f445d82f30cbe201439c84950a1e1874271812b065205e447282c325dd2396003865b11be12bc4234329892a22ec1798007065213cc47d865b11ca128446f48fb892a22ec179832909e6001c7818653126612844b548db8ca63482194c63d1176197c407876905fe20343e1854f01ae014417e821302d2102430e850f100a1ce438084e1000e02e40128329078e0efa179c65d014e196c44082f30ca6235a44ec25f22790bce44e88bb016e02d434582cd05e612bc42182a302f242e224ac0a70cb6194c24a88db1022244224ac65b092a194c69a82c3059223ea69ac007104634862578932892b196c0538d21000e1974010801505464004086849509424cba24ac4952181348669080a71092208c166865b108d348632e80a70cb60a8c69090011cf9348632980f90c7a197c40291db25e2235a667c73925dd229602d88a49383076c2df495d84be09da4a8c12b25a1231628591ae814f2314053864d09423c22053c8c50cae001c05384a11251029e32d88c512a2001c31e84a111be09644ae80a71daa03e496940a7918a19343298ef3000e128449988bb0c221e0c05c80a708a6245427a921f10e20aec35c89950d12173c27e80fd12bf144c48e495d8ca61284326861112ba009400a808106d5257619f80070f060d7c28489270202172c805887092a3128444048f789e6395a462c6530cae196c32688c5135e234646889650042005478484af10c6043407d88f7138202dc05a805d00b60bd497882d10e7e403c81991670afa480a462c6530cae196c32680b7016a016c4a8889d11ae231444084af05ea0b44152895e92a322ec32d800712a2237c47284af09e640bc42349518c7a22ec32f8805000e193477986530cae196c12c895d057a34844a88ccf095e246404084572762249a667c8050f42333c4b5936f10cd254631e865f100a476c0038951123a12bc42880fb25e1348615e86110f061404718495d8cbe20148ed800712ba24a42578ed110b53456329805d08ce14cc24e4cd380b6186e314861b052133168ed825b0ea61ddc2758ed293173c842be8f4e9243097c16182769177001c49085a5131606a445d4cc38fc632ee60881d9040532a611c81cf268909c61388576800b101c0024c75823a3cda394c50f0e5131ce04689a298bb170c9f54c118b864ea24dfc66f249d03262e189be8107032404148f3818e23ca42ac6ab10a9091627d824497eb14046d64bf18c6a3c625f6c05524ad05860ab8160973f103c6f547f580da1fd23bac0550ee92e561c7803b00cd2da60908005071a466c3ee801100062fc21bac06d06e92d9e31890b695ab093412380c094e3141c5388acf8d5e14a42ad4a9d89e21dba47cc6af09f623e242ac64b0d4208d442a4a718bde2002353cd7508a2241a2f9c5f30d4d274e297855a9393179c712498f876a138248fc52d1b11241e17282e3018123e6291855a91c3144c8e74833810a34d23d7c04b009a05221ffc07300f20ffa3b1c07500f2139a3a6c62b1cdd1b6695e91ba814302845e884f717bd1a3627784f712790cc628083308bff13bc82545bd816234822b3c123023a3b92261c5010acd06de40281b7257d0f0e0b782f08663502c273853102da0302045c41908a5020604082bf01160cc41e1835f09850f0e2cc8081057e022c1e184c287c348d471d43c381020afc198808b0a160d6431c8ed90412082c344923b0ce20f0c08943318116020419883e08acf4964829803285df0bbc60843318a1a0afc31c820b098617dc1988688899b159c48f43e18116020415f83e10987082410585770492159c0f443e181020afc04583e100620ae21f0c081057e022c1f0442d964a0e6c59843e186d2006c15cc209041609240f442898f5e23e2122c521128508de8328b2309e22c4a050c4ef09e22f3a040c59901021adc5cf824501160284223918d1f4237742908d7a8143020405092410d6e09147ee90ff1b6208dc31781a327e220ca11bc62f153a2b3c55b864127c9028612280810d6e3f740509229051236c411b82c903462ce45a78b1f16a60e9c87b4237981a2bf46048bdb17ea076c31a85d1074e13c474740a1848a020435b8fdd0142022c11b8db111c618bc300883703462bcc2788aee846f161440287390c7e18bc11b850f037e0f843178a7514de29dc53585c50985028604086b7048a02847ee8db083df107c0f785b281430284122808b099a0ae421644cd936213344718601106e068c8328af0899b18fc32f88050e7226c426683e1859247ec1f08fc720064fca266ca6d14d20d1453540a1848a028414482b993624f7491482b90cea0cee3b480f081430204122808b0d6e3f746d880a0861b096c40c40a18c7e18bc0508fc7106e4fcc8328c5d09862c8a050c63f0cbe203c3b4862f06760c34050433b8c7e197c40287a10e720cec1f0ceaf04b60f8440c447d888e462a216caa915360d14545433b94da0e6c537430d8592)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3c1c685df0c6e18e42d4863b03a21cbc2c9822b1cf2395413783670552049c1e38da91af224446f4472f8c6e380415482a1024e09bc6b28d911b9237522efcd4d0b2607446a141338c6e04ca202c1eb0ea10dee2fc8d5486df18dc1548d4882670aa47284111809618e431d832d1f4d040e1e48404813f1a1412888f11bae01cc10440278c6e093c04f802702060aa2013c72f004e03346ef40278042009c09988f10806027c6ce80ed1b86057c036872f01c200b434186850492093c6ef81210222053c0fe8e2105e20bac2f3826f1cce086c5f6431d8242377a099c0bd013e36740768dc302be1cbc02980e1005e006401686830c2a0924088816f1cc6138c09941c582be2082099cdc300da1a0c31c86850c76053c0fe808d1c420dbc1de81891ca2396418e84cf201104463088617051e07140e88e00813f008401386830d0a0944124809f0266030204fc37b0e5e093c31b8111055218e42fc8e5f01a203840178019005a18ec124809e86f71cbc127863702220aa43c881231bbd044608886850d0604ca088c0e10c721cbc1248021004e23c43ca8d27023600bc00c802d0c7635bc04fce0f06da100c31c8637047217c42d48e17013e1b6c6c281d1172a0e3470385931cf1027e31b86390b52100c924877f03a20dec1c185790c261844831826f0222027c0b381650bbe208c74a838d20293a5631c86371d23311c0d48b0e86f715e47428e1b06f6164c7484e178af23f7c2c981d11b21383e3978039080603840178019005a18e431d824904720e1c1cf80670db61b8c924879908720f1c1b785f10b42071c7078db51b5236442be8fde9c1f07447038eff0792385c2118e0e9adf1cbc01c80e10492008401388f10f2a349c08d802f003200b46d78d6f0db64924782839f1d163bfc74e84230b423a540e38071064248847094f058806014c31c86370c760db473f85f10b523a842bc837b1d16108421385931d2a3a747098167043e48426b7c72f005e006431c86370c7636140e883871c260db42d485931cfe0e2c7454d2781a203346f747958042009c308861503ba06ec24e47918c6e0aa46b7472f8e5e17e4695472f849e006482988f319fa09bc31c811b01c200bc31b863b1a0a1e441c3836d0b5217c40ac81111a3e15e4699870b07121cbc69185931a12087c0c381bc8f23093c3ca879091e718dc1508d168f2b040c82947919a0a035431c824f04a200640178021004e18ec12487950be234cc20588f30f2210e41e3836f1a3e0f2469384231ec923ce6998cf9005e185c30a81eb250a4a244798cf303fa343410d818903be16d4693919109ba03da3cacd0501aa414c08d8d2f0fae15143ca87271e09415e91d8208a0a718dc1548d169ee3012c7b85051865a0db2825c01106f140d65708a5d035a2e8a819d2f1160d406600d803106d9403e2e29264931b170c2e5889492e3458c8dc915e915722e445584ed22c222f24aad161127e26342768974927f14241af83fe8a3f141c28f493d92aa24fc276893c92ab13c427a8970915722e427888aa927301cc03b8d3c8d1b1a344aa84f11271402e10c8bec9e5f18c479750098e3604c2057c0b1015e007c1755007857e0ae2134c031005e09a2801c50b057a26fa6a5c2090416352c6eb451f8cde147a7fec08d049e1ae4917918095ab0afc04681350416091c56a83b509c206ec1fe49858a6626127fdc5930b513fde1a580c89feb2cb41a58b1e9fbf36646d48da501a20dea7eec07700e6472c00f4d999b5e17e46cc4fd9967a06945234fb18352068c55c47df8dae1f7a22ec6390c7632440d48b2480270c7c22e80129f4f0fb41b74fa18abe49b27bfc0d117293dee2e190669ef314ec6c44f718c7218ec40b4f65818205b46054f6393d206b45174f618b920f8a7a7c6371e7728cc07d8b4e99cb1a0c3428ce49e6f196414a4f31893a12849754f2d84b6076c15b4f198c924e824c4c2c322be0bec0ec89889e1f18ec15f91c49d373a6c71b42878c5a165c8f582869a07006c681428784620a1c0e24eef8ca614f43524ee5868a13dc2e48f6292bb06d44ae4edf80a63b7a067c0cf1dc919ae33d820310e50c1e33583069dcb034c06b8f169dbf015402c8eea9dab057c0ab8ede9d9718ec33884fd0d1126ae28989aa9d0f038c0ac8e86903f13bc22b8561069606341d3881e9d8745c43f84ebd85a2097c1584da3888e368a605c6850d0605325b2cc0b05a22d92747c15b01aa1bea117c22f03d139f632481b5124139ee8af82c325c139ce35889070d4939a60d181a51691397672e8ae30346297a72ec1a9034a28ea496c5b512590a160e581c7050a47aa720c0e9026138c615e814e9c4b00d40334e098832490a6ffc3a509c1379600c8de491f7097c159456791f6159c7654deb80de01b47d84de5805e0daa01fc03f00fd08ae0c9822b038909ee02a805704f5378611981ca9bbb13f42a64ddb8c6a3cb2202c40508711a4e32085d10d25371e92286969b5b19c49c04d3588460ef23ddc519026248cc3dd482b8f7e20aa65dc7c11975348615d824f279d335e2998cd6999f33742e48c7e863b0c7402386c8935f47ac0e4496b82ce3c4a206c40d06420de24afc167023124464448dc7055523ee09181211fe9239614b92fc91b7333c3b244d989fa1362468c2e1054921261608e68892b) (q (ReplayFast.packedGroup 6 0x15f47c485b704de3e0c825895e801f01bc10d841500b21dfc6a0400d80b21dfc37d91d30379002e10d85ec80033a9c000838707e23e643bf870d1f2a00347c480bd071e3e4c6bf84930af2162c7cd8f9d1f060ccc3ba821f00160dd47c8816b1f0900061f88f99000210247cd870d09263e52000c0011d4d000e10e800a80033e1c1f88f990efe00347c4800300da00040048f8502d63e0c7c881210aae36ca001c0031f3a00347c481d3001d000e1f88f990efe00347c4805702aa1dd410f927d254a019c001915d1f051dfe06a8f868e1b1c347c1472d87123512386c3f11f323e1c20380d516d23a9a1f8c70d1d4d0cce2098f95082e103c7ce8f9706660fc2386c00d1f12074c4104405833607a205dc593038d003600687751d4d003605d800d03963e0c7c78281080900367c1858d1f3a164c7ca84151d4e00347c7870d0b3e0a82386cea71f1e07547c68305080b10147c3400d9f2a3e742bc815504de045c38691d306fa0dfc031800d00222fb4110821b0e5a3e423bac9111f0d101675380cd1f22055405d8053080a09bc11581cb1f16164c2c681d51f2a3e747c6841504324a946c2838d0ff5101675380cd1f2202ec69c8d3703aa3e342f88f9d04421dd47ca8593038e48ec7c5840500de3e6c20b88be8eeb055411084150eea22fc037800d1f160dfc2bc923a8e5b1dfc7c541bd8af24872007c5f11f19002e0b2805504e6002c93e9253255e003c0de400b8012002c3964b65837a484c3fb4b61a4124c420cbc195032e34e469b8490922304847c148f382ba3e1a410c5f91f191fee2fc8f988427056c10987c8843301bc10c927c8f2b17c47ce47919f2205947c1473b84361cea19cc2230c5621847c486270c3a0ce405e84250842108c7ce8f950b2e3e6c6c4857d05e23e44348829509350ce619c8467252d1dfe115873785023e3a1f2c3e51c111cce73a92ee87330e641f8472f857e02140a945df8d5a03044e485d31b1114d622f8f308a3b0b24602449b96ca0b0c5db449985922d92248c497092218b2202c499093647aa177c51d05dd0aae8b18bb084a30b445b042498a6a077a0fec7c71cdd077e2808e1c83271ab4777409f8a1a0fe2013c0271a0a01f6013824f00fa09bc479407d804e093c0f5807d00b617e482988f31a5633f408d80d502b2064c0948cf9050237240718d1b19e607f4686836f055a100c2048d01013e05b46974193849e009c829811b19fa17e469588f300fa016c30886170d0a09441248127051e077c2c99057038e064c0188403095e0e120efc6110c2e093c01388f320a6049c147811b19fa17e4695807d00b609446918407032601f434288610411064e0ac80d500e607f409d8d0d1a0201bc074873717da496c10d87251a6605fc69485451a5d01f6013807d1a1104462cb85a880fb01f40138637049e07ac08882a919fa33cc6e4812719f101f603e8111804e184430b824f052223ca03ec07d03fa17c415585f9004e18dc12782a9023633f46868d2b00de035420588be80fb17c469980278c6e093c03e81fd03260a841378027050204442fc85f103a2077a155c217043e38d20efc0cd00a637e46c881df1c26386c037815923364f2a0efcd9105561fec6b2813b1b7504460c9824f0c6e0a84013828103a23752013c1930c6e093c15480271b1a049c6b080e31bc6059420282a104de046c2fc85f11bde349c6fa840b06dd009e202806f032618dc12782a9023601f401c8053047203340138da102b608642f88d991b6a102c93e92a500ce2e541c3838d1b4a3dc46d44027819a10140c4824f0c6e064c1548127023601f40f58159004e35cc10c806f00a617e42f88d811b0e102c6a7927d250a4a940ef8b950b6a35dc0888d7c804f05640668405031201bc30b8611049e18dc0c982a105520a5402d826f023601f4039803900a6009c31c80e305561c148cd86c10dc20c6403383870b5217e42f881c10b2600cc02585df1ce23a84745841506dd177e5ca838d1cf1101630b8611049e18dc0c982a105520a54093826f023601f40fe80390c7236546b48dd9055603348cd86e100ce0e1c2d485f90b2638bc1c68e2886df01bc805419380fa064c2a084050236377c2fc80cd1cbe36740ac808d02fe4a9c1b744058c76009c03e9399049e377c3c88c0b03261504341867d0bf2156c0b68d9d02b210140038527013d101609180cd19fe36120c9c07d004e18ec1278ddf03264e643c88405249231d46ce440580721b6c06686370c7612fc1c3806706f704846ce41939bbe033403e81fd1c420624029811b03a238042fc85f100b6397c733840b06f61b6c6c28b95070e0e340c98e5086f7086c03781eb0e661f240ef815502ba16d404f8e63084639621b7c6390c7636145ca838706ce39420c9cf711ca901f601c824f03260dec068807d00ce1b6c92484051a9218dc150826f1a760dbc69f4405832601f4202436f82b2045a03ec37b01a2064c34280390c6e093c0f5811b05520dbc03e86e924f2074470085f120ae164c73385791caa102c1be437b8c6e093c1bd811b055217e472f437b832607ac3a8837a83271a1410480270d0618e431b863b070e17e42d485df1aaa0744709805b0b26064c1158e8b04de0e2c73f8367078e0ff40b8804d1b0236bc4888dee8bbf18dc31c83870b521a14104824f03d6) (ReplayFast.packedGroup 6 0x279c3538b1d1a02129c69d8b0c896b19b43cf417382e62bec69c850316a61a9c25a8b1c9a77168c2cf8b471a6e2d3269cc17315f6140c5a992ff02e62bec2818b530d4e2c742538b0d1a6e34be2d18b4682e705cc6974d378c62157c2e49195124534be5a68d2f16a62d342d186a7163a129c5868b470c62157c2e489230f6e1dcc25ac4f7096a2caa697cb550d4e2c742538b0d0cba161440280810f9e2d1c686c55f124505ce2bc81731a1934b66d68b3682e72d5416488c9119a18fc41191fb0cbe105c4078769251a19940bb8173042a4ac2693c2c9251934362cf8b528d4f32b467f45038a0634345aa45038d4e32b42538cff163a2c343af8b4d0c82140c27d8b2b166e0d149a846a7995a232c4678d7b08861a9a686c58510161dec345865d094e2c3465682bd010246b45a38cff085e2c741a38ee507262cac03083389a0313d427b8b41096e2caa19cc63b0671201e11c824f100d33fe35b85051c5532fe7728081168d32b6656844d088e2c742548b530a4214a459b8b5509e218fc0409153168d32b6293852b09522d4c35b8cbf195a203c3b485fd0472232c46791b315f614a43328b54997f173c2548b530a1e14a407e8b54900f201c57d4cad8b0a14a45aa41bd85761ae40de410182020cfc8f08805198a200a605c5c30b9629da5f6c6310c6630925dbc56b03d12e6e1178204972b16940404b6989161e425b0c06f256d0cd61348334951319c499349bb8b862a22147c64f05321afc170859f051e0a2c132846492f742b482a81211e4125de11881cc9223097c3fc48f385924e342c28823101e150c3b4904c90bb46cc40dc6b900390f0e88f81cf21f101d621582350d3e23cc0b789110786206c42e8075236617bc06f495f89ea466240dc23502de1a7c47983c3057a054c17a881b00b6185c88d8297284d0f0e11a869f078524b62038b68922338c417848f38a02141c2aa485d8d3e05bc11a8d2900ea0bc471892470a024a82410c5c320f910c6218851521911fee483819313911f7e2c68de08433108c10c47979ed20f3c7b3479591ce41ea3c8c04d1dc60db23bfcb090eeb2c041a58b028ee30134696473b852e0c4239bc9bb0d491c3616182d117990f4e1e483d30ff91bee0a78049029916464ae87df1e3115f62dd926f0561155e2e485c519bd154615d8eca8a4b194c9de44398a4a077a1f8c16f0e550ec635b916e86731adc42e43278b92170c63443218c6a460a187cb3306170694522428583b20ac2139c209166208243208cad03521664655420984e60824400427f857e0532104c20904e718fc3208cbf0b3218fc12acb3b035232e2104c5e10411087e20083fd04330cb494b42098c8232b43208643173614a46ba82e912ee25ec31e8e2683f714f474641dd8d7649420dec24f061d06e6230863f091a0cfc863419781021404329854d0a661ab44c286a5026a264c2f482ea832b076c75e418fa5a20b440958e6d104506161aa82c482ab18cc83c412da6d60952081c3ed2409007615e8312801b0fa4751801d1eb9002e0258170800300040068f8c8003040c00580ab000207743ca41038206063c7c487371f06002c06180ab1d4e072c0ea8f8d01ba164c7cc8f8716d23e52081cea7020600347c6812d1f223a9c01c800b1f063e1c09080dd1f32059406180530e6a08ac0ca8f8b04324a940aa412d80163a9c0c78f89025a3e6406e81d51f1904b6005842f01be087c753400b801600360ea8ea680173e34005818f032e3e22005c5f9001a3a9c000800b1f1601dc9cb810383a23e22005cf95030a3e6400581031f1206e47c141039f2a06147538f9902063e5c9af8771256a0034000857d272e3e7403a821b07623e1409683268017040c7cb8f951d4e3e641c6800d0002002c7c48225226a15f49cb85a1125a3e72005c1851d4e4d7c3b892850316085c19385f11f3a1e440058227261d06e62038ea70efe014c7c783051f221e441398219255e1542081c00d000201e49cb8284801b3e540c28ea71a7234dc20181fb0d0e06f413f85f10bf23e747cc818f1f1206e482b82090b2216842cc81031f2e108c7cd800d1f160ce42ab862c82073a9c1c6877f26be49e43c9810308723e4c1e3850b06cd09fe12781bc841308ac104421f84fe3e1a0dec1850be23e7475385f91f320e343bf83cb0806014c10f8f891f1e0c147c38f91037a056c11589111f1636149528218843f3a9c1c68403043e3e3c1828f871f22056c1938f9708463e6c3eb869126c61e5a0fdcf951a7234dc0fd830b079507ee0f5818508063a9c69c8d370be217e47ce8f990bee1a240fd8f8b0312003439d8f9b0b6a0fc2185c30b1f1d06160c282859f12063e0e88ea6830b1fec2bc923b1f1600042f88f9d0436089489a81971f2a3a9c201877f001a3e6c2118f9706423a9c01c8225038e06140298d391a6e3e0c7c7818f050a03d47c24197844a065a2f6d1eb038d065e0cb80ba84ff3e3c0dec26f050209fc7c181bd1f2115f6119858d22690e6619583988aaf09fc7c7451984ce36aa1f8c4231f2d0cce94b83bf09fe138a10ec02d03d10776205841508223e647ca8f9700f207720dec165024200e45b081558efe34e469b8067071a3e540dc849080af102c110927c801f130428c400d91e60e343bf841500b2086c03783c50df6466c8e9800d001e))) (q (ReplayFast.packedGroup 6 0x105c208915a9b230afc1054d8985d63b0417a4d8780d601c47db4d8580da48f26c0c4f706963d82473c31b00b2105493d446f8ce218b423788e69afb141c13f48e788da00ca3cac8e70f2a3eac1ed908286df05941b74d7b8b9250926bcc12102463fc26b9cd7302ae057c8224d739eea40f26b7ced51dea056476e4d578c76355a6b4c1a5276535960b6842323ea00bc9c24d55a78a2b1c2e38cdc9a9f143c8bc4d498256236a6a1c1d9056935063188f7a843f1a1c10f4d3b81f61ea269cc65306562cdc1c24d2f8c0e4cc2683c641166921263e2876502f221248e64b6181a62d8267dc51312192126424854a91b7236c17e45118586097c8b18cfb24c62014407811d02ba038c63a87390ed2496c8af88fb05f61c94037820f258a034c675851102fd33de039820485e308d41784bfb85fa4c242c241fd8cba0a82058c0b10f8e07f2511d155144507f632d923703f91ea63d4907e97cb0b0c47d4b55a11e422c0e98ef896a732442e18c94969b2f942e88be6968f33dc1864b418a1e208a30fc61f0c2e18943158404966f14ec8f6451582ae1452353c5c90d4d031e0ac9310807f031c01f4833857a20ca2a8c6b90aa11cb6203872c8413150410441efa45e07ba062c0c51c490ea612783a89657194c7bc4b1d80d637aa586c4f122d90cc6233833095f7170c6834ae789e63f823a1c6330e852936171938e93cf13fc80d495f8ce22fea3c2c2bb0f09232e2a093ac9193170c78d480789de4d923dcc265237915663dc8f128a2b031c0bf43d380960cb41f6836a872705ac8c242458c3a15620b4c1690d224d9a0ebd359227106be085810507ed065e11881ca82f713d41a58e9a82eb18bc22b81738f0217fc3d983d309a101f64658b5302e60b0403e81d7048905ce0ba8b550ca61ab403e88cb16a605cc5a0872b0d4a2d3428785330c822cdc2768e5682eb075c57d82c903ae2bec4658b53251a01f64658b5303ae01f41c9807d16aa232c5a98585100a1ce40d781731682279c59584f3032e2d1c0eb8afb02ea05ec46485150a262cdc233850109c62d9c09582c910323a5c8fd826104362d8203ec07d100e2c340b98b4113ce2cac2798197168e232c5a98ae7067e0d2c58e84450af6257c526407d8d5a19bc0cb8b470b92172c58e807d14992b9e27988ce900f05cc5a089e7165613cc0cb8b4711962d4c5738d2f163a17244034ae7832e2d1c4f38b2b0692232c5a98173168229342e58ae69a5f1ab4337807d857e02348c0807d04152b9e2798ad5a68648fa4f3c1d715f605cc5a08179273d246e317843189ea17243bb419795aa1eb43d081d715f605cc5a0817913ce232c21884a5165616645a6891b101a203c3e1876915ce1ab432985a5161a065c59b845707364a6c19f834501f22c744c88a4d197e143c3528d2d85824c9265fc54909a210bc1d2809e95cf232c5ca4ad5900a246c2cc8b4c9237232c8f08b52919f36f48b248cb8d66232c2d38b0c9197232c58e8173168213d469d48cb95ce169c58685a3168e143431b8173168213cc1a488cb0b96293415f808d230236b43378b3716aa0e6c14485130f420e943e289ad07f9232e2d18b470b4e2c341a48173168213cc318877320221edc3048572906f19244ae41d7906e143c15e86b903ae05cc5a088cb119e246c5a98cbf16aa144c59b867108ce1404271883b168e34b45268d2f0b922b5458e4d2f83ae4e32696c83b168e4f245aa4cbf92362d4c41b850f057a075c46588cf1a7232fc3af8d42923720dc15e88cb119e246c69c8d2f1499246e0b98b4116aa144c69648379236293441b8b531a5f06946974ae789462caa41bc91b149a0af40eb862f1a8235245a385cb16ce201441b923f23c22d543218b4d15ce35362f086be9a9319740408cbf0b32350e8f48b4c9a83246c52681d712bf16842d28b4d168e19044af491b919e232c69c81d712362d4c31b85a7161a3ff469d8b1c9237246c69fc2c11a4134e615e86531ef234844198906997f29347e385cb0a1a26fc5a3495f8b9648fa48dc82316a9233629b8d88900f246c749473b810a037a0d7c50f16aa18fc0d74731857a1ae47654697857e3a922a3c2bd0e7510c60b98b4109e6477a0ebc6b9057a05cc5a084f309da2cac7658b36835f2d540d781d716a6168c5a384310582151c34b82c915f51a5e14c81bd034a29322a3cb5505a22b9a218cb55035e2d340eb8b530b462d1c2af85a7161a1acc31b8697104e1f3c0d28923149a2c7421883af230110c6359863702de0afc046850d05a5075e5aa8dc503ae2c342d28b47072606946908a4c87272d544868afa83af0e1c32e80810b5106be0b98b411192233446588cf0af216842cf8599161a2d4c5a380fd0b0a173c405880d0e621dec3e1895f163a10c42798b2b094a279c03281d7035e32fc19f81a5072629342a3880706e110c62c2880d0f86208c07e8221219210c42a592bb1d1d075e0eb8239034a29341b8c2bf06e134060e0819c997f117c1b08efd020a124c1fb8ebe89a7115c94d84d3195b03e49b946a789ee410a281c4f726fd09169468afa82e705cc24f8b2a82e705cc2548b5282e71a9c58e84a7161a0d1465681730ebe2d3446588cf0c82194c32f88050f420e6c59b8245026a389a0b9c6a7163a129c5868b5502e6279c2818b53096e32fc595450382e6) (q (ReplayFast.packedGroup 6 0x6a458142d98ac60b62192c3cd064a305a1e6c17517da0abc6108c25185211ec5df83a70b9213c42588a05079a14a461181790ee620546f688090f821eac1568b0c88f7167c61343cd879a3fca16cc25f0c921f4c6c587e527050abe0ba8bed055e11ec16c8c3288f70d2c2e484f706363e842cf8c4a855f30bc22b82af0ebe143c8bc8c44855f30bc22b84f7188631142b182af1a9e3fca157c3a70b8a3f920bacbed02ea0abc609445b8ac21f4c3aa83290b6a3474580445984b62c02194c7d30fca30440ec81db075229f2157c007182a13bc60b8917183a16a43af872b058205bc60d85c3102a4a5491f86070c860ac49188b6b03b229f41738b2b057e23c410380c082eb2fb40ba8c2f18424f5427b8f7b186505d65f684f1065217240ba8c2918560e9c3c087b321ae309c3af850f09a2181491f4175855e1d7c28785c9103e1d7c28784f118a205d49ef8c3c855f2fb435682ae879b173c79742af88ae0d2c2e484f108b20e9c2b0881f01920f3428787cd0f6e173c35087ab0ec218f49a485bf055e1d7222ccfa118950f361d38db2865313c45f68c25188e115c62285c5074e403c8bc850f0ebe310c3208563146e37b2192c1a916010c6e1a583a7103e4e446d942d9869613dc7bd42d78d4e3a4a167c2bb062d091661593d9188d02e60d68a82816f148c8ab40b58a663c42053c2e1064901763cb8eb6800f4d04003405b871643ba012c31b0699008e2e48a9c80431aec00ac2bd062d001e0118f09004a008c02d80070236008400a82a5021a251a02dc02300b620b49f7405b816e1e0c028c6b91e1d001e012802300a202dc44080070d6218ec05b87831189001e0038023035202044934051800e046c43b84bf00a235d449988810c7e015e07d902280a3001c05b82c105c224cc31f88230a1e21a448e8ecf11010096011884b095602d405c8023016e017402d8007004a237c14b88a511ca091474682c1168224ca012c8bb10ee13cc003805d004a00548b188050f42014444080a7034621c402b8e6b093a049c22a899108f20da42bb88ee80af02dc45d84f3057a458c40287ad0f42190c003850f269e015c68a891d08ae0e6c26984d10a1a0f2448a40578a1e20444994051a2c6200c3a4880b0f7e20143d0864310ee13cc003883500ba0144194907f08f6247422a86090c1a116c22c8d1512660b3c287934f11ee208c07e840b01aa0b5c16c805722ba49e41bc906c859f190c003805d00b6127432b8929036a3c6416790e4865303e44a340b98046129442540b58046212a04bc5c52551008e25780971086129c779802309d622ec15288630942211c42788510a1a213405a88670a2618fc6e9938d079a4d3a05ac457016e253c287917910bd025e42184a7004602dc05a8021002a046c15284a1021a211c8f9885901720b84343867f016e0524189824f012d02e645a88bb017202d419488d690b3211c250802309d621644b2850d125624d2194c53f0a260ca2495d1b50b8a258242cc0fb107a1ea44bf48478a02008a421c021002a210c08d84a126a9210e25380230d0e19fc05b84a1095e210c42788630a1a1404426885106220b04495884722c6201440187a10e920e6c99b834b2652167442c492b816e02e405a92fd0a7e2502450c1cf1a1121a602e8f768a9734c42a5485b89e6144c26942cf8d2209da0d9c25f03660b3c13b4023816e0af43c186b91076008c43447f98242047467c468f8716432a011c0b700460bfe1d4874f1a4102de17f80b71ba10bf627e8e9885074bcc13c41ff858607fc8af40b7895e02da0fec5c5247d02de00388810352249c2cc81fd05fe0a6c78480071142016c4948641050609f405b86d303aa073c79140b785fe001c0fe828304fa0a6c78488a11252478440587bf0c8222040d18871016e008c16489330d5a4b742e785f117363c040f48563040616040a081cf03a24ae41568efa850707f400388a100b60a0c16082950caa0b24499428385fe07f414d8f09000e228449491e1101e1da440587bf100a1ce432088810352249c31c811b0f06016c36982fd048608f40ea8ca9039e3b84791815905061a3c3168455000e096c6b6892a8d1f09bc2ae8581082a361497741fd800e1a3c0fe892f0cda0bfa0bdc5c902f51a3e34782fe83fb07f417f44958b92157c7e142ff9b7612543fc884f09420bfa3fcc4af05fd125624a8dbb05fe12bc42144959b760bfc98d88a1094e12bc05388bb00ba016c43184950a1e1fe431f86430c82219c423885b0516334c34f8ebe8ff313cc9a7865f100a200c40687a10f5a459c3e18dbd10ce34544288457073648fc19f83d9197e213224ac4f30c6601744a0849d1cd6211c22a84670c8609648b18851100a4d843bb87f9067e15bc24a4dbd80b6208c3ce82c10516211a6ddc2ff0942046c824494180ba016c1228e8c85ff251c07c931b1e12008400a888105fe21dc4a0810c85ff228498d8f09000e127c252932f1b760bfc46f4dbb80b60a2c160928c85ff458c407876905fe08e498c4941907a13cc25588ba9233122ca0d48ef928223bc48c48a19e0e1694450461f845a187a4dac25f04b62b823a1c74304da18344da419385d2064a3fdc7fb120e14924aec2c312ba497c8f04db381923fa462e4daf9f623f626d5c2bf040536662da910e8d871b0c0514d958816) (ReplayFast.packedGroup 6 0x200c8b382d107ba27b4470870d0a021614401916705a227b4470870d100a1ce4233818e8e1b06a458243dd9022143c16885851006459c4028739187223846178501128604ac9778b08854710bc4ca410f80ae09fc05c8b7916e62db45b8858509e6201408782c116ce348452a410f81722de42c288050e722dc4411850f0a262dbc280894302564bbc56c4057893e09fc151851109561c34168825f0a8218bc408858523f62e4c287880525f2105c0b391ad19fe1ce42178057140a304c581810f0b924bbc54e87ba80af161440287a10f121ce4168864307ba015c0d68d1d139611ee0ec83a887bb1dfc580839b0b9213dc582847b07b91c3661284ab0c86282c02b8b088a2302e462481a916210a8e4998b7284ff02e43868961054609fc28887f51786161440888030a2625045e047f584be458c69387f524c6201408e942923b640ca288c49f054509fe05c8c49179a127c620850b22c63c5440281790e72284c47d8109025609fc54681ad16210a8e4b0864301721c344b282a30a222f0c408865f0a1e144c4028bc10e72140444e89428a2327242888c2293db06a458349c984be190c8b1881121e6349c93187f5100a105c0ae811d2852043c39c8d710f762062288d4290fe90a8e05c82ed0e1a25844b2864313920a8c5df8aed00ae12ac4fc42a38a2227b458182a31c9a393c1bb81ad14fd27b608d87f584be458c40890f31a4e498c402880f082e1ce43b48ebd1032199410787f48a23150412f9163102243cc6939263100a105c0ae87390f42206428880e920fe1eea4e4cbc51612190c8b18b4720462014407812b01f21ce43b48d7d03fe2a124b2c6430172312461689651882458c2798805247e1ce45b385c911f62a3460f812b13770afc4bfc08d0a1a053a4b2cb110c86015c2558a1292c302e45bc8b7316b225844b28b71285212944f6496596f2127c4b0cb5912c22b6431f84ab16da015c4f6496196e223cc2e18b7492830b448b39295239e143c4a088fa928f144c9a54941825613623fac0d30fe924d635d801c926706a456c492f89ee4e3222cc50d08b11c36497870d16b124be16182c916f124ae0cd81e68adf18c493640b98172128c2b7492984a64702493c6ad118b18ec462456f8ade1ab405c863b0cde231245ac72b0b5104062af86410c5e040243bc66f0d5a3c3a2b7c8770ade21a650581a913b11d563298e188adf21a42b780b90eaa22d248ec5cf114b076c60847558d5a19bc7878755035a229248bcb7109da2dba452c6ad0ca622944408cd7130a14cc1db85e10a691d563298a69147e2a0c0bc84ed0eaa2a0245ac0b910d215bc3568bc518722c240bc84ed185e245c5b986550eab14cc6ee88b50d4913262648df68adf21a435680b90cde3c3c2b78755122e172c5348a8b11762a0a48bcbc5188e30e445dc1791e291d562b7866f01721ab47878bf111761ddc40291630ea922ee8fe8c468adf19bc05c86ad1e1e22ec194856f150922ee05c8bf1122e19bc3568f0f0ca6247445d81ad236a2c3a48eca69035a2bb245dc8bb1505245e3568bc516e630e432a88ba922b076c6fb43c98a76030202ec05d21620f241ed8eba920f41840ea8ee6815f0b84057884e91ef1c8c77791f291e31c8c00e48efa582239607c899091bf0cfc46bced31bb522ee3bb8848916b04ac16088da914b2c1c2768b0491032c1c27a8b0090ef129405c4871857e4c7a434c49f017111be358852f0626094c358846e90cf094c3fdcb2b0ff511be409884d27ad001e003846e8163001c05841af800e06ba1c9c00707250fde00383f690bb001c42e47fb800e1fea431c00724c1002e003800a8bbf001c2ef4661800e198242fc0071c1921660038ce490a3001c739484f800e241a426c0071391130e00384c28663001c1984171800e05c2425c0071c4d1f1e00387c6908f001c9fd4843800e4f3241ac007230920b600388f0903f001c69446ed800e1bb20ddc0070375204e00391b28183001c0604033800e00ca404c2c10a491f4e1a58a028f9b068c54240b98172140432985330ebe25123cbc5c90b86306a3aec75d1e59136e003865509b60ba47134783800e4a7429184670ca610e4713476188ce35d421c8a228ebb04ac2a6463d85f6076411c88f488f70e946d8418d89ee0d2c0bd86030c0a42bc0c643cd8d4e38da0bac2bd26f902e61e680b90c6e05d4356866f23020b6423d855b035a096c94584b11395156e0d28a3e85b32a140d18b08817302e4612855b14fe06b458140b98ab602e423d8c2e817305d42ad82d917da18f419480b90eab2c3c0d68a8a817313bc22b85ff102a1dbc3c0833f0f564be43e191e10eaa4f0405c4755960e2c2c9ad8cbe8c7b13bc6238a85236a15be2e38c448ab705d4269c6ad09a319bc22dd181004e0dc2117c1e9045e08b43514459857e02346398151074a486216cc17517da0b6422c845b08f72c140d68a8088b70ca42778457088e1ab4808833f013e0e948bb850f12f911666178c47161213bc81784ab14150ca62e589ba85b30b640ba43258a1e156a16cc6ad088e02344be852f10250abe488856f073505d65f6866f0d5a05d431b8325055e306c60a8c13182e0b645b5829905c209d434391ae85b313bc22b82d90b3e306216cc4590b86158416c86490652173c38c82c108b50abe15783cd984a)))) (q (q (ReplayFast.packedGroup 6 0x11cc0bd86430cbe201439c804303ba32a44f1865d054e22ec59e84a702660dc401382a38dce0dda099cb09164e2c641b383451ca604cc1bb41dd808611cc0bd86430cbe203c3b4880322ce201439c91db0cba1c4c36786b703ba111c15183dd1b7232821eed3df094e16a20eec6431f523d2460f8761185a2d1c32b8c3282ef0f74648404388e605ec321865f100a1ce40218ca910ee127c5a589f91679010e238847302f6190c32f880f0ed2200c3a4880523b64b04021849f0d9221dc4778177241a17147b78a1718f60b348e64177a1f63a2488b8f0303ba05dc51344738c86197c40287cf019215842e1817b0c5e15c46d891b511be11cc4884db182f62de6321865f100a203c3b487390e270afc4c445718c86197c40287cf01920cfc2e1817b0fc6476c22f849f0ae2128416286c901f2362c43b8b790e26276c9fa89d88e2720343898179024a3c0c5884b79960e4fd458b431f8c86197c40287cf01921f8c2e188030e921ce48ed8f491b660c7a0bdcdd50cba0a9c0bd8db117c637645ea85c516f1376615f808d0dce3b647874b7982f6127c5fc8b7915ed375e032942e82f7190c32f88050f9e37543f185c30ac2032419f8ca702f6129c6eb417b8c86375c25081a915ea2bbc0bd8af09baf06a49fb8aee9bab374c539ca7303462bda6e9c1a9034a28f219cc6e7067130460ed85d11821374607d92989b9313cc81a4dbd8b8e29ae2e28a6a9393194c66b8533139136ee91f8ce5262930ce5618c33159136e65a58ed1146136ce2e191631006190c12c87531e9136c6321865f100a476c4fe8ed115ed2f363f1873914da2f340ed8b671bee13ac26483a51619237e8fe86430cbe200c3a488050fc61ce48ed87cf01920c7c77b8a428d93190c32f880f0ed2201439c86c911bd32a677b8a4891bf127c367c6cf1dee2732367cb470586473455c46c98a16190c32f88050e72237c654849f11763bdc523453d9dee2902263c3a519ad0c7e0238e050ac2190c12c92c10342376c13d831f01ce1b2436784c717c90f2629e83c89b17170c6a74d878b9a2b5627b834515a9361656e8b8f035a29626bec5c70b8a295a6a7c561218e34c619f8ca699a7158c6694571a3fa13ac2b848d7994e2b6a2b8c33f0ae2235a694c2bb27f92576320895c925b03344964b378ca62cda624c0b9189114be357852e88c701b46c3418588c6061265fc4ed197d331631a8cc49a2b13cc764499f89e6267a684c6310edd1646324859099cb13cc91f41c581d20712109c0d304252556883895499a718d48104ae78b862b9a654cef71389298e5d681ad14c5015e32e8056994f21c489b8c7291bf459440291db0f9e158446f80c8993b3b0c30290b2985b36c47a18c2c93933d0c4e44c83a3ba454262dcc57236928561a48347142924f649e91b48ea718bc2b090c708e61d4a629c3810b2d314665084f319992e8e5c784f317452e5e55c84f31545132612f8ef703b60adc2648bde97172e2c2798b96989707b46084c45a74e32422bfc57f0a76213a22cc33f08b12e365c88add1e5a29624f8c9f115c240bc5c646fb81521bea620cb3f09e62ca261dcca717d63bdc5554c398d02080a619c5d121e530b62908bec979b2f345f545f38be60c4a5d5c6430c822eaa24dcf6f1991126624c849a9857158c9384c23854a308615e8b2b0ff602a44214c1fa0de316c2788c86983b2fe42798be29837092439bc5330e6d2b963218ae488df1a7c2374c1989ea4e324b2c3dd12ca31ba60ac63926d5301e9bd8b2509ee2c5a5eec2c317b92dfe6038b7f09ee2e32609cba509e62e42603c4f509e62dea5f6c46709392f365e68a6c82d3105c0b44a5f97da297c2e18a6297db171c2e58bac979b06545f34bc3981640a46014bc1a76e2a8c2e38c9c977f30ec27a8c189737213c21d49bf937e020253acc070b8e29d25c9c4f1185d2de627a920c96e30afc19c4b6d8a124c1a5b5cb6317462ec4a1489f296b301f42e38a42968f076c4b84b418c86096407d92d2950713dc2788a9e9197232c87484ef155917a691d8a8285cf0b9c2f493ba961b14cc6dc4a8d9f92143c6ff4a83838e08941014a7f82de14fa53ec5c500f90bc60b582f094d31f1c3f64a558cba020251bc44b087e0302297c65505d214bc3524a238b8a0e9c7e649f9a852278a27dc4fb0d1127b691d82028e9b1d342f649c988be12724b2c4f719211bee15e8501026a1bec0478e308493119c1244961857a4bb24a1c63b0ce2118431641ef822607ba4a0c441089e0302499c66517f1245e060882d0e75155e2ab8c7a8f770b9c06047978f761e5c622489d804e320a3fad01d00f91eee3cb85c5182d1e2631f84ed0a264d3a3bfc16f01811c364a7842b0d7d029e14b80a68a23041401943dd89ea13cc62d42af85be0302151cec721aa4f8213fc08906d5077608e8e86831f015c748410f88ae0aba010c2bd0a0e00840ee879f12f205bc0b591ad19fe38c437d8ea280af09fc02b810f057a063c2c2880322ce0a8c16883dd13da23844a082d10b0a201439c8b05035a347423d8a808547161440286b916e62dc415186710aa2355c52a8b6b09ea2d9a151cb710b0a200c8b388050c7e2dbc48b851313562d9c9a785cf054629520c7c0b918922de46208c530b862c440d6920d151a13b42a88c36821f015c08785110b0a) (q (ReplayFast.packedGroup 6 0xce40d9865d135d0ce647c81b3002618bc8b288050eee170c52f8ae3171e0c7e472883c8367004c021831f002606cc47c865d236a17146be8b7b15b60afc2d289bf0b3214045c18b7d04b63cd20d9c013008606cc18fc4a516fd06ce00991b50b8617145c0417782ee2442009c013036601f4321865f10061d2423981a314ed0a1632f92f91a11043e3d0810e83672de402184ab0026010c2528be712160afc3218bfd0cbe201439c81b317b20234269899f181e183422b8bf304924b5441688f505a20a120d9c6430026197402184a517ce197c40287a1057e0f3460185a5179226fc1a2850107362fca0bbc55d0aed03ae83f839b01f21162009c31f0086004c0bb84a50c8606cc32f88030e92201439c811b0cba12ac4d785a507ba1a0404089e7067248fc39c82c317ca3c540ab80ea87bb0c7c021801302ee129425586430366197c40287390cba26bc2d286810102279c19c923f07ba2d6219ccef711950c7e009831f02ed03ae39c864304be2f94404827901d6115c678431f8cba271a0bbc043094a06cc47786430cbe200c3a488050e72476c0bb87f51782096496082c317ca3c54404892104f105de02181b311de12ac25286430cbe201439c91fd02ee339418f8ef715710c7e18f833882ef010c25584a5036623bc321865f100a1f8c39c8177222e13b461d86ad13ce2a7c2648c8691df004c0d980430c86197c40291db094a12ac47789c909a6190c32f880322ce2c9c59e8b4b19ca25c42d68ec69393170c32f88050fc6353a0d9c0430026272425281b30cba169425589af01021a042cc89e704be190c4f78dbb0b8e29d479a8a6e93df29b45f08bdf0b8e13b48fe49e78ca6306a4e4c1b31786190c02184a50956197c12f923f100a200c60e8753179906ce32e81b30026271e15f89af8a1a05ea0d9c0130086190c25284ab135e197c40289c717f22fbc5f184570365271e3f18d8a935f0afc939824925aa20b41b849898ac6174478c47378c72147c37ec4a70101004e009853d8956010a13dc5c517a905de77b8aa08027010c25286fd0026458c402873923b619740bb827b0a7a0964960898923fa316c27582490b4a26fc04086810ca61cda4c4d163100a1ce495f82c317ca3c5440492631243115c962427b8b8a47f41ee8c0682ef2a6413d8176922f0b0470a48bb9282245a37ec2bf0026458c4078769100a1ce44c4427b8dfa190c8fe8ce5180e0c7c6374177a1e247f4603831f02ed004e02184a5002636f4321865f04f622ec40240138086129415f80130c86197432f880504be09ec2d288bb0b8a26fc280859917a23cd45eb48bb8c5e1ddc67284f717a509ee5f08f39179d07f627a923e834324e4416935d0181039e15f88ba802723e43218013183a07f45ea40138c86197c40287cf0ac2170c2b980470fc638144018749247e462460384c104b2342c0d08ddb04f61d4c073801291f3129402148098c8618bc40448df988a4e9c2778caa901325c42d889108dfb171427b91fc8b6b3d447ab85b51e651a9e27b8a928a9f290c2798a4687bb190c32f88030e9211ca19cc6430cbe20143f18803180e362c12f8b470ea6290a18ac62f1e7906ce15f81b2825f04bc37e41b3811a34520d8c46120be13620b0c63906ed010e02181611c72010c03e804302c227d432e81a91ba22eb41ee8b9082c3010c19c81610a9e273a0b0c043067227fc0f586430cbe200c3a488050e72097c1618be5124225c40d9827902c206c418a43398672190c32f88030e92010c03e8473858611ca2b8c2ed1c9d0ce6021833914ee153e0d1807c86b70d5c4f343398086190c32f880523b6197419c8c0307ba01f47688be68673010c0d3c1a900f9010e02181a70672271c0d189d48673010c0d3865d054e0afc19c89f30ae20f7446b91b50b8a27bc28686a6867306a44ea41a78672010c72e9165100a476c0d385c70b8a28ec52b854f0a1a0d7c12d85991da635b453041a786b646d48b2880f0ed2069c2a78a3b15ba08fc27984f709de19945708adb15be2bac22388f88a9f068c6e88a58834f39741ad9165101e1da42a78a3b047e069c992866502f20b045758d7515c1153e24f91b522ca201440181a30b32298452e86410ac613d4662835f14ad0d6e56b81a314a50ce619c880922ca20343e180430cba0a9c2b883dd11ae237c2e289f102f2153c217835b15b640bc5bd435b857e14341ad89be91bf19740218339054e15c41ee91b511af0afc2758b7f0d4f26fc222835a8673010c19c86a715c637445c746a7a2ca20143f187cf0b8615840d480c915ba0cfc35388d686731974153804310120afc43b833911be06a45b548df90ee2b84a148aea9013010c15f865d10122d8c1ee8ad716ba459407d88051a5e35c45af88bb8a0205ea404c1a915ad11ce32186d3039e4cda021c65d008611cc3b0c5a514e20202389c5b71bc217f22b8c639054511ce021865d0ae211ca367c10b020a217a2b8c0430b4a197428589bf0cf602042cc85710c72190c32f880f0ed20a9c22f8653135e31b4364c2390be2202417d4571808619742b884728caf072c6f082310a4915c62b880430cba1694040865712023a040858105127e217a32bcdbd236a27248c445718cba010c1ee84738b4a12fa1eec2bf03bb142c0bdc5a5137d05c61c085a8826715ec0b894228087) (ReplayFast.packedGroup 6 0x202c15d86b9049e0ea42a88cbb03b2173c2e88df70bfa10bc52a8b170f122c5252ad3f5074e2c142d08b3494a7173c8b44a4d874e1bda4c9c5cf27a124be1a28dd691df03dc58c80f711de2cf453e8c1891df03dc58c849f01ee29f44978b268fdf141c15d865d075234843cf8df1259a0a92300cb671009152658d834b165107f607b88ef0fde35a407b88ef0fde069407b88ef0fde152407b88ef0fde180431f81fc8fdf25943f787378e6e2a523f7c63f0fde17340fec1fd1b5d1fbe55c84f50fdd23be4778d6911de03dc4b2cb4b03462b22477c49f01ee23bc0d287370b9a4e3439b84f71217068c59348ef91de18040d4938d148613dc52048ef95462a5427b87ef95324e3239bc1a316311c2e4b281a9180d18062e585c90a9306a452043fb87f6242a1b2c26925b509f615e8a88836f0afc19c40f78b3203da0bbc501132503de2d2817714aa19bc526865d0d5a06dc787878f099a09f42bb86270c52159449c82bf057202240a1814701ee00ca13ec66f0d5a3c3c25f866f0d5a3c3c266878f057e195431c822f0572080c04481471b3e04a42f8827d277506de52681b706ca15dc2a486ce86cb06dc1b2835914aa29340bb85490f8e19bc38545498ed623ba0dbc4cd149a1cdc52a817705ce18e452981b70aee071c2b286290c4e19bc59582930fde3a3434f850f18ae1ab48b28c5b101a203c99e86010f861da42a486c923ad06de5298a4d067e45940db8c5a94a729540bb8655119a33bc66b4a4d82ee293439b865d0956195448f82e70a0e19bc357878f0a5e18e41ee80a5226a04b4895484b84720802291d29d0a46212a300c60114d629da4c9c533132528ee05f91ee927b0af414b83168d9f189c36782c48e6f169439b431f86ca0d6418f473782ee295439b85f10d7d0c8e285832291df441c49e43eb84ca34020ccd20b07d6079c0cc8f368e6f05dc32e86b901020b8400e427585c209d2388c2a50dcd05de32e817700260bfe15e81dc82ef004c32e84cd02ee0ea451d8b9482ef05dc39b8b7f26ae46d20bbc65d02ee0afc0ee801302ee133417f4177802605dc15e865d03b905de5298a570e6e315c321862f0cbe46d43888805257e1e84477833f08ea05da529c7370c863f1c5294a578a02004c3388c1494a7301c91f4a4d8cba2e5215bc25f056d1cde32e8737057a004a138c50b0aee1b3c1384a3b949a07a2216cb25162e2c1c1a2842c8be7110c2f946878d0e082a513c6b709f523be47792bf07362a442e28ab28e1715d43f645dd8bba1c2a2acc1670ab1081e59583c9105a081a503c2c12775001e42f819d000d037e2f880de940b28941d38a1a93ff19bc70540df8bde037c42649f998f232dc1d38cdc93eb13d42798a8e93e71ddc3a58e7c93e33db4667419b8cde066c1174495869612524a0c2e305ca25044ca48efa57e17342e3839b18d11bd67a288ef0de927be2338f1e848b25c4122451d8a3a33824bbcf4317d90736995933e835707344bb81aa8cc7198c90586a28a7314e40ef45678ace3ffc785811f208d279e51b83f8808713a4021499f8abe1602128c99f05920942347cff9071e1a3a4e4d05123191f4e50287d3141526be16882c916b5267e60082c3175125c64b8899f193d1dae941876b10e9267e1a2834918f125c61a3834918c113ee33884fa92b3059c850492198ba47642dc43b98a5229fc24e433184920ee41984911873e1272485cc91068a31ba1fdc3470692316202dc05b07f524065038a130a2628222c3c1590cf114ae2498f43037d149e2958527102512462c38490907b240441e838b071e452a480d1491eb20e348a348f9a6a640dc1c5903891df0e3c1c6911491af4d3476b4459871e11622f9c84f0be520f67ad83891ebd0ee61dc80c09043208479045739dd215cc4ac8eea9043437c1c690e287df3dac1f78f7290131cd48ba831287cf01341b6408b87ce022a2dac2e30bbd016e02d81d30b69016e87e8d99222500de01b8f2b1e4a0e247934037806e0e3c1c690ea806f016c87a4035806e00d400046f59e7e0e247a04183819a060a2b9c38f0716420229ec6f90de60e2437a41d783ae14f47a38f528a7b4d1c1c48f4c8a5302fc94844c98c622082239d02b052111661c590a8880b18cc3b987b7069215cc304901087bb14a426d43398ce2140441d431f90be29a2119c9db09e2277a111c7cf0fc603249c58c5c836311840d8832d09cd06ce85383f70cc104be1b8887104461012021cb0d0a9a0edc09b8032802714f4009812f008619742528c1303662e1418f82330102134c71c431f8b4a04bc00981b3170a010c2528c130467004c0978043094a2e4403e831f14c506ce009812f174a010c2528b910cba06345d681b316ea02041a286ad0b322ecc8f088050f420e6c4f38b9c8367010c2528013025e2e945c8818d0b4a2eb20d5c2330d4504be02184ab0672004c0d983dd08b2010c2398b8b09824594402873923b6046c09784f315c2068c52e412f94b22d7456e8b8d0356096c97881db0562039409744738cba235a22cc043021224021eec3dd0672004c02184a51b923612097c0ff058e04ba1eec3390366004c02184a522ca20143f187cf0ce62e8c1e6c5611a62032219cc8f906720f348da81b3002619742e38a59147626bc2d286810102096c2cc89e714c23cd452d43cd857e))) (q (ReplayFast.packedGroup 6 0x288c22f83610ada08a4525863b0c5a198412b826706aa0614099840101f205141d889ff0207459440291db04da1fd4494830b09da36ba049d1a3074a0f1c2bc8a5510c2163437886f90dce1c54383806f0502016420a821b075e19e40b281030a7a024a081c3a50e2a016410c81030e0616cc065816894ab468c2cb85a11d5a178c2f8929711ea0d5429e855a949718ec01887b90382292c94b91a30bc6165a525c0a32846482c1f54a2380e601e41fe4a15931a0a1429bc1a90a6d27d60d486d881130afc04449c989e2288a4c7c633204925e617680a292ef4b6c7ae43bda5b60ef24acc0ab1abd25060cb8de10e3123e68028f17023e413a3f7cf6313a1104e86f841321c9119681584650e310fbe1f78f7c81631fbc05881c687df0fbc1c6838f229d1fbe32d87ee91af18dc33786ab230115ee19f8cbe88fb18cc31a8b0286c728dc200435786ae0d8c3e34107857e12dc0468447020e272423e44318c6210c2144c57b28460cfc1d282888ab706a42ad48bd857e36b213ac2bb04e9210e0d48a4a90630694412c1a90a9d0c2e0d4830a8e9b193c31b874d051520260d281a913891fbe13382908ef723e446b471199a213d463e46af86922c4a24ac63109ee1252353cb4309e62cb2335cbe909e62ffa29dc9f50d4e2a8229bc8bd09da22e2228cac109e62aaa1d9c451010e0eca0efd31703bd130e2fd83fc86630cc4261432385d228da044c089064514b63a7886105190e461a48347179d0c4e00b802b06da0ffa17ac2e905150b4e03b8cf684530084009421786da0f9c9da41e3a3b61ce44e941df97be13b45f041bba0764e94592416388c202be29b898e80af38448f94021804207f432e84a5057a1ae43888d56804307f401080af057a14343589277234202341b8824d132238c407681df109e015a087c10f12b240fa087c15f02c641ca057c0210d6207f4286866f057a1a2432e81bb062e0a9408781df015e021c09381e283bf14ec59b8300837700840878253165602ba087c0210d6207f428682bd062606742f886a280af067435286a302da08a40dd91f309ba0ff2010c1fd004202342868e31049e34846f888f4804307f401086b922f9008601081fd0d7245fc02b82f5058205bc0ef82170b9e47ec4bb8c8f0c86043a10bc05703fa1ae48bf82f502de077c15e850d259202f432e83c70a5a085c083856d0b420b4c8ba8031252e0db41fc85f907210b4e15e850d0d72067408382d30723049c18b42f5857a07f428686b900ae02f432e83c722fe14b410b8107003a09242f8850d033a15b42d082d30e6a00c494b836d0bf20fe2169c5970bf21fba0cec6191ab9015e15e81fd0cba0f1c28680210d7245fc2968217020e15b400f86af241614a44bc82f5108608d411885fd0b4210bc02b819d05a618442cb83731ad2161440588030ef6459c1c88349034a2502169c68905a64854335419d857a09f430b8611033a165c9668137070200ca357c2bd020e1ae42868311003a217421f85e325aa1fbc3578735005a47cc96646af8d5e3e023f7d1a3104a027a357c619014610842cb4217857a0a941888317241614a44bc92c902de05ac771833327361b9c01686891012377c7108e631b86367468b8e591c02085c0668b9e8a5b07f4286865d0ada14b4301c4af0b5114b635c82bd054a0c440cb86e70d1211be70081d11a2d041e08393b48043491c0fe850d057a111c67f846f03520082237c6af0a5a11bc3f7402183fa180c32f88050f9e33fc22392470a1a0af432e807d0042088c06482a5259a173c19f816d07ea20c46d149d3a5e232b4977400b9a063794005497792ee2baa087c65f100a18c491f8b671556299c0878ab685bf0b7c32f45498576093c222854892ef06b45334941953e110c55048318846204a301cae527be20c2142c62f050a180c9364929a71a35a2493ca7d163106365a28b2f031a2c82477ca17143a0d1450547d3942a1f4a357c6af13a50cc60158330836313f40d8456b8cde249a1f5c56b07d521ae35c89288df7141c0a646518c6636020b4c22102d106e627e81b88be7179c42e45478ca63b020fec1fd0ca20b8469080f703fa194438686b105c2151c2f986fb11de21ac0c9885c90d706a4959886a91df03dc54c8daf23ba46d237dc2bd0df6140442e91072559194607b81fd0d621974477824f24ee20cc00e82e505c621342ef89410ca216a2477c5f301ee07f44778a5512ee178414e8a990cba308415284a518ae06a4572923e94ab07f447780f70be62a642f08bab14aa25de2f0829d0bce1bec280884d10ba4ba434e8977161929566d791dd247d23be07b865d03fa17cc477801f1532308415284a518b523be0fe86b11309233e7d18ec08be707f44009247057a11bc92382bd0d6246b422885f28fdf204c1fa42dfa18e2014401833f198907f616f81fd0ef31ae412783a903b2459400e880505821de216fc2df03fa03dc5a58b210fde2d140c68b2f0d72093c1d48f0f0a37218428d47ef85be03dc5a58b2105ae127c5974789965e0d2c27b88ce8a9326542e78cba85bf07f44778585100a1f3c405863f0576093c16f807d0192295465d85d10a9216843c48b131d862c023c4d3f51fee2c0a221c9ab1fb61e2216fc3a9049e0aec3f78935058208b416f88230342143c22191ac94ab161440287e30f9e) (q (ReplayFast.packedGroup 6 0x2aa42798abe8c1f148c15f84eb183a31442908b268afb15843398afb0c0e15f20efc6370d66183c31e84eb0d2e19c40dd84eb0d2e19bc3388c8f03be0b241f18c568c7b2a24465460f857e153c2d181a9172d183655d84f31549179655e84f3154d178e3388ea48b6713ac3398a8d0d2515be57884f315e914f61728eee89c31434a1186ed09c114de0098c0d05862ee2291c5a3138d121675491f483f702343c241f988ae2b9a0b0c1610641041e24285230a8207ec6048b4f090a041c5da82c307c61c4463e853d0a55041e24281f919ce134c083452d8cfe1cba083cce318fa171424282bf03f2339c5a781fb1812041c17387110a560b049dd85e703260682295c6350cea1d6c1908d1d0472147a1f1c99101f24bc439f91db252a1d9431e8d1c83f32d3c34581f9225e14b20fcc1fb18120b241f18d1d0eb61ce43b281f90a47041c66843e387c608e40ec81ed0a450f8e0fd8c0905920bec3b4863503f6302416482fb0eca1ce468e81d907c619d40fa8acd10e214f463e43e383b20f8c4388acd03b6338a1f1cc7d0e2213dc29541f983f6302431a82c90d1619948e68a33094a328c279867503f22b341f18c7d0b9214b65ca8cda8a4736ac5664521859202341f1876523b61ce49788ec525dd0f8e332816184720dc2083c107058207ec60482c91aea339a083c6b7020e058212fc6330e85041e0fd83e323e2097c65186330d6e0afc28383770f1e2d3c66d8521094e041c63e84f70b92205433a92950e8e274a290c02719463d3c978873f252a347428fc1d91b55097e1f181fb0c76097c8f8837684bf1adc12f85fd088e31f45b88671245e48546718a4d19790f8e15f850702f6141c15f83e303f616a425d851f075e052a28fc2a91c990f8e35b816184be17f4217844d088e313463e8b4f0c6a058466d85c9068e0afc105807b0ca20f8c65184f11d9632f20b0c1610d6e097c2fe844d0101058633786b704be17f422681610b51097e0fd825f1812339c16482390cca1d948ed8739057e141c4e98b4e84bf009c337837683f72d3c242852103f6339c2b58ca3057618e428f8cd10d6206dc65e828718fa1694626880719c507ee2428521057607ec0ee8ca283f7148431c81fb02d232f20fdc1fb176a0b44323863504be115c2918cd1091a238428988271b8e1ce475e85b119c5148e34586fd0a43336c0d48b4e891b191c1688946890b2b340d18b4e83f71ae40fd8b4f052e0af4242831683f72d3c35c81fb25e21d143d3825b091a328c51982bd0a423344279936f197a464c54486390add14862918cbd0a0e196c29084a71289148e0fd848d0f52328a246c1fb091a148c6688b4f04b6464c27687311979148e5a781fb0a4606a466d4523969e142c31d8ce30a462b348d084b30101148e97891c70a45123667185c50b8e170c63e8acd138e336a0fdc0f91e76328c28589b308be1284246852d19ce1ac417086bf1a7207ec2f9452d81f23cec651850b0942313422f848d0a5a334429b8cbd09da2d3c31a8a33057a144c2d988850ffa04742198c7d0d7219e46ab45b38a7a31f41af856f99b6170c671453d8b8a338a29bcf3b0e62328a296cf3b0a57127c651452384b6076c15882c1126a1216127860e8907033467a44398b4602e21fbc6490c8a2ef21d6c4dd1a690e0620e877e86ff120c1b64075903e01cc03a433d854639a40d48a4e86634f0c51c42a39cd22b1a143c2bd0c7219bc358917a84db23fc369421984b20b3470f41ef89e603ec42481c1a3b61e840e041c385a220da0e0c26d0c1a41720dcc6310c6a2c220d9c5a3172906be32f85850c82313a0ccc2c915d905a635c827c806b00d403341379b5e05e46ea413392162a8a097c2290cb2129403b410980960ae205dc5970bee2184101407780ee07f4084865d055202ec31d82a28177042405d833f10ee01dc097867100ee042443b80bb067e04bc114865d05520afc285863b0d12117c3dc852b029617dc101852d10c218a475f412fa2ca20143e780c9101a1f0c4fa82850b920c9c5ec8c71143232040bc93d2817702ec44941098ada01dc54c80bb021215b40d391b509ea13c46d7830b08c206e421c85231ad104260d48103834a290205dc10901760afc15e813d0452197415481990ada374c404849f1b5e05e49559089055a42d205dc48b1b26168408582290212040c32e856d00ee12140fe82a90dce041431d81b304ae1ee401981af01f2142c6768c53038602ec0eb879722ca46d440291db04da22041bb855a820708a403b865d03fa042415485e1020604bc882858d051504be2f185e5021615a401883810662358c19e41038a164a04082810b0f8e00cc0e0901680ef18ec03b867108c21cc488383610026040c33083b72385040e03b91070e62004c230836107ee06bc049c1370a3101de03b86270aba024c0d78efd067e0eb406481a68127142c8b083ff1b260cfc15f898d0a6e15ba03bc50b0af2117c04984470266040c8e1812f00ee0ffc19f8871142904be1b0863b0cc208a2081c63b08be15e40498133088e0f948d182c501f204bc31d862d04ae15b42f782870e56040a099c43f078e17bc2fc8707083e04cc1d283e5242a4a5c92687150de616cc18c84150082373c1bf413381461b0c0f7808d10e5024e11481330126028ca1186e710e60a0408941338a16) (ReplayFast.packedGroup 6 0x3c82a4005807e438c856800521ba0094806800b0926437c82a840707123514007d19d18e9002e856803f21c603544bd90e502ba15140bf8721000a437491692490e5a003c86f4005801600147e2400f89264394012900d12f600ea005c00f07da48e415f83a11d3e002c2518487137d0016012900d12f60014020849321ca41540b38f1323361b840628f20800b013479080cb0092437c2038025201a00f4196897b00ce1b6c371922d0f320de4008905512f600148cd840712123bfc84690e50d8e0eb2024c42f1041010624990e5070e1084820800f0082461c260804921c6114c2cc849f06cd0126012900d12f6102482a80ab0ab101061e383ed1f8a4154012900d12f6059c789870525122224856403b92d64152012ce031c02009401d8fc5001e0124020803b1f8a00940a28e011c060ec2020c377011d00ee012803b21ba010484680ed09562462020d0ad1e4201ec01285070a8225ec0958515029e1c9434092a524b60314020802512f6154c872905501d23bfa020c97d0926208201dc02520aa01042a0897b1e421d0487190ad02b21ffc2fc81f721a5009601d8025070e25ec0298fc50bf23c8486981f70ea1014e01d8e011c06343a01dd0e31e4225ec01d90dd1efe1b8439390ad01aa1d047e2813b211a055c0bf854501ba439201dd0ad20aa00941cb90df125a3c82012d0ad1e42014c01290dd12f600ec871807f0e823f1203fce0300fd00ee0298e031e42033401d807f828a051c752403b804a4374790803b00a625ec0078fc5018e01fc37492a5018a21b42cf8d132082268a063c00f078e0f54657895910c64382029c02521ba25ec8568f2120aa033401d8053021e019c36d9249018e09bc0c7410fa15a415479080cd004a43744bd800f1c02380c228886d21c6124c2f785f91a26439487390d3082e08541ba908d0a1a266a029d0551e4242b401290dd0ada014c228886d21c6125c24985ef0bea1a840404053807603344bd800f00ce1b6c36e86e3245a49243b687990fba00441a783c700a6438c689862321be104c6a2405381ba1f5c87240259e420094026d0e3007f17e46364025804a0be486f4025804a013440b832b06d2148c0df908d12f6124c0878f2120aa42b40e286eb019a014c286806d078e003c7008e03007e07541cc8fc521a6439c1f98e9f025a365410683c4837f0094026881706560da4076810d0a1a04f425889be804b12840df90e3004a128c2528308804b12940df90e309164374228847112f62824790803b1efe1b6c36e92490eda00941a6835121be00442b680b90926284c8728517253e4152184c48b21ba03e44bd83d707b23c841c789d91cca28420dfc97b001e0c24245833b0942344c229862321ca06fc43684a51656240219dc309001e10642508452861314241e3847109164374790897b1c02380c85680cd061221b467685ef0bf2439c86982150926439420b813d211a0dd482a4309819a00ec4bd80670db61b74924876d069a00443ee905483bf128c2d440dd8926077c86f400f81ba438c00790df1e420be685681df925a4152007c493001e037487190e501571514856400fa1ca077c7e290ad1e42057406e90e3081202ac06180ad05f21e4c3de8437078e0f3c1ed90e121ba003c97242f981564a9417c41df81b231b2055c33b01ba02b4055858b03bd02ae19d80dd21c6030c0568e011c06439c205835b21ca130c86e8d7f065612442c7905500aa059c790943121a603647e290ad12f601ac2a28309201a013405590db0442120a055c0a9015602943e38d88898703748718451871e3c821adc4930677037441042f992f6031206ec0dd18d9077e79090e310420e3c6bf90dc83771aac3258ff31ab21a8a003c1bb03be001c17c81db047e39ea0efc1df09850be60ef807c837706ec00381a305f106ee2708451172a001c0dd81a518a106ee0dd800706b614ec2c281a5101e0cec60e453b83760b24335435b86b606ec0038585034a203c9f38c1c86b7001c0d2835a88a3168c22844e189c211440ef85a30d4d1386003867303be130c11f9165100a203c3f1876905f60b0403e81db0e564eec4c98c40898715bc0ddc1bb08a3001c0f588311b5e13cc09943b58c7245ea0ddc1bb0ce213ac60a42f995c213cc56e4247919a14e442e41bb8376077e0d18007800e077c17c85230bca237a003c00703be0be404684510c2a364404682bd049a091c4bf813509c20ed46a5445182d2001a17cc8cb0ce2001c275854f035230545cb41df800e14ec2758c570ce21a5c0fe82f8800f077c003845082a305440ec8eec88a30be407b870a800f077c0038451011a0afc275927306e2009c2f2867109860ed4124882c8bcb06a40dd45d7857e16141648805101e1ce43b4897f0bae0bea228c52306b611442a18b3c8baf08e40958d4311e9150e472929888a313cc269860e86b7327c2798cca86870b0c1f1409385ce0302003c1df0c7a004c1a1865509d6077c465853b0c7a20945cb854f04b61664306929901f218e433886ad05ce198c2f28d6d08aa1d8c29c85ed146e0d6c36a87c70126001a1a1c1df0c7a336422882c90c7e19448fd84170b0a2fec401880f0a8605742f28769110621fc55085d70ba20bec30682430b3a2e5c3a990c704c6098402383428b3b1674040465183be18f44868cd88c7b))))) (q (q (q (ReplayFast.packedGroup 6 0x35345a28585101618fc096824f05762cf4063807d0a9232ec58385cf1d8626543c283a908ba146c75c431b93c205fc5a1817d06360c8c010833a863705fc5a1817d06361694196c0dd16790c6e4f0831b02fe2d0c59f8641064605f40108b3d02fe2d0c0be86b9025a0aec4df850b036e392c2164323825a05f412786b912790c6e18d8b3d0a4604b218dc17f168603740be41bd837a065c0024315858220da13ac29904e903163d087ad018905f603e8315160e0c6c5a18323162e17140be8ad5011d05f60be8b3f065a0cee2cc8b3c865b0c6c5a1817d025e2cfa191c31b16860c5403e817d167e2c1c0968523167a04bc0038c9d011d0c6e0be859f167d0c560be85a1167d05f60bf817d16862d1457a832300f905fe2d385a3167a01f42518b07000e1324047417d825a05fc46b817f0b4601f458b817f167a05f4047831b166222f4096417f968618bc320817d000e197c402817f162e01f417cc5c50eed05fe35684d1025905f643b812d825a2d0c2d18fd8825b291c09685c700f904b66d7817f09d605f4337812d167e1904523807d0ac6197c402880f03b61f8c3b485bb0b9e305457a80131a5a4eea0bfc12d23d22cfa0bec65d172a36ba096c5991b5d037632e80c703f615b46d740c783fa2d0a05bc2a908e5010e06380b713b603744f180c7008627a40bf89e109ea169c18a89d881bb276c14389e109ea168c4f4916525f218bc03e85c50edd031e0be832d025a031c02189e901ba010c25489e883f33ac4686417d894627a417c812d93d2020402189e281bb169c03e89e10b46278c06e804313d227640be89e113ba07e409685e313bd03764f1832d01ba2762196c5a713d20be602185a513c503764ed84f50ada03744f180430b3e27a2021c65d008505fe17c817f13b2169c0bf89d913b627a441c834b096627720bfc66f13b634343db880b065a18dc0bf837713890cb68f089e8862b0d1c184cd4100f905fe14381eb0079037669b89e4808705fc4f580dd13ca178411486591d26010c18a807c8087010c40089e082ff27a406e89e50c7e066c2d089d9069205fa06ec07d13d20c244eb80dd13d60c8e2e88ba081bb19040cd80dd016e276c1a5887713b90c264f4807d0ac2170c11491e1100a1f8c18489eb0d7e173c2dd81d9114a0ea44e2430993d2478440287e300fa15842e183090ba211ec2dd4309834a271217cc59f13c908ae115820285b717444c4882b1d8d0a1e2d18760848f281451a42338b8e4e32106c07d0ba22d5a100ca8b03ef068c58741c59eba0f9498041bf9ad22592027c127009d00f6404803c8337431c03e418f889241da0bfc12f13b905f6342867b0d0246044044157888e088a05bc66f00fa02dc2d389d90b46278c0968ea5057e2022096c50909fe14144ee89df03f22782087c2e702ad02de0878845016e05442f089e50b9e27a4320812c82af064c51b415185ce1ab42fe832325b904b64f4810f0cbe201432a8845016e0b9c03e8b2b032628dc2ef850d010e41dc11183fd13c60cb431c83570aea27bc94b410f816e043c4f4822913c6166409689e513aa0a940da8005032e0b6a096c10f002627a2087c9d5108a167c4f28649016e169c4ec85a31282278c0da855f000a0a7c08785cf0bde160403e87d90f9e088c3f8850913b9043e1fa871910d610fc42740b78be202dc4ea810f0b3e1c644f28941036a0014182829e821f02dc4ea89e90452278c2cc85b7054a2794075c1b5000902de2f882390d5a02dc35f92dd13d2275c1608200816f02dc4f082390caa21142f885a30d7e1c6402189e313ae0b0417482fb0eca2d9c4e28b2b105902de2828447159d010e2a0800710ee010c4f48809018d010e05b8043050e1afc11489e2808713b44ef8541000e18ec337846112560d84275801301d6278c06e864113ca0fac02140eb908a1504003835f0d9e3a0205bc9db046613d405b89e081bb197c40287e300fa15842e189c5138201f400990c70cbe20143f189c516ce22942e784eb067e21141d283d113b6032e17393bb05d2279a063c5a313c5031622b80ea8157143415f808d02a221c204ac98b1ead023e59280498352012464840538e1216dc10140498b4601246488c97008208a2024cc9700a603da020cb2500922f8464a8c97000e010464c938d1d6a01fe2d68ba08083010464a804917c2325c4ab807f16a6171462c82e70b321ab49dd8c9305820ba432086d3146e433203fcc97000e48fc3208c930b3201fa020c04917c2325c00385cf174232645928041247e19042f08c928083096c5d08c990caa32540208aa116a618e42cc86ad192619046b6865f08aa203c0cd8769057e1b24101407f83523242029c0410a462a82024cc9700822a84003804d19324e340208049154101361708d20809332545a985c50a463162020c1a3164900f64e681a313c500ee358917f0a72143405783ff057a06744098247210a16d2012d01f03aa3b32008c57f0a8d003e32083f6800b0014856400b88561a7c21d4005804a40344bd800b02ba001487180d50a8a05fc392925b00750016005815d004a40344bd905518ea496c3928005012a003c0be400580164154012900d01c60014870840f02ba01c44bd915d019a3c82007c23d0bf2434a005d0e50926002c01f88208017439424990df000a4384012900d081a) (q (ReplayFast.packedGroup 6 0x4ec6c8407b80f6022401780c38aa21ae412788f08177073447c407b8016128415f807b011302ec4c8808880f7142c2518013094a0a9c24f845f058a0cfc0c2835913e2054c03d90010642286c8968a2b09ea18c4a1c408988be0b14250808906d500d615f8b2b006902de5d78ccb196e1234670400b894a128425182bf00160b54019c24f0a36080a005c0c30066117c31d90a7057e002c05d80b71a7a080c070827f0589038615f85f71aad02de06180330fda162422f863b0f72128c3a7865b016e0a32061c0bb03bd002e08582bf24e6196c22f863b0016030c07091eb0a21038632d8033052a002c3f6861b057e18ec24483070d11030e019800b0fda0afc31d80310ad2122434480e10c36196c01982bf0185038615f800b00661fb42b480310bd1002e15f848b093e09bc3798679008e0154005803106320ae409d86cb07821fdc07487050d82061c0c486ef10c21bc2005c6e70ce219bc33b845f01c203b48c880a3050229fc00581130ba503b637386710cb6117c24e85352346028c3f082810226107a070c6790dce19c432d826f0af2038424e91a301460a0496786ef02260f040c3841f04222d92070c6710c42196c249919101460a042aa8596818717a418382948177128428582bf094626fa019c033093e025601481b28067128c25080330c76189432d82bf0a1618a405d4033857e12946cb826504ce117c04a82c5021605c401940b79a420aa204ac4a3012a099413380b700e600cc312831f06a60cac314865b057e18ec28580bb9e1e16a40a580ba816f0994803409584ca0afc0844035905a082a014c25d165600d49218cd703260b9c59581a104ba03dc12e80350b4600a433786390aea50ac18f89b1245246fc19f83a90d5a169432a88f70d9a08043d78d9f0c563a3428783570bfe1ff42198c6a80bb074404a404f800e46d201ac02901261ab4173859901da013c12e83a90aee168c10386270d9e3a3434f85fd01b22cac32a81930a1e03dc17081a1245215941df8cd70c52416c061826f052202dc093811b0292503409580e1006a31ac0aa8c60806b01743ca811523361b8401a81d1006d081e2bb862905ce166414980eda0b6071a027c04f0bde4eea027c02904ba0ea41d686550c7219bc1d98977085e064c173804f076a11ac6df80ed0a1e168c10382c5000e26c407b92290ffa1b321daccd70e45013e32a83b305c20a442f785a3009e0aa40938518809f00a404980db0d5a19542d186a105520ed4027885e876b0ecc31c848f1e3d0ece3148576875b1ab432a905b045d0ea62cc8b2b0d5a169469c9301070909760148093010e09721abcb2d03462aa212ec02905ce064c51b809316561ab43378639076a41dc2ba835712be087a014c25d005201f426981a3112900a612e84e9075200a445c9299034603e44c8887c805309741d48599127e00a449f80070cde46d476d9268805301cc01483ad0346401c43c43ad84b6115c6b681a309a622421d4c5a30cde23540d18edb1131097627480a51656169422983ad0b460ecc1d480f7121e23544cc8983129624c431a880704ba25a4252886487670b9c0148599038e168c03c86bf0be203dc4cc89831372252c49883a708660f0a1d6c9390ed50ea607b89b887334c1418b404b86da012c1054397808606a450b437f89363dbc2e48c7086f3118417e83d309cd0dd63c183b2837717c438c82270375097e07d825e86d3239423f40939656064c049435b8c720afc3568a8886770a6437343218676283a079c635064219d411c875b01e6080a1a8c4eb21b10d36276851326f10cee43485a30086284419d834d0172062c509834f8b864e321a6ca110b322834320923f0b8e17144e5852314050cee19782870102001c43b81a313950cbe0d4818a865b19c424242d9865e0dfa136c4f104d90a0e15f93fc84f313bc6c1415f82be39020b1c4ff02c502be27f80ae840f0afc10341a1857e0682136c5c5273907c677785f283870a1c0c5cb0904da062c5b981c3069e2f120e1c32d18920b240d18a8507c61e5c295418b98920b440c58bc503861d2c39c8d1d03b20ea416c41c39892070c136418b98920b44323826d065a096c31a8925069a1a543ce84b1082e282c141867506761cfc8ed8749252a1d9413c827722be2064332904d02be062c10881f10b5a2d8219dc26d0962282c768833a85070b44323825b0ed21d1c36b828320990d366248827105e1ce43b4915f0cca07fc1a641c38386167c621434f8532167c0d18a85049e2fdc1d4426d988e09b45e282d9049e0dc40fe426d9892311c31f865f101e1da4402873905923ad4332826d069b076411c834e865b31241968bc505920d34623863f1d6a1b4c0ec823903da0d3e6d58a84869b1f34624832d178a0b241f182bf182e36b45c9432d89d61f3415d832d1d4a19c461784f103f6305a196c7cd065a311a19dc4a318490cb66248b090c7e197c757880501f21ce405581fc86374ffc5d341bd906649dc3fd81b2818f04b40be817f16860c6c08d809715c200841528b3d0b322cfc0da81bc812f05fc5a1817d065a16940638b3f02fa025c2e786bf168a0c8e2e8807c812f05fc5a180c7167e190432f88050fc60c8c09686710a4601f45988097162d0c8e0bf831b023612fc096805102f9025e2b18096818f16640bf8b4302fa) (ReplayFast.packedGroup 6 0x228a048c0010006022e44d81a311b1003600480030c6e4b5c09c84df0c9a24aa004c003001207940f380bf0062485a004c06d00de426c00180090b4636ba004c06d00de2c74001800d00124262034c64500af167c3f940098a8a421a000c0030c6e19bc32586ab00124b1c00080571e222154331806906ca485a034c2e900d20304036806f163a424406c828116a9015e04580010006002402b806d00de128c843806f00da2c7496380b525ce424c2588ef900de01b458e8091013a026404d800d2346464484a84591dc635e42d5408b8002000c0048057163a4b1c325866f0c6e01a40b78533259639248c880870f7609a202bc6ab0c96198a000c6ab0c96000c331800901164b1c001800109ba05b402b4001a58e1aac31b806b00de3c4442a816b05d6077c7d28057151204f40008fbf023a210405ec1a30085002600186ab0c9601b4038806f0012198c84b400980060024045c6ab0cde18dc0a081430d110026355864b00e201ac03786631fa5000e038806b00de042445e808b01ea3f4c23180031e22215410e8722800702f408480f508c601ac038806f1fa6000c7f391050725000e03880f500d604240018fef029e22f47d5808b1fda3544004809d0132026c03686910946244c4c3894d12da0b0c22b8119201e1772001c14f017a22f408480f508c6022c038806b1fda0bc47f3864d0946000c24e84ad08d647cc6578fc11fd615140af899c800701c403584631f563fb46a982bf00063a942d3813f070a00047e0802f023a47cc65784b11fd6151442b400381220274038806b0af216540018fca829f01c407a806b0212354c0a940bd917a042407a846300e201ac0378fd3017e02f438b40f581ea053a0a9c2bf26f9053e035810900de022c58e8d47117a0afc9be815281eb022c45e8ead1fe603d471d813901163fcc45e810900da01c40358fbb1f7a3ecc34884a302e103d645e8ea8811722f408482bf00da01ac07a80a902da118c4dd814f1f5e3e7c8c38fb5095a022c755892d1f7103d645e810903d237ec326863700e201ac0378d531fa6118c8f9917301ea00b431681550a7e1aac117415580d601c40378fd3017e10ac2138bb702aa1fca0f4c8d70a7e108c20e88b083bf01ac037829b1f9d05566e081c71f95042608486cb02aa140434b415582aa1aac08486cb011a077c787800700da01bc0ff81e9127635ec45b41e980da01c40f48df283ff01b403789371af622ba0f4c6310f6604ec8ac88a883bf055435581090d9601b403885a312e6230438087591e1e1ecc6f9895a82ab0afc6d681090d961acc787806d00e205540b8c98712da37cc3da875b0e0223620aac2bf1b5a042436586b31e1e001c046815f02aa05c449d89530c6620542e485a312e505c603680710fd61ed43ad8171039b1c04451417180da01c43f587b50eb601bc74b415f80da01c4037890512de023c7598e9682ab01b4037929502aa240c74b898682ab4a543d5806d00e201bc72184d682a7461c31b864d23ce12741de80bd07bd04260a181090d2d04e67548ef123e50426038806b00de19c436581391a8e04246a941398d96132c338808d022a1d3c0f480a3017e358a08ac6cb00e201bc71687e71aca38ca084cef1065903b607684a9136e234c08489a51c0a04e43f44109850e03b2082c287134903b6038806d01da04140848981022a259c6f987b50eb6052e38088d2822b03b40828109022a03b4082810911a62604036807102761faa08ac56b1385042608a814b021213b4038806d0276135426b86090fd6143c038806f094625b42a385cf0e021d5c3e085c112c5052e036807100de37cc3d887c102960af40a988a90a1a231c03e866f1c0a23644608d250b361fca0a9c07100da372c1a284ad114d052e038806d1be604ee3da81398eb61c0208ac4b1116e214c251895301f6044e73a8700820b03b44cb896f094612c40bf804910ae03ec3cd40ed820a03b2085c4b10085042625188ae820b0af435a8637151103b6338850111a626dc38087570f82381460a89a481d30af4358833881bb0d2c2508a9e8197037406581eb1ad1037631f85cb247e03b407481ad01c203742c288050fc601f42768c11025e2cd2076c0e90e620382074c0e101d206b42c2880510061f8c8b393c902fa13b4579846100fa16cc0978af881d3172c0d688f3018d03860038104819706b40709165100a203c3e787390fc61da408284eb000e13d407480cb03fe129456d804318ca4aac16093bb0b9e03b2065c22900fa032419f80cb074a37dc62e81ed0b9e281c17d40cb87fe247406540e981c213b40748af300fa076c2638df6820b18048b240ed989601f2074d165100a2d9c2b5800681c306b406340c385ba0aba044c2cb0f96343203dd2f1018d014603d850b057e053404488770016030c02882ec81870224028848b093e128428584a500f6117c04480f9094621dc005863b054e004c17791211e96030c1c7838b224e448c1418d130836125c2498335066631ca061c3211796315461f8b7704322c3a044c4a300f6129428588770942002c22f849f09160224153801305de15c2044c6710c3234a404483b9014626ec90740898de60f0433883730926468c38a86790fb631cc0af8d130e3e1be409c83aa80f701ec08284a50016030c044829f0dce17dc787408980f6))) (q (ReplayFast.packedGroup 6 0x168c07a848b04e103d6143802920060a8400980f48003000468c414f800233d20a5c00111cd05060008212827f0004368413d800233aa09dc001117d04e6000915c824b0004360411d80020f1208ac0010f91044e000927c8213000497b41058002176207dc0010e7903d68008129000503762b680b901ea06a4588807d0b0a18fc402819b067e156c07d812f01b903ee3f185610b86329a07ac507093e06a42b680b9035e20145888b0300fa2c2c16b85d102ae2c02076c2870b5103862de81c681bb1dd4062c3470d5d02f61f8875e816b0b94690409b8cda075a027c68b094612a402781a91645013e0268349000e06a4184404d8116013402780b90b4e2ce404cc1a9196d013e2d28439186901360278099016a2c142cc8c310c82026c8f088030e9201345b78259036a34fc13b40b5809e169404c409d803e1fea04cc0b9013a02644ba81a91171027605380211732458c59988030e92068c55785a11a420c5465940998d62026417081f10d7d026632e8c22809f027402780f70171013e027809904120a1c6338cb50b8a48fc2508c1e8133013c07b8c671956477465a85c5247e19042d08cb2809f02f405a81ad064e026443b804e817b02d40d68013064e026432a82e70a5e24e448f8846816b2c542e4856d016a082491f823710ee0c3a05acb150b921b6491f85a11a0d027604e80b9088a02d445c8af31666168405e8b350c824784402880f0ed201f42e1923f09d6088c2e786c902a102d625080b503522fba05ec2291732168405e40b589a6168405a8229173202f64ae8cb2816b02d400391b5017a2abc2e38cb4817b03849dc40b585ce1954222850d144614bc26d891f06ea030204ec5a50a46026e58281a3150102665598a910132037414240998ac213d4541827305bd02464a080ea81172cec0d48cb90116169461b408b84aa022c1c380808117168c12a407182f203ec038870f024901c607d81c080df07cc1ca406999c21e0c6654057850e27c2001c069143601bc5158a35008618d40388a2f0ac2024451c8003144a091c19884f50b8a205474191790f5618143f582ad128d000e0388a2f0006015c50080430aa2022a048c071000621dc3f740718006015c17f8a0080d301c4034804300ae28040d681fb13a101c602b8a0100061ac433782bd1aad000e0388a1f0086000c02b8a010d7201bc5158a35036e148c5128a1b100e1694508406f850e01bc517408b835a274202bc043000601c402b85231435015e02b8a25050e28ac2768071146a010c31a85c5074e1e0440a87b3057e077450f845704f20cc42cc8029020e334c4fb4071817a274202bc06f145e015c51c804300e2022c07c92f10e7e4a540218a351bba21dc0958f2d13a1022e3c18a2b008613f417e833f06ba0d7c1908a1b161a21dc21984f5074a27447d685cd0f161b12038c06f145e010c038852303462742038c50100ae28e40378a2f143628d4038835b13a101c6021805714721e0c00386350b8a19d43ad875c80df06a4021406d81f202aa02bc0430592068c4e8805707c6286a02bc68b00ae1724034c1b3145d015e02181a313a201a427b80570c76287a034c2c90a56010a02bc4f514560afc5134009818a0a243e289ac800706a45174001801200040018e050fca003697c9164800700344028002801b1ce40064009801201a40d989a0801301a400080090fca4be42c2865f1352190404c4009800201a403687f300de26a44478057001101be000865d0b3901b6038806f0ac634942df89a90b8e171444d8523129901a6034800100120bdc009806b850e00a2034c003100a1ce4035400981160004004809100d200240008585013606a403688d8813700040348585011600244d4806d9a9a01b2045c0690116000204cc5990fe50246010806911da190c32f800081171664036d1e10fe501a60048069100a1f8c39c806b1c0a0032035c701118101a6402873900d218e43f1807100de0a1c03586bf1a9a173c00687f30ac61702035c8050e721c0404b86b90f5a01b403888d90fd609f445b40698e7201b40378701056e227a006c70100f9002600188050e720732001d165000300040048003112d0026000814b0eae1f0400489490a46269470289b680130004004814b252a01444b3863309ee20542e48104801300044cb8009112e234c0068981027601b40388df30fd6259c43b89c2801b140400088d30012225c15f899700da01bc08980f91322252427a94250b9205ec4d240098002000e0d188d2800303b4254800d00d20024000800300da01bc035829b01163a5c16487390eca0bec826823f110605e4420406b80da01c40358e5b1fc6024484f40698002002403482ed12f201b4038806b013223f416188fb214a3f9c3ab814102861f04359883b135238144de40998002002403482ed12f201b4038806b059242947f380918282050c752406980da01c4489890511ba0b4496887590eb61ecc41787eb239e2f1c481400980120036001809910dd002604880090a1e01b4037800c80af01b403787391d2d00360348cb0801301bc0068057001201ac7ea81431c66027202bc0570012026c0a1800d022a02760a08ea48137002400680910c8a15e4000806b00de026c7e882ed02d60f7c74684ad2081026e001869101360b24437409b80da01bc41f80998346) (q (ReplayFast.packedGroup 6 0x3440a5410d8c7218ec00587910bf21a3a066c11b0c6e18ec06681211b5236d46d084150442056c089811524f21c841be8181070e207206ac11b01ba0c0409185790d061a1431b863b19fa34146998d231a36056411092ad01aa149c25f40d5870e0e841d18d1f1a5603540a54067821a367201cc027024618e401c80671a2d00e601c8027024618e40338dde8073009c091863900723674033c297049e00f201cc0cd007203742c983010a1e009c091858d0d7e09bc17b86390c2e18dc31d8159022e496c8cd87250dc2060c0338541070e093c25f833d037e37149b440278246037431c86130c6e009c12582531fba1fec2d085f10bf2062c15284ab036e3afc1c180c1067a00840df86390c6e0cf42c2880504921e843d686830c721a1431d8daf0266216c31c81c1966606e60d18aae836f048c182800b0c72037431d87350b26006c018836d107a06d672e82d1037d062e06e85a1001617e472f818b1caa0e3468b418b824618e40138637067a07f42498e631bbe33fc2a28dae8247048c013889d0c6e0a8431c863b067a375472e80a727c606fc1668e4c8247227430b8123044e08941494123804e31dc09184af03160e741e5812710b1062e00586390d0a18ec72f8d17071e0e347288e5506ce0cac10b41238c7218dc091410d863a345a06ec10d01ba18dc01386390247414c154803d06f6377a06ec0dd021a048c06e816f8c22185c0b78305052905be30886170521048e31b82a508dd043631c86370c05037601382250c7218ec0e3801b005a014c257810d01ba00f467e87f91a09037625384af004e03741cf83010a1e18ec00386391b5e00f42a581210246356a06ec0270c7218dc19e40538c7218dc2d4400b81ba002a004c5130011002e0b78053064212c4005405380a6062c6188c271a762c2a0c5c00b0b46062c029800b036a167c58541b58016014c31b86b30b3e2a240d682bf150d068633686e6833318cc28981c282df167c005405382de002c2d1818b00a617440d340538382014c00585a3031605bc32281b70352002c2d181b9031601f42e181a10f3e06620d0c00b0b4606e414c8199833247da029c1a115b201f4029816f05b62bb2029c57903820afc029816f001618dc35a827d034201f456c8b05036a1bbc462918108fa272458041c388ae371a0e0c1c10ab6062a0e0c5a3001506de0db816f801610e4005816f162106de0e081a1036e13ac0058a3f15b2070c19d8f1c838706840058aed0b46062c0cc83230c8a480c9118829039e1f444cf41c18016168c0c5855f05a206841918590836f002c2d181a503150686005816f8b460cba06ec4a3001705bc00580dd038502e612d87528017002c0c580b902de062c04e8080801705bc317916525f207040d0876f0652170c61e807d22ca20143d091db011a0afc0058c2905e606dc68a41a182de032c2b681a1000e05bc005c00b045107060b79165100a15b431787970eee001c440812f02022efa0dbc47506d106be22b85130af60e6a0d0c18b035228fa0c9c2c913a505ee24f80a682df3a440fb8095151502e6035808081230244053866d193d02460538c9f0172167c5c780a7193e024464d40b9814e327c25880a7193e02e41478154817328740478179014e327c0b780b902ef0194711416f814e169c64f416d80d60272053c09d01d2029a09ac27b1805029e317801f014e001c8b2880502da04d4035877715322f0c5e081a302de05c62e181a682df222c562816f0e561784160884b02a105be12d8ac31ada115c0bb8aae82db1ddc03587f4826b459440280a7000e03a40358135000e18bc3bb8bc1205e05b406585c3139d05b64e685c7145904d63fa91b481d30b9c59581930341029e04e9165100a029c173852f0ca6247c0d040a78f0618bc1ee91610d1a1dac3bb409d803e004a037c39500de07b47eb403b81c604f200fc6b10a7a07f400f80a701d200ec04e40e9857a46c40438afe815f46ac8b240a783fa007c4dd927f132100ee2b580a70d7e0b8415e86b103fa143495681f0803f14cc00f812b11d605ba00fc6530076007c35886a51d82140407488eb015d03a62128530815f1404160884f0e5e03e4399403b803e253c01080e90d62230c01d84ff2342185430880af0d4a213c12683708077253c01080e915c6190c3c180c7163213d4493923e803f1e0c074894f004200ec54c84672816007c0b7813502561d7c5d585470b9e49ac21285f302da0efc34e8ce504d2250c5c7800723f900ee4a780e908ce502c1db80af17ea140415e801f0d6219bc462819d10a2021c4b0803b07ce12bca0d416f8a021ac427188cf09ca187423684250d4a0efc8d8884e82db331c55c8cc9136a30aa09cc167027105ae0da8ae8812b148c0b58287012905ae2d181bd05420a1c2cc85a502d648ec3ef81cb0b6e30e43d2416b81ee16942d18599050e001418d8005020e06d401f8b77170e10cc990415f842203ea0abc87701e905560af8be30b4600a6014801317d100a60aa816d02be00a45f1415582aa06cc0ab415582da023c5f581550a262f7c338816b17d2057c5f18edb01ed05560b58be917d605545a680fc82d7168c0b5416d850e05ae5f1815f83522bc20abcbe3034a29b20aacaf10b3206a45f1415385ce195406085df0e1a0f2a07ad003050e00a400985a3219e) (ReplayFast.packedGroup 6 0x359c0388ac90b8e337a038c5131021019e39c8ccd15723af4968881103ea131486c40538b0a0aaa027c4a5004e07f428682bd009a00ec010801f0d721a2454480390dce04cc72e81bf08ae13bc2c28ddb271a201496687ad0256135c2d78190809b1de401dc02115c600ec00f8b4b0b0a201439c804d1492065403e404d804e1ae400f80211696161497c8ae30576093c27d8039009a294c96f404d8c5e2c644938a9c8077007c5a585851006459c4028739018e007c5a5807d00760654524403b804e0af435c824f08862a2401cc03b0b46013401c8bef007201340d48af2809b014c026800b00ce00ec251800700e2013c2d18099190e020c599834504b24e5204cc30b096a00ea038c03b0b46026402181a9144101660eb800a80a7014c01d81a102e9014e01d85a318ce06a458a404f8076168c029803b009a013c19d800b02ea01645998b151a1a1f543be8071164612a4085892f02fd016601d804d009e0cec0ba800b04b606a46338071190e307c1a2939509622882029c03b00b2167c65981a91669013e01c8af3007606a4057403980a600ec02780388117001c23c404f804e00ec027808b00a60bdc05082c9034a29141bb807d075e167c8f88c8d10f50286185805300fa00ec2d3805100162c8c00384c8813312c401d40538352014a038c4a30075014e0298067895200ea029c1a300a60164033803b155e01442588007190e01c4510406780ce00ea02cc5a30075014e5568095195501362d3803b8132016401d808b014e055c0268b9922ca20143f1873910ee2abc59980a10d5a32d40ed85c70ac6347435e85ba809b00ec04c808b014e21dc0ab804d093e014a026c03b0132022c053887702ae06b402640a18076022c04c80a710ee02840978ab1035a2cd2050c03b01160264053887702ae03545998bef155e32cc8b2872b100a203c16087390ed223fc17d40598132035413780128077026406a8013013200ec05080cb00b2459440287cf01920cfc0f587e3046624541d283d11b4603f2050c68b036600ec02c81db013203545f78eb5166500ee050803b057e02648b288050e72476c06a80dd25e203e44c880f717de02ac283819281bb028401d8059013203545998af30a460a1c58a817d0b8a23ca050c03b057e016404c9165100a1f8c3e7863f01aa362c05080dd162a2bcc9fa8ff72852002c59184b302f9037602c809922ca20143e780c9067e170c2b0873923b6200c31f90d9198a13ac0c980dc814301642e1810d013218fc8b288050fc600ec6c580d5236a044405084b72311044604c91b509d600ec15f805922ca203c3b4880322ce201439c91db1a4e19945d0888d11e6064c0ae821501a61754459814e821b00ec15f809922ca201439c91db01aa010c4fd8351032500ee06a8a6f00b202643458ba10ba22ac408688f30b3a00ea086caad050e0c2c5574059821a016406a811114de06b45794111821a016408881a9148904464718098821b1a2c5ca805903810416290807c80b302648b2880f0ed2200c8b3880b0f7e201439c826f0c7e0414693866517422234069815d0472085420b851f00b1041606a8bf280b30b24a0e82b50c16098c13081310e3a1c6c3c38105023a176c02c8582809b2acc04c9165100a1f3c55780c9067e15848ed868b014e01344918a9123fe4bc207ec1a51521037606a809902aa0b5c5e840d5813207f406e809901aa459440287e3003e022c31f8d8b034d037618580d58132007c5ca8099003e022c15e80d50a0e07042c288051a420b040f18b3281ab2ccc0dc8099003e022c055c099196a1614757880501f21ce40558c671906171486c40cd8b0a201439c8eaf195a3cb204ccb39019a0262068c3470966002a066c0951672068c55a40af8b462fba041c5a31731019e2d3800a80a729140658b32807719cc1a7914c8073168c5994027807200ec1d1803b00ce143c01386850cfa17f42d085cf2476080c31c86370c760cf405380fd037d00ee0578d17015e019c31d8637019a348c00580531a3e0e24695855319fa17bc6998415004e344410a84bf0236049c682803b19f1014e02986390c760d9c05780cd1a46034467983c700b2009c68880670a1e18e4342867d0c6e18ec105803901060cf437280a70b1a06fc69992df104618fc20a80071b5e050472b40d18c7218ec1b380271a2219f41f985fd0b1a2282066c49300cd02be03384930016019c28786390c6e18ec06880cd071e0e2c4b88e8b0aa6001c05783fa819b002c31c863b06ce019c0138637019a38f473c85530bde379c25f8e850236085420a8da5027a394407181271aed0346005802701aa03441c580dc81ab035401380dd83aa38fa06ac00b071a0354223802701b90356005838d004e035406ec1d51c89035622580670c6e18ec31c86830626184c30885ef01aa14941e48231022103561f9806700160e34287863b000e009c31c86850c6e082c19e8daf219206fa033c6150c22127403386390c6e3fec01c40d1804e075471e40678746019a066ce791cfe0e3468f4067804e19f42fe86390c2218dc30a89110602162c2d44039807207544504039804e34440e88dfc804f00e4013816f024500e609182f701ba15e42c685930072046c76f8067060a03540668de91bea36346f1811f044205946b0810d070e0e841d18de71bde)))) (q (q (ReplayFast.packedGroup 6 0x7c8b288050fc64be432a800d0c5e359c3bb803912aa118429c8163010a0d8406083550f8e021c5b68943074a157403b8ac5149216e494c85cf01f24eec21a833680ef459440287e30346270403e4049a2ca2014006862f15321ddc27a8736808303d405340238d6e01da006c02300a20032011c22900f6459440287a1014e012432e8083001602e401c93a302aa008c02080c519f6318a062d16512362012011c07b22ca20143d08083001602e401c93a302aa029c0068049057e1ce48ed92f90c5e141c0118b130326318a05cc0830016012405c81a9018902e602480b922ca20143e780c90cba003415f80dd00824594402891b18bd02e6041800b22ca20143e787f1034d020e2538007009205c49c681a9014e063203dc1fd009300342a1804880ef459440787690cca43545d04049a2ca20143f187cf001a01f42e183cc801b00340d3402181de00e2006c00d003e15b40df800d22ca20143e780c9067e1f8c0fe802101da032a010c07b007245942e192f90ada18bc024800d0042459440287cf03fa032419f850d07fe0af435c819d024201ec22391ad1b46063c11191910846359406185d10df64b8c42180771dc501ee041800c80770c34446812b0a1e131426c8038801b15b400681a90fe9003603d8e930076040c3178777000e459440180b923b61f3c00680d102224bc45698aab08ee0322006c03b088e06a400640b98c5e302c53d8a3d14ee05543bb863f0171040e0658e93035a00ec3f187cf001a01f4064833f01db368c1d2891480f7197409784a100f603b4065407b893e01ea068c03b01a2294203dc03b0ada06a451e8a510fea040a01dd16525f23a4c3e7856d0c5e029c285803b220e00e403d8a990eee008c45581ad10e901ee039802b22c23ca4065833f0192225201dc22900763a4c0b8807a8203021c5b6407b87ba032c053812f0f9e01ec19f90850125021628580d508c20bf429c814506c501ee0648aca8077459497c8e9323b615b432e862f153200ec2188a9d00721e0c042807a807715b454c80a7025e00ec0808a41093e032a081c8f30259034608b811114790036006812f02062c845288b5101a2478a081c103096618fc00583470335003608b800d15de2c841648112801b1e2400681551dca0d2c00588390b422be2006c109001a1d9a084c109271a13dc521411185920442084d165271a201440184f70f9e459c45682c9111a19945d08d270222105c120823b02ba1134084800b0f0e34349fa85da822f17242e58a410b96459440191670a0e1adc2238a3d14a20c9444641138b0a203c3b49325148104469c6882309d64f6a072c26f135e2f72069d1b5183e06a411b40858f0604b412d80f90c6a1304069801f014e459423882fd100a0cfc3e7873902222ae46648bf90b8e3cb466082c70eee04ac0728131010a1c7c1e384f8822306b40648abc81a704b455f80b7835a01a2042c1b105f900ce15e803280cf12a428380b7057a1e140888085248e1aec0f582f7054a093c49a83990186100c03386df0b0e107c37783bb01a6057a088c5070dce019a05bc4bd096e12ec0de81fb016e07f412240b7837a12ec25b81fb06ce02da079c1fd00d206a47fa40b78de602ba034c06901e6047a034c33d1692096c034811d000501a605b8069007203cc60282971692129464f87a901f204a205bc13319c22ebc168864719962d2412d863501e6301404184a5007202dc64f819911c2209c39c8d1d0b623372079cb490266044467080f30245044609982f70a3a18d403480390a0e044c08b84ef0221044e09982f70a3a044c091413d80720b04356875482670a8c09980031692096c08ec06900724a2c08e4133894a327c034803908ae1ab432984ab199604cc63c8bf119ba27c44fc880722f2263c005850f0f82168435085cf124104ce5a484d30247068c56340698a02020c6028bf11692048c0998c7900d21474151811700a213dc64f4069826631e40918249010630145a48bf10a02269c34587830a661534034812b09ea096c151813d23260b0407c87550d5214b442641338246020c6028b4917e21404099868b0f0614cc2a680690256245c09ec11711b6001c0bc912c82672d240418c050a3a0f8c15141239aaa020c6028671057e03343568ce1015e03ca08bc25b2306045c33a92950e8e0ac44e981ed057e2b1a090c6b90099043635c810c823f301435d82a3021a07ec4fc86bb03f6141c033824f1b9a1bda08ec051193d044624f8c9e81e70b2415f8051000e04445a489f101e504461648110822f18d440a411588ae13cc0b9411387c6015a088c3e31691043615f80cc81fb14041bc814880db01b49784027804e0cd207bc0270bd903be013827c81bb009c51340d5804e27fa066c027151102be01383768157009c1d840a1804e1dc204cc0271d7101c601380ee80cf009c7234053804e47aa027c0270bf5013601386888093359c6d7403b952e06b458d40138026002c01d804d009e019c010801f00922ec45188b411941012601082bd009228744e68d87142e14340668a2c809318fc010808300723b3c5c78d0b01f2014c038804880a700845c782bd003e014c40287390a0e25440a64083804e05a2033c49f0042007c398804d00ce2ec48d48a5f2719019e010803b009a1cc401c801f00a6201497c862f00ce) (q (ReplayFast.packedGroup 6 0x166400680bd0bfa007451b82d3034a020a00ec6ad0bc2167c05e85fd087e1cac22588350b32003400c82e305ce0a840378205035201da00cc72b017a178435680730b3e00640a885fd146e0fa41718231045a0a8402d8008803301cc395875f044e03641e44011825623a2007c4330015000e03380330d72116c001800f085e01440de80ed021a00e4005800d001203243ea878d0f4e09b49d180d0801f093c35c800f059e0aec001893d003a08ac0de80510066116c1b3810d0236002c2fe873b00ea16a4093858b0ef615cc6e686f5006e0fbc07180cf04221ca409c400f80a212fc001c00903f616840808003049e2654220844f003e004400781bd001a0aec01d8cc30fb20062008d277002100ee08081a90205007e93b80c31a41000e2d082bb049e06f435c82f703d6173c00f8d21046a0b3c4f6803b000623442f584030852082c76f8051006601340a381430176159c06b8041041e03ec6b781d31ae5010600680f3119100ee690823524ee00ec05480ad117500ee2d08d21049e1ae41678297037a00342e782bb0202330c3ec92771736179c0078019933e0064083401fa4ee11042278b9b1a4100660de81a90019002601d80510032007c00481b301b9002600f800900720124053801900da140415f80e7020a03ba00fc03b014601f400c806d0092029c16483e3017213dc29540098146015c00484ef0c66006402480a700da007c0428815252a01f416488ff2305007e00c806d098213bc02480a700fa0b2402480a702c2007c05c4009803201b402b809d014613bc02080dd001203ba02bc07d00ae02141438069835a003202bc0a309de18cc00c8049014e01b416482bf0a0e015c40a8675252a1d1c4e9807c80af00640368049014e0b2402b83e300f900360068068820f00340b54057801a015a001c00d0005040e006820c8203003408340fd801a0cf2078c00d087903be00689f081db003412240dd801a355206ac00d1295034e006899881a3003463040cb801a2e1a062c00d153503060068b1e8173003463f40b7801a2f6a05ac00d15f902c60068ae88157003459640a7801a3032051c00d194902760068cd4812f00345544093801a2afa046c00d14f102160068ad08107003444c407f801a2d5a03dc00d14c901de0068a4e80db00346744049801a012401c803b003233a435c81bd049e01a4318806700663c3c22d8cd5194a481c63f89f1069601f412f848d000624f45dc4049821a00ea020c0190365007e00686330032335467480391b1e045200cc00d00fa00640358069035a03a45684019801a010403e85370032025400f4019801a00640208c0d00fa01a40d68ad109a627c42954019801a01f400c801f83462b4200cc00d003e01046068cd500fa006427a8bb9068631fa020c00d007626e4329824f1a4202d441985b4807700346458ad0805f0af4011c50d01a9007e143800d00fa007c05b8ad0803f19bc0574019801a007c66a801909da04f200fc00d13720f7200cc00d19aa01f400c801f01d200340358d54803f003403e852b15a201ac05b4019801a13ac00384ed094a00e4001854d02f23522009c02d003200bc058400d803e06cc01181fd00460af40098067003e02ac67f850f001a208c1608935014635ac6b286f1055a0f02006c00d12c9008e0209165100a1ce48ed8013003e0034011803b00da01fc5a5403b801a007c009804100460afc8b288050e72476c283803b124e155c0c981348077003400f803922ca200c8b388050e724be43178777153a034c5ea8c7b00762c62011c00d22ca203c3b4880512ca01240788023158a2924223849f1f52307c86c4041801a007c0098671015e010415e89650982459440787691006459c2a0800d009219945d0904d111a03c411e8243082e0574443813e80930034539404181ba004e02482bf003e003403d801322ca20148ed87390082333404b806d00ee07f4275819317f101fe8b288050e72476c006806d0bae2bda020d165100a012400f800d0c5e020c0fe804100fd020e03d801300920afc00f808d10e214343c282b910c20f84132829280f7012400f800d00f6020c250808d132214342228785080203e419f9165100a1e842408be30bae3282041c07b0092007c0fe916500822014006862f00ff01fc60182f917a901fe8b28805001a18bc3bb855722ca201439c91db057e00341648da7007214040c9892680830034339804080f7012400f800d199a16144028803101e1ce48b3876900f607f403b8bf9000e00ec063407b801a02341b88785047224ca03bc01f001a333431f837f247d012600f862f0092001c03d9165100a01dc3bb407b8092001c00f81fd0d7203bc01c9165236a20144068bc10f421eb43e18daf035e06fa024c50b001a007c317916510064be48b38daf00921ae415e8731024200e46b387f503462b245628443135635ac2d686f0809336bc00f804900ef1fd45e19165100a1ce400681a304b62b24562807f2839012600f8dd5001a23cc4b2404189ea43ec4798bd4803f029c00f816d10ee05ec6d7401f814e21dc020801f0fea068c020801f0fea029c024809d001a4a6407c818500f6020c0568077252d020e006888b012501ee4458101012501de05384a122ca201439c865d00ee0b0445a4077a5de04ac07e401f814e012404e82e70d5a) (ReplayFast.packedGroup 6 0xd9a004c037001e008400d8c6d0bf2004402880150dce0164013852900122eea00dc1cb039202fc4ac80311a0600d2004c00900c9003e28686e70092017c00d871318da015c00780150be2016a00dc015009e0084373803f0392006c016803100a201146cd82d9036a007202dc04f00b5007600e8f4a80b700145dd805d00b5018e0ea910c801f410451483f88013003c00480631711002600480e480d3002409b4067801228ea001c74d00050196004825080c700244d7405f8d2e000a02dc0090931015e00483ca80a7193c00140518c9a000a027c00905d901363368002809319a4001404580a60382020c2bf0bd1004600185a7000612c40088003001a39843348041057e116c1b38c850b3617a499140418006168c986803c802342fc0209031261a010c898804520e2038c0ac8c750e0a1bfc07f80110003067c000404180060124730930d008244c400680392082168c04f800680970e140068ee28093398402c804192322da400186670aea01c200cc0030cda0064711800b217500ee75280028013000c33680088073167c00140378952000a01ac38500b1002600180090dce05d2004c003006a046c2d1800d005e0d9c00a82bd0d6a1e7c0df8311062e365c11382530dce002401c80370a2636bc283804f235900e6249838100b1002600186b50dce002201bc0171ea900d600185a300661e7c01e40338962000a017c5a7000500ae7a581d52211000e0158015012a000a015c02101f9002615e800900990076890800b2245003602884a301fa1284251801c800f001c4774003801a06a400180fc80170e2c0054029871e002a011c05f0015007e031800a802f019400540118682002a004c5010071000602a8000800f15b43e94003800600240818101000e008c0d98bf10ee61edc0d9800d00a202ac2d087f10015001e0038671002e00e2001c003016a06cc5f8800d00fe008c0088039003e031c16480af1cee002401484f10afa03040ec85f111e900a61648777102a47dc7978827252a181c34c84cf1031007e0088039000602d40d98bf100fe008c164834c802300243388003016a06cc5f8800d00fe008c16480070eee205479791f7104e4a541d28010800f07ac057801f000d004634c86070a1e0044159401789de005a011c0090b8e17142e180770182148c0064021802a06ca00fc05100ed007600a8080802f01440554015803e005401180210b4e168c54c850d002e043c2518312802f007c01085a300462a642d380170d5a007469c9041013d007601085a70016005404d82e70c96168c00b866f003a03dc232801b05b10076010866d0b4e002c00f809b067e168c5388daf00461fd4325801d0d5a19bc01584b90052095c13580a10d3500ae3fa864b007a07bc2518bc080530084336801f0b46008c54c850d144619bc9be87f5002a19cc25c82f51782054c81380ad010e03e406f81491162087c26e8ff2804700842d18a710d5a19bc0118029011e3c3c6d74029804600842d385a3003a005c53886ad0cde00a422d8877012212c400581a900862c4c0448b28805300840118a710b4600a42518090805306a400e80230042169c00581a5148612e4021817902ed008e01085a700161ab453885a30cde008c22d82bf1b5a00e422b8471000e18cc3b784050a061e8c58c936f09620e5a011c01d14e2008432585a30d5a36bc01181ef096200f2011c0210b4e002c538801d0b4611c40038daf080a18cc52490130215008600f801500d603f200fc0e90029007600e801f002e0404356866f0042025422d8877001a02dc24a80288043005400e801f016a02340358068803f005417086bf0be2206a00ec01d003e09d400a401f803a21dc33786ad08b6169c005801f07220afc066803902aa115c00b8a7103522be457781f90115007e00e887702aa1ab415f80cd0072168c57b84b11a7627f200ec015051e168c6ea40198cda42f200ac0190c96005c356866f0b4e2cac0158027003a123c35080150016168c33685ef003e075a00ac0190c960054356802b0cde005c2d38b2b004e007424786a108d2002c01185a3057e0a7c01085ef0096075a013c0270709007600c864b0d5a005c00e866d004231b2015c4b10031008e2518018804300540dd8018803f2da4800803c802b007c00c86ad0cda005200fc29d10cd007633780530355006600b86ad003237840cb8db6803300742698018803b006400b8101003e041c00e8004803f006400b8101034601ec075801d805e0a8200cc0170202006406080cb003a03ac15080030346031200ec0170cad006600c80950b4a002c53880f50012005c35684cd0392007401081a30126007c04b4021802e040400c809501ea13340e485a500161ab43298663001229c4063810701e202ac21990d1100e071466b8038803f201c010401d812a005c08082a1000a041c0d180eb00f5006600b8101001a2fc42e480fd0006007c0d480b113e602d200bc0190d5a178400b8599003a17f43af8a710b42188c06d80a5017a00d200fca710d5a19bc7878006803b167c07e40178b422cac00b85990b3e02f441680fc802f002c00c8a71002e00ac03c80a50166114c27480390b3e1664069800901aa00341b5843324010066356866f08b61cac00e822700321784356802306060f2c63b8985043d007635685e10b3e))) (q (ReplayFast.packedGroup 3 0x3e0068021005e26441b3400b932200f2000c033005e003403080170046002c00880290042000402c901903a200f40208004800300cc021802f0926000c514804b070a41ac899902d0632059c0718000801717e42f78021005e007c00b8033001a006c031801900162da40074019803e005c004826f03c231b448380252476038c644821b00c610541b7813b0056006480c902a803700242fc85ef006600bc006826f092641046cd80311dc6006c01281e118da241c644902b01c600ac1b78417082244fa00dc00900a62184148861f0515003e7a681d52215000e00480bf00ce000a004c039005e003c0108009001a) (q (ReplayFast.packedGroup 2 0xe1418c8f4d1dce3d54766804700aa059c07181190e0a04940c38189000a48ec7994007801600840008033001e00f40108033005e003415f86e71e9a016401d80070bf20264343400f80160084000802f00b217e46368f0d247636ac034400b8012004c0108001006600bc006891906ce002c00780691e19) (ReplayFast.packedGroup 1 0x9a005401b8039000200cc017800b000e124c00286e700050016004826f0096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41331 : (runProg 6 (evenMask 217) (s41331,get4 s41331 0) p41331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h18 h20 h28 h29 h30 h64 h68 h75 h78 h80 h84 h90 h93 h107 h108 h116 h117 h118 h120
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u82 := (R u18 Z864 18)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s41331 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R (R Z7072 u28 28) u80 80),(R u1 Z4 1)⟩,⟨Z1116,Z4836,Z1116,Z1116⟩,⟨(R Z1976 u118 118),Z5637,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2936 57),(R Z6410 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z270,Z4226,(R Z7273 u75 75),Z270⟩,⟨Z1372,Z5250,Z1372,Z1372⟩,⟨(R Z2162 u44 44),(R Z5749 u117 117),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3203 126),Z6612,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z464,Z4426,(R Z7646 u28 28),Z464⟩,⟨Z1633,(R Z5352 u90 90),Z1633,Z1633⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z5966 u68 68),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3415,(R Z6772 u68 68),Z3415,Z3415⟩⟩,⟨⟨(R Z782 u14 14),Z4643,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u107 Z1805 107),Z5458,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2635 u52 52),Z6150,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3663,(R Z6882 u68 68),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3879,Z7120,(R u65 Z25 65)⟩,⟨(R u7 Z1149 7),Z4877,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),Z5664,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2958 121),(R Z6454 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4262 u90 90),(R Z7359 u28 28),(R u7 Z315 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5270,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5778,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3258,Z6686,Z3258,Z3258⟩⟩,⟨⟨Z551,Z4486,(R Z7733 u28 28),Z551⟩,⟨(R u1 Z1672 1),(R Z5372 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2428 107),(R Z6000 u68 68),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3469,(R (R Z6808 u28 28) u68 68),Z3469,Z3469⟩⟩,⟨⟨(R u18 Z873 18),(R Z4679 u117 117),(R u18 Z873 18),(R u18 Z873 18)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5487,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6198 u75 75),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3708,(R (R Z6902 u75 75) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3983,(R Z7179 u75 75),(R u1 Z42 1)⟩,⟨Z1196,(R Z5197 u90 90),Z1196,Z1196⟩,⟨(R u120 Z2062 120),Z5692,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3020 57),Z6508,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4291 u90 90),(R (R Z7450 u28 28) u80 80),(R u71 Z333 71)⟩,⟨Z1553,Z5297,Z1553,Z1553⟩,⟨Z2295,(R Z5833 u117 117),Z2295,Z2295⟩,⟨Z3319,(R Z6730 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z686 78),Z4530,(R Z7758 u28 28),(R u78 Z686 78)⟩,⟨Z1714,(R (R Z5399 u90 90) u117 117),Z1714,Z1714⟩,⟨Z2454,(R Z6044 u80 80),Z2454,Z2454⟩,⟨Z3564,(R Z6832 u68 68),Z3564,Z3564⟩⟩,⟨⟨Z958,Z4730,Z958,Z958⟩,⟨(R Z1921 u117 117),Z5590,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2745 u61 61),Z6252,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3756,(R Z6940 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4035 u117 117),(R (R Z7238 u28 28) u75 75),(R u20 Z158 20)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5217,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R u121 Z2115 121),Z5715,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6552 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z387,Z4324,(R Z7591 u28 28),Z387⟩,⟨Z1586,(R Z5320 u90 90),Z1586,Z1586⟩,⟨Z2342,Z5862,Z2342,Z2342⟩,⟨Z3355,(R (R Z6751 u68 68) u75 75),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z719 7),(R Z4574 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,Z5436,Z1756,Z1756⟩,⟨(R u57 Z2512 57),(R Z6110 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R Z6853 u68 68),Z3613,Z3613⟩⟩,⟨⟨Z1050,(R Z4792 u90 90),Z1050,Z1050⟩,⟨Z1949,Z5610,Z1949,Z1949⟩,⟨(R u120 Z2856 120),(R (R Z6312 u28 28) u80 80),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3801,(R Z6993 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,Z7095,(R u1 Z12 1)⟩,⟨(R (R Z1127 u82 82) u118 118),Z4842,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨(R u7 Z1986 7),Z5645,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),Z6420,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z290 78),Z4230,(R (R Z7297 u28 28) u80 80),(R u78 Z290 78)⟩,⟨Z1385,(R Z5254 u117 117),Z1385,Z1385⟩,⟨(R u108 Z2175 108),Z5763,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6632,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4455 u117 117),(R Z7688 u28 28),(R u78 Z479 78)⟩,⟨Z1643,(R Z5357 u90 90),Z1643,Z1643⟩,⟨(R u126 Z2391 126),(R Z5978 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,(R (R Z6780 u68 68) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u18 (R u1 Z817 1) 18),Z4648,(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨Z1819,Z5463,Z1819,Z1819⟩,⟨(R u116 Z2643 116),Z6168,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3672,Z6888,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,Z7127,(R u65 Z29 65)⟩,⟨(R u71 Z1165 71),(R Z4885 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R Z5668 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z6466,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4271 u90 90),Z7378,(R u71 Z320 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5275,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5788,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3263,(R (R Z6714 u68 68) u75 75),Z3263,Z3263⟩⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u80 80),Z4494,(R Z7738 u28 28),(R (R (R Z593 u68 68) u75 75) u80 80)⟩,⟨(R u1 Z1678 1),(R Z5377 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u107 Z2433 107),(R Z6008 u68 68),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3473,(R Z6812 u68 68),Z3473,Z3473⟩⟩,⟨⟨(R u20 (R u18 Z879 18) 20),Z4691,(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨Z1885,Z5493,Z1885,Z1885⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6206 u75 75),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3715,(R Z6909 u75 75),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3998,(R (R (R Z7192 u28 28) u75 75) u80 80),(R u65 Z66 65)⟩,⟨(R u120 Z1212 120),(R Z5202 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2071,Z5697,Z2071,Z2071⟩,⟨(R u57 Z3033 57),Z6524,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4297 u90 90) u117 117),(R Z7465 u80 80),(R u7 Z337 7)⟩,⟨(R u29 Z1557 29),Z5302,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2304,(R Z5839 u117 117),Z2304,Z2304⟩,⟨Z3323,(R Z6735 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4547,Z7771,(R (R u78 Z699 78) u80 80)⟩,⟨Z1726,(R Z5406 u90 90),Z1726,Z1726⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6062 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3572,(R Z6838 u68 68),Z3572,Z3572⟩⟩,⟨⟨(R Z967 u84 84),Z4771,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1925,(R Z5594 u117 117),Z1925,Z1925⟩,⟨(R u62 Z2789 62),Z6264,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3762,Z6964,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z194,(R Z4190 u90 90),(R (R Z7248 u28 28) u75 75),Z194⟩,⟨(R (R Z1282 u90 90) u93 93),Z5235,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5728 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z6568 u28 28),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4340,Z7598,(R u1 Z398 1)⟩,⟨Z1598,(R Z5325 u90 90),Z1598,Z1598⟩,⟨Z2347,(R Z5871 u117 117),Z2347,Z2347⟩,⟨Z3375,(R (R Z6756 u68 68) u75 75),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),Z4584,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1760,Z5441,Z1760,Z1760⟩,⟨(R u121 Z2547 121),Z6122,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,(R Z6858 u68 68),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z4797 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1954,Z5615,Z1954,Z1954⟩,⟨(R u120 Z2860 120),(R Z6322 u80 80),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3809,Z7016,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,Z7099,(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),Z4847,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z5652,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),Z6428,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4236,(R Z7333 u28 28),(R u7 Z302 7)⟩,⟨(R Z1391 u75 75),Z5260,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5768,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3231,Z6650,Z3231,Z3231⟩⟩,⟨⟨Z514,Z4466,(R Z7694 u28 28),Z514⟩,⟨(R Z1655 u80 80),(R Z5362 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2403,(R Z5986 u68 68),Z2403,Z2403⟩,⟨Z3434,(R (R Z6785 u68 68) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R u1 Z828 1),Z4655,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5469 u117 117),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2648 116),(R Z6182 u75 75),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3690,Z6892,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3895,(R Z7132 u28 28),(R u65 Z33 65)⟩,⟨(R u71 Z1172 71),Z4893,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2035,Z5682,Z2035,Z2035⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6476,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4276 u90 90),(R Z7416 u80 80),(R u71 Z325 71)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5287,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5822,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 Z3294 126),(R Z6719 u68 68),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4508,(R Z7743 u28 28),(R Z621 u14 14)⟩,⟨(R u65 Z1695 65),(R Z5390 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2438 107),(R Z6020 u68 68),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3512,(R Z6818 u68 68),Z3512,Z3512⟩⟩,⟨⟨(R u20 Z919 20),Z4703,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1897,Z5498,Z1897,Z1897⟩,⟨Z2726,(R Z6216 u75 75),Z2726,Z2726⟩,⟨Z3738,Z6920,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,Z4018,(R (R Z7199 u75 75) u80 80),Z88⟩,⟨(R u120 Z1224 120),(R Z5207 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2076 120),(R Z5703 u117 117),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3055 121),(R Z6538 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4306 u90 90),Z7573,(R u7 Z341 7)⟩,⟨(R u29 Z1566 29),(R Z5308 u117 117),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2316 u61 61),Z5845,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3328,(R Z6740 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z703 78),Z4558,Z7803,(R u78 Z703 78)⟩,⟨Z1738,(R Z5411 u90 90),Z1738,Z1738⟩,⟨(R u108 Z2481 108),Z6077,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3589,(R (R Z6842 u28 28) u68 68),Z3589,Z3589⟩⟩,⟨⟨(R u20 (R u18 Z973 18) 20),Z4782,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z1929,Z5600,Z1929,Z1929⟩,⟨Z2836,Z6284,Z2836,Z2836⟩,⟨Z3778,Z6973,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4206,(R (R Z7252 u28 28) u75 75),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1355,Z5240,Z1355,Z1355⟩,⟨Z2136,(R Z5734 u117 117),Z2136,Z2136⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6582,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4351,Z7609,(R u65 Z422 65)⟩,⟨(R Z1603 u93 93),(R Z5342 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u62 Z2356 62),Z5918,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,(R (R Z6761 u68 68) u75 75),Z3382,Z3382⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z4624,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1764,Z5447,Z1764,Z1764⟩,⟨(R u18 Z2570 18),(R Z6132 u28 28),(R u18 Z2570 18),(R u18 Z2570 18)⟩,⟨Z3644,(R Z6864 u68 68),Z3644,Z3644⟩⟩,⟨⟨Z1080,Z4806,Z1080,Z1080⟩,⟨Z1961,Z5627,Z1961,Z1961⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6332 u80 80),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3824,(R Z7037 u75 75),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,Z7104,(R u65 Z21 65)⟩,⟨(R u7 Z1143 7),(R Z4855 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),Z5658,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2954 121),Z6440,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4248,Z7338,(R u7 Z308 7)⟩,⟨Z1427,(R Z5264 u117 117),Z1427,Z1427⟩,⟨(R u107 Z2226 107),Z5773,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6664,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4474,Z7707,(R Z519 u43 43)⟩,⟨Z1659,(R Z5367 u90 90),Z1659,Z1659⟩,⟨(R Z2423 u43 43),(R (R Z5992 u28 28) u68 68),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3445,(R (R Z6790 u68 68) u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z854 65),Z4668,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1847 116),Z5482,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6190 u75 75),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3696,Z6896,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3935,Z7153,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1182,Z4903,Z1182,Z1182⟩,⟨(R Z2053 u56 56),Z5687,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6496 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4284 u90 90),(R (R Z7444 u28 28) u80 80),(R u71 Z329 71)⟩,⟨(R (R u29 Z1473 29) u61 61),Z5292,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R u108 Z2284 108),Z5827,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6724 u68 68),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4516,(R Z7749 u28 28),(R Z651 u93 93)⟩,⟨(R u65 Z1703 65),(R Z5395 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2443,Z6032,Z2443,Z2443⟩,⟨Z3522,(R Z6824 u68 68),Z3522,Z3522⟩⟩,⟨⟨Z930,(R Z4716 u117 117),Z930,Z930⟩,⟨Z1908,(R Z5504 u117 117),Z1908,Z1908⟩,⟨(R Z2740 u61 61),(R Z6236 u80 80),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3750,Z6927,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4026,(R Z7220 u75 75),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1239 57),Z5212,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2091 57),Z5710,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3059 121),(R Z6546 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4311 u90 90),Z7583,(R u71 Z363 71)⟩,⟨Z1572,(R Z5315 u90 90),Z1572,Z1572⟩,⟨Z2330,Z5852,Z2330,Z2330⟩,⟨Z3341,(R Z6745 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),Z4566,Z7824,(R u7 Z710 7)⟩,⟨Z1746,Z5431,Z1746,Z1746⟩,⟨(R u108 Z2497 108),Z6092,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3595,(R Z6848 u68 68),Z3595,Z3595⟩⟩,⟨⟨Z1023,(R Z4787 u90 90),Z1023,Z1023⟩,⟨Z1936,(R Z5604 u117 117),Z1936,Z1936⟩,⟨Z2842,(R Z6302 u80 80),Z2842,Z2842⟩,⟨Z3786,Z6983,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4216,(R Z7265 u75 75),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1364 u28 28),Z5245,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2157 u44 44),Z5741,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3198 126),Z6602,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z440,Z4364,Z7618,Z440⟩,⟨Z1614,(R Z5347 u90 90),Z1614,Z1614⟩,⟨(R Z2370 u14 14),(R Z5958 u68 68),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3388,(R Z6767 u68 68),Z3388,Z3388⟩⟩,⟨⟨Z777,Z4631,Z777,Z777⟩,⟨(R Z1787 u43 43),Z5453,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2613,Z6142,Z2613,Z2613⟩,⟨Z3654,(R Z6871 u68 68),Z3654,Z3654⟩⟩,⟨⟨(R u18 Z1089 18),Z4826,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R Z1971 u118 118),Z5632,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6402,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3835,(R Z7046 u75 75),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R Z7075 u80 80),(R u1 Z5 1)⟩,⟨(R (R Z1124 u82 82) u118 118),Z4838,(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨Z1977,(R Z5639 u117 117),Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R Z6412 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z273 u14 14),Z4227,(R Z7278 u75 75),(R Z273 u14 14)⟩,⟨Z1374,Z5251,Z1374,Z1374⟩,⟨(R u108 Z2164 108),Z5752,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3205 126),Z6620,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z467 78),Z4439,(R Z7649 u28 28),(R u78 Z467 78)⟩,⟨Z1634,(R Z5353 u90 90),Z1634,Z1634⟩,⟨(R u126 Z2386 126),(R Z5968 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,(R Z6773 u68 68),Z3422,Z3422⟩⟩,⟨⟨Z783,Z4644,Z783,Z783⟩,⟨(R u107 Z1808 107),Z5459,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2637 u52 52),Z6152,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3666,(R Z6884 u75 75),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3880,Z7121,(R u65 Z26 65)⟩,⟨(R u71 Z1158 71),(R Z4879 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),Z5665,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),(R Z6456 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4263 u90 90),(R Z7361 u28 28),(R u7 Z317 7)⟩,⟨(R Z1443 u90 90),Z5271,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5781,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3259,Z6688,Z3259,Z3259⟩⟩,⟨⟨Z557,Z4488,(R Z7734 u28 28),Z557⟩,⟨(R u1 Z1674 1),(R Z5374 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2430,(R Z6002 u68 68),Z2430,Z2430⟩,⟨Z3470,(R Z6809 u68 68),Z3470,Z3470⟩⟩,⟨⟨(R u20 (R u18 Z875 18) 20),Z4686,(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5488,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6200 u75 75),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3710,(R Z6904 u75 75),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z3986 u90 90),(R Z7185 u75 75),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u20 Z1199 20),(R Z5198 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u120 Z2064 120),Z5693,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3022 57),Z6512,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z334,(R Z4292 u90 90),(R (R Z7452 u28 28) u80 80),Z334⟩,⟨(R u29 Z1554 29),Z5298,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2297,(R Z5834 u117 117),Z2297,Z2297⟩,⟨Z3320,(R (R Z6731 u68 68) u75 75),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z687 78),Z4535,(R Z7762 u28 28),(R u78 Z687 78)⟩,⟨Z1720,(R Z5401 u90 90),Z1720,Z1720⟩,⟨Z2458,Z6050,Z2458,Z2458⟩,⟨Z3566,(R Z6833 u68 68),Z3566,Z3566⟩⟩,⟨⟨Z961,Z4731,Z961,Z961⟩,⟨(R Z1922 u117 117),Z5591,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2777 62),(R Z6254 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3757,Z6960,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4042,(R Z7240 u75 75),(R u20 Z160 20)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5218 u117 117),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u121 Z2117 121),Z5716,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6558 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4328,(R Z7592 u28 28),(R u1 Z389 1)⟩,⟨Z1588,(R Z5321 u90 90),Z1588,Z1588⟩,⟨Z2344,(R Z5864 u117 117),Z2344,Z2344⟩,⟨Z3359,(R (R Z6752 u68 68) u75 75),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R Z4575 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,Z5437,Z1757,Z1757⟩,⟨(R u57 Z2518 57),(R Z6112 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,(R Z6855 u68 68),Z3614,Z3614⟩⟩,⟨⟨(R Z1072 u117 117),(R Z4793 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1950,Z5611,Z1950,Z1950⟩,⟨(R u120 Z2857 120),(R Z6314 u80 80),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3803,(R Z6995 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,Z7096,(R u1 Z13 1)⟩,⟨(R (R Z1128 u82 82) u118 118),Z4843,(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨(R u7 Z1987 7),Z5646,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),Z6422,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z291 78),Z4232,Z7320,(R u78 Z291 78)⟩,⟨(R Z1388 u75 75),Z5256,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u108 Z2177 108),(R Z5764 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3211,Z6634,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z484 78),(R Z4456 u117 117),(R Z7689 u28 28),(R u78 Z484 78)⟩,⟨Z1650,(R Z5358 u90 90),Z1650,Z1650⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z5980 u68 68),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3428,(R (R Z6782 u68 68) u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z823 1),Z4650,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,Z5465,Z1822,Z1822⟩,⟨(R u116 Z2645 116),(R Z6172 u75 75),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3675,Z6889,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R Z7128 u28 28),(R u65 Z30 65)⟩,⟨(R u71 Z1167 71),Z4887,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z5670,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z6468,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4272 u90 90),(R Z7412 u80 80),(R u71 Z321 71)⟩,⟨(R u29 Z1458 29),Z5276,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5817,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 Z3291 126),(R Z6715 u68 68),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z599,(R Z4498 u117 117),(R Z7740 u28 28),Z599⟩,⟨(R u65 Z1689 65),(R (R Z5378 u90 90) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2434 107),(R Z6010 u68 68),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3501,(R Z6813 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u18 Z881 18),(R Z4694 u117 117),(R u18 Z881 18),(R u18 Z881 18)⟩,⟨Z1893,Z5494,Z1893,Z1893⟩,⟨Z2722,(R Z6208 u75 75),Z2722,Z2722⟩,⟨Z3733,(R Z6911 u75 75),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4002,(R (R Z7194 u75 75) u80 80),(R u65 Z68 65)⟩,⟨(R u120 Z1217 120),(R Z5203 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2072 120),(R Z5698 u117 117),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z3045 121),Z6532,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4298 u90 90) u117 117),(R Z7469 u80 80),(R u7 Z338 7)⟩,⟨Z1558,(R Z5303 u117 117),Z1558,Z1558⟩,⟨Z2306,Z5841,Z2306,Z2306⟩,⟨Z3324,(R Z6737 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4548,Z7777,(R (R u78 Z700 78) u80 80)⟩,⟨Z1729,(R Z5407 u90 90),Z1729,Z1729⟩,⟨(R (R Z2477 u44 44) u64 64),Z6068,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3574,(R (R Z6839 u28 28) u68 68),Z3574,Z3574⟩⟩,⟨⟨(R Z968 u84 84),Z4772,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1926,Z5596,Z1926,Z1926⟩,⟨(R u62 Z2790 62),Z6268,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3763,Z6965,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4192 u90 90),(R (R Z7249 u28 28) u75 75),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u18 Z1296 18),Z5236,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5730,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u108 Z3116 108),Z6572,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u1 Z405 1),Z4344,Z7605,(R u1 Z405 1)⟩,⟨(R Z1600 u93 93),(R Z5326 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2348,(R Z5874 u68 68),Z2348,Z2348⟩,⟨Z3376,(R (R Z6757 u68 68) u75 75),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z745 71),Z4586,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1761,Z5443,Z1761,Z1761⟩,⟨(R u121 Z2548 121),Z6124,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R Z6860 u68 68),Z3620,Z3620⟩⟩,⟨⟨Z1076,(R Z4798 u90 90),Z1076,Z1076⟩,⟨Z1955,Z5616,Z1955,Z1955⟩,⟨(R Z2877 u117 117),(R Z6324 u80 80),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3818,Z7022,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,Z7100,(R u1 Z18 1)⟩,⟨(R u7 Z1137 7),Z4848,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z5653,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),Z6430,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4238 u117 117),Z7335,(R u7 Z304 7)⟩,⟨(R Z1392 u75 75),Z5261,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5769,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6652,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4467,(R Z7696 u28 28),(R Z515 u43 43)⟩,⟨(R Z1656 u80 80),(R Z5363 u90 90),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2404,(R Z5988 u68 68),Z2404,Z2404⟩,⟨Z3437,(R (R Z6786 u68 68) u80 80),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z849 65),(R Z4660 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5471,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2649 116),(R Z6184 u75 75),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3691,Z6893,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3915,Z7138,(R u65 Z34 65)⟩,⟨(R u71 Z1174 71),Z4896,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,(R Z5683 u117 117),Z2041,Z2041⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6484,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4281 u90 90),(R Z7418 u80 80),(R u71 Z326 71)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5288 u117 117),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u108 Z2279 108),Z5823,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6720 u68 68),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u78 Z626 78),Z4510,(R Z7745 u28 28),(R u78 Z626 78)⟩,⟨(R u65 Z1698 65),(R Z5391 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2439 107),(R Z6026 u68 68),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3517,(R (R Z6819 u28 28) u68 68),Z3517,Z3517⟩⟩,⟨⟨(R u20 Z922 20),Z4704,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1898,(R Z5499 u117 117),Z1898,Z1898⟩,⟨Z2729,(R Z6224 u75 75),Z2729,Z2729⟩,⟨Z3739,Z6923,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4019,(R Z7216 u75 75),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1228 120),Z5209,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2078,(R Z5704 u117 117),Z2078,Z2078⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6540 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4307 u90 90),(R Z7578 u28 28),(R u7 Z342 7)⟩,⟨(R u29 Z1568 29),(R Z5309 u117 117),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2318 u61 61),Z5846,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3333,(R Z6741 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4559,Z7809,(R (R u78 Z704 78) u80 80)⟩,⟨Z1740,(R (R Z5413 u90 90) u117 117),Z1740,Z1740⟩,⟨(R u108 Z2485 108),Z6080,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3591,(R (R Z6843 u28 28) u68 68),Z3591,Z3591⟩⟩,⟨⟨(R u20 Z976 20),Z4783,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1930,Z5601,Z1930,Z1930⟩,⟨Z2837,Z6292,Z2837,Z2837⟩,⟨Z3780,Z6976,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4208,(R (R Z7254 u28 28) u75 75),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1358,Z5241,Z1358,Z1358⟩,⟨Z2141,Z5736,Z2141,Z2141⟩,⟨(R u62 Z3191 62),Z6584,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4355 u117 117),Z7611,(R u65 Z430 65)⟩,⟨Z1604,(R Z5344 u90 90),Z1604,Z1604⟩,⟨(R u62 Z2360 62),(R Z5954 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,(R (R Z6763 u68 68) u75 75),Z3384,Z3384⟩⟩,⟨⟨Z764,Z4627,Z764,Z764⟩,⟨Z1765,Z5448,Z1765,Z1765⟩,⟨(R Z2581 u52 52),Z6134,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3645,(R Z6866 u68 68),Z3645,Z3645⟩⟩,⟨⟨(R u18 Z1082 18),Z4807,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1963,(R Z5628 u117 117),Z1963,Z1963⟩,⟨(R u120 Z2914 120),(R Z6340 u80 80),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3825,(R Z7040 u75 75),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,Z7106,(R u65 Z22 65)⟩,⟨(R u7 Z1145 7),Z4857,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),(R Z5659 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2955 121),Z6446,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4251,Z7340,(R u7 Z309 7)⟩,⟨Z1430,Z5266,Z1430,Z1430⟩,⟨(R u107 Z2232 107),Z5774,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3246,Z6672,Z3246,Z3246⟩⟩,⟨⟨Z546,Z4476,Z7709,Z546⟩,⟨(R u1 Z1663 1),(R Z5368 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2425,(R Z5994 u68 68),Z2425,Z2425⟩,⟨Z3446,(R (R Z6792 u68 68) u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z856 65),Z4670,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1849 108),Z5483,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2694 116),(R Z6192 u75 75),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3703,Z6898,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3943,Z7166,(R u1 Z39 1)⟩,⟨Z1184,(R Z5193 u90 90),Z1184,Z1184⟩,⟨(R Z2054 u56 56),Z5688,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6500,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4286 u90 90),(R (R Z7445 u28 28) u80 80),(R u71 Z330 71)⟩,⟨(R u126 Z1541 126),Z5293,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2286 108),(R Z5828 u117 117),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u126 Z3306 126),(R Z6725 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4523,(R Z7751 u28 28),(R u78 Z683 78)⟩,⟨(R u65 Z1704 65),(R Z5396 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2444 107),(R Z6034 u75 75),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3525,(R (R Z6829 u28 28) u68 68),Z3525,Z3525⟩⟩,⟨⟨Z932,(R Z4718 u117 117),Z932,Z932⟩,⟨(R Z1918 u117 117),(R Z5505 u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R Z2741 u61 61),Z6242,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3752,Z6929,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4030,(R Z7222 u75 75),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5214,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u57 Z2093 57),Z5711,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6548 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4318,(R Z7588 u28 28),(R u71 Z364 71)⟩,⟨Z1578,(R Z5316 u90 90),Z1578,Z1578⟩,⟨Z2334,Z5855,Z2334,Z2334⟩,⟨Z3351,(R Z6747 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),Z4567,Z7834,(R u7 Z713 7)⟩,⟨Z1750,Z5432,Z1750,Z1750⟩,⟨(R Z2504 u80 80),(R Z6102 u75 75),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3596,(R Z6849 u68 68),Z3596,Z3596⟩⟩,⟨⟨(R u29 Z1032 29),(R Z4788 u90 90),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1937,Z5606,Z1937,Z1937⟩,⟨(R Z2848 u56 56),(R Z6304 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3787,Z6984,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z247,Z4221,(R Z7266 u75 75),Z247⟩,⟨(R Z1365 u28 28),Z5246,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2159 u44 44),Z5742,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3199 126),Z6608,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z456,Z4366,Z7624,Z456⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5348 u90 90) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2377 126),(R Z5960 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,(R Z6768 u68 68),Z3390,Z3390⟩⟩,⟨⟨Z778,Z4632,Z778,Z778⟩,⟨Z1788,Z5454,Z1788,Z1788⟩,⟨Z2629,Z6144,Z2629,Z2629⟩,⟨Z3656,(R Z6873 u68 68),Z3656,Z3656⟩⟩,⟨⟨Z1104,Z4830,Z1104,Z1104⟩,⟨Z1972,Z5633,Z1972,Z1972⟩,⟨(R u120 Z2924 120),Z6404,(R u120 Z2924 120),(R u120 Z2924 120)⟩,⟨Z3837,(R Z7048 u75 75),Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R Z7077 u80 80),(R u1 Z7 1)⟩,⟨(R (R Z1125 u82 82) u118 118),Z4839,(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R u7 Z1981 7),Z5641,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),Z6416,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z287 78),Z4228,(R Z7294 u80 80),(R u78 Z287 78)⟩,⟨Z1376,Z5252,Z1376,Z1376⟩,⟨(R u108 Z2166 108),Z5761,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3206 126),Z6626,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z473 78),Z4443,(R Z7651 u28 28),(R u78 Z473 78)⟩,⟨Z1637,(R Z5355 u90 90),Z1637,Z1637⟩,⟨(R u126 Z2388 126),(R (R Z5970 u68 68) u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,(R Z6776 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z811,Z4646,Z811,Z811⟩,⟨Z1814,(R Z5460 u117 117),Z1814,Z1814⟩,⟨(R Z2638 u52 52),Z6160,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3668,Z6885,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,Z7122,(R u65 Z27 65)⟩,⟨(R u71 Z1161 71),Z4881,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),Z5666,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),Z6460,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4266 u90 90),Z7364,(R u71 Z318 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5272,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5784 u117 117),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3260,Z6708,Z3260,Z3260⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4489,(R Z7735 u28 28),(R (R Z572 u28 28) u44 44)⟩,⟨(R u1 Z1675 1),(R Z5375 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2431,(R Z6004 u68 68),Z2431,Z2431⟩,⟨Z3471,(R Z6810 u68 68),Z3471,Z3471⟩⟩,⟨⟨(R u20 (R u18 Z877 18) 20),Z4687,(R u20 (R u18 Z877 18) 20),(R u20 (R u18 Z877 18) 20)⟩,⟨Z1871,(R Z5490 u117 117),Z1871,Z1871⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6202 u75 75),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3712,(R Z6905 u75 75),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3988 u90 90),(R (R Z7189 u75 75) u80 80),(R u1 Z44 1)⟩,⟨(R Z1206 u56 56),(R Z5200 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 Z2068 120),(R Z5694 u117 117),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3029 57),Z6514,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4294 u90 90),(R Z7461 u80 80),(R u7 Z335 7)⟩,⟨(R u29 Z1555 29),(R Z5299 u117 117),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2299,Z5837,Z2299,Z2299⟩,⟨Z3321,(R Z6732 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z695 78),(R Z4540 u117 117),(R Z7767 u28 28),(R u78 Z695 78)⟩,⟨Z1723,(R Z5402 u90 90),Z1723,Z1723⟩,⟨Z2463,Z6052,Z2463,Z2463⟩,⟨Z3569,(R Z6834 u68 68),Z3569,Z3569⟩⟩,⟨⟨(R Z964 u84 84),(R Z4768 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1923 u117 117),Z5592,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2780 62),(R Z6256 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3759,(R Z6961 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4044,(R Z7243 u75 75),(R u20 Z161 20)⟩,⟨(R u121 Z1276 121),Z5220,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),Z5725,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z6560 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4330,(R Z7594 u28 28),(R u1 Z392 1)⟩,⟨Z1589,(R Z5322 u90 90),Z1589,Z1589⟩,⟨Z2345,(R Z5865 u117 117),Z2345,Z2345⟩,⟨Z3372,(R (R Z6753 u68 68) u75 75),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),Z4582,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,Z5438,Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z6118,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,(R Z6856 u68 68),Z3615,Z3615⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z4794 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1951,Z5612,Z1951,Z1951⟩,⟨(R u120 Z2858 120),(R Z6316 u80 80),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3805,(R Z6998 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R Z7097 u28 28),(R u1 Z14 1)⟩,⟨Z1129,Z4844,Z1129,Z1129⟩,⟨(R u7 Z1990 7),(R Z5648 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),Z6424,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z293 78),Z4234,(R Z7322 u28 28),(R u78 Z293 78)⟩,⟨Z1389,Z5257,Z1389,Z1389⟩,⟨Z2187,Z5766,Z2187,Z2187⟩,⟨Z3228,Z6636,Z3228,Z3228⟩⟩,⟨⟨(R Z490 u90 90),Z4462,(R Z7690 u28 28),(R Z490 u90 90)⟩,⟨(R Z1653 u80 80),(R (R Z5359 u90 90) u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z5982 u68 68),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3430,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z825 1),Z4652,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1825,Z5466,Z1825,Z1825⟩,⟨(R u116 Z2646 116),(R (R Z6174 u75 75) u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3677,Z6890,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R Z7129 u28 28),(R u65 Z31 65)⟩,⟨(R u71 Z1169 71),(R Z4890 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2024,Z5671,Z2024,Z2024⟩,⟨(R u121 Z2964 121),Z6472,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4273 u90 90),(R (R Z7413 u28 28) u80 80),(R u71 Z322 71)⟩,⟨(R u29 Z1461 29),Z5285,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5818,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z6716 u68 68) u80 80),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u29 Z615 29),(R Z4500 u117 117),(R Z7741 u28 28),(R u29 Z615 29)⟩,⟨(R u65 Z1692 65),(R Z5380 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2435,(R Z6012 u68 68),Z2435,Z2435⟩,⟨Z3503,(R Z6815 u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u18 Z882 18),(R Z4695 u117 117),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨Z1894,(R Z5495 u117 117),Z1894,Z1894⟩,⟨Z2723,(R Z6212 u75 75),Z2723,Z2723⟩,⟨Z3735,(R Z6912 u75 75),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4006,(R (R Z7195 u75 75) u80 80),(R u65 Z70 65)⟩,⟨Z1222,(R (R Z5204 u90 90) u117 117),Z1222,Z1222⟩,⟨(R u120 Z2073 120),Z5700,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6534 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4299 u90 90) u117 117),(R Z7568 u28 28),(R u7 Z339 7)⟩,⟨Z1560,Z5305,Z1560,Z1560⟩,⟨Z2308,Z5842,Z2308,Z2308⟩,⟨Z3326,(R (R Z6738 u28 28) u68 68),Z3326,Z3326⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4551,Z7798,(R (R u78 Z701 78) u80 80)⟩,⟨Z1734,(R (R Z5408 u90 90) u117 117),Z1734,Z1734⟩,⟨(R (R Z2479 u44 44) u64 64),Z6074,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3575,(R (R Z6840 u28 28) u68 68),Z3575,Z3575⟩⟩,⟨⟨Z969,Z4778,Z969,Z969⟩,⟨Z1927,Z5597,Z1927,Z1927⟩,⟨(R u62 Z2792 62),Z6272,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3775,Z6966,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4196,(R (R Z7250 u28 28) u75 75),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5237,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),Z5731,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6576,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4347,Z7606,(R u65 Z418 65)⟩,⟨(R Z1601 u93 93),(R Z5340 u90 90),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u62 Z2351 62),Z5890,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3378,(R (R Z6758 u68 68) u75 75),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z746 71),Z4587,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1762,Z5444,Z1762,Z1762⟩,⟨Z2560,Z6128,Z2560,Z2560⟩,⟨Z3633,(R Z6862 u68 68),Z3633,Z3633⟩⟩,⟨⟨(R u18 Z1077 18),Z4801,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1957,Z5625,Z1957,Z1957⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6328 u80 80),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨Z3821,Z7024,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,Z7101,(R u65 Z19 65)⟩,⟨(R u7 Z1139 7),Z4849,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z5655,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z6432,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4240 u117 117),Z7336,(R u7 Z305 7)⟩,⟨(R Z1393 u75 75),Z5262,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5770 u117 117),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6654,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),Z4470,Z7705,(R Z517 u43 43)⟩,⟨(R Z1657 u80 80),(R Z5365 u90 90),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2409,(R (R Z5989 u28 28) u68 68),Z2409,Z2409⟩,⟨Z3441,(R (R Z6787 u68 68) u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z851 65),Z4666,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1845,Z5472,Z1845,Z1845⟩,⟨Z2658,(R Z6186 u75 75),Z2658,Z2658⟩,⟨Z3692,Z6894,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3927,Z7145,(R u1 Z36 1)⟩,⟨(R u71 Z1175 71),(R Z4899 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2048,Z5685,Z2048,Z2048⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6490,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4282 u90 90),(R (R Z7424 u28 28) u80 80),(R u71 Z327 71)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5290,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u108 Z2280 108),(R Z5824 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3303 126),(R (R Z6721 u28 28) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z629 78),Z4514,(R Z7747 u28 28),(R u78 Z629 78)⟩,⟨(R u65 Z1700 65),(R Z5392 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2440 107),(R Z6028 u68 68),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3519,(R Z6821 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R u20 Z926 20),Z4707,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1899,Z5501,Z1899,Z1899⟩,⟨Z2735,(R Z6230 u75 75),Z2735,Z2735⟩,⟨Z3741,Z6925,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4022,(R (R Z7217 u28 28) u75 75),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1229 u84 84),Z5210,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2083,Z5707,Z2083,Z2083⟩,⟨(R u121 Z3057 121),(R Z6542 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4308 u90 90),Z7580,(R u7 Z343 7)⟩,⟨(R u29 Z1569 29),Z5312,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2319 u61 61),(R Z5848 u117 117),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3337,(R Z6742 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z705,Z4560,Z7818,Z705⟩,⟨Z1743,(R (R Z5414 u90 90) u117 117),Z1743,Z1743⟩,⟨(R u108 Z2486 108),Z6082,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3593,(R (R Z6845 u28 28) u68 68),Z3593,Z3593⟩⟩,⟨⟨(R u20 (R u18 Z982 18) 20),(R Z4784 u90 90),(R u20 (R u18 Z982 18) 20),(R u20 (R u18 Z982 18) 20)⟩,⟨Z1931,Z5602,Z1931,Z1931⟩,⟨Z2839,(R Z6298 u80 80),Z2839,Z2839⟩,⟨Z3782,Z6979,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4212,(R (R Z7256 u28 28) u75 75),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1361,Z5242,Z1361,Z1361⟩,⟨Z2145,Z5737,Z2145,Z2145⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6592,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4356 u117 117),Z7613,(R u65 Z431 65)⟩,⟨(R Z1605 u93 93),(R Z5345 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u62 Z2362 62),(R Z5956 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,(R (R Z6764 u68 68) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z768,Z4628,Z768,Z768⟩,⟨Z1768,(R Z5450 u117 117),Z1768,Z1768⟩,⟨(R u116 Z2589 116),Z6136,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3647,(R Z6868 u68 68),Z3647,Z3647⟩⟩,⟨⟨(R u18 Z1083 18),(R Z4809 u117 117),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1965,Z5630,Z1965,Z1965⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6346 u80 80),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,⟨Z3830,(R Z7042 u75 75),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,Z7107,(R u65 Z23 65)⟩,⟨(R u7 Z1146 7),Z4862,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),Z5661,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),Z6448,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4254 u90 90),(R Z7353 u28 28),(R u7 Z310 7)⟩,⟨Z1439,Z5267,Z1439,Z1439⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z5775 u117 117),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3255,Z6678,Z3255,Z3255⟩⟩,⟨⟨Z547,Z4482,Z7713,Z547⟩,⟨(R u1 Z1666 1),(R (R Z5369 u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2426 u43 43),(R Z5996 u68 68),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3447,(R Z6806 u68 68),Z3447,Z3447⟩⟩,⟨⟨(R Z859 u82 82),Z4671,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u116 Z1850 116),(R Z5484 u117 117),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2695 116),(R (R Z6194 u28 28) u75 75),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3706,Z6900,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3947,(R Z7175 u75 75),(R u1 Z40 1)⟩,⟨(R u20 Z1187 20),(R Z5195 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2055 u56 56),(R Z5689 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3018,Z6502,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z331 71),(R Z4288 u90 90),(R (R Z7446 u28 28) u80 80),(R u71 Z331 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5294 u117 117),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u108 Z2287 108),Z5830,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3317,(R Z6726 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z684 78),Z4524,(R Z7753 u28 28),(R u78 Z684 78)⟩,⟨Z1706,(R Z5397 u90 90),Z1706,Z1706⟩,⟨(R u107 Z2446 107),Z6040,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3550,(R Z6830 u68 68),Z3550,Z3550⟩⟩,⟨⟨Z943,(R Z4719 u117 117),Z943,Z943⟩,⟨Z1919,Z5508,Z1919,Z1919⟩,⟨(R Z2743 u61 61),Z6244,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3753,Z6931,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4031,(R Z7224 u75 75),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1244 57),Z5215,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2105 u43 43),Z5712,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3071,(R Z6549 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z370 71),Z4319,(R Z7589 u28 28),(R u71 Z370 71)⟩,⟨Z1584,(R Z5317 u90 90),Z1584,Z1584⟩,⟨Z2336,(R Z5858 u117 117),Z2336,Z2336⟩,⟨Z3352,(R (R Z6748 u68 68) u75 75),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),Z4570,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1752,Z5433,Z1752,Z1752⟩,⟨Z2507,(R Z6104 u75 75),Z2507,Z2507⟩,⟨Z3610,(R Z6850 u68 68),Z3610,Z3610⟩⟩,⟨⟨(R u29 Z1038 29),(R Z4789 u90 90),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1945,Z5607,Z1945,Z1945⟩,⟨(R Z2849 u56 56),(R Z6308 u80 80),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3789,Z6985,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4224,(R Z7267 u75 75),(R Z268 u14 14)⟩,⟨Z1368,Z5247,Z1368,Z1368⟩,⟨(R Z2160 u44 44),Z5745,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 Z3200 126),Z6609,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z461 u14 14),Z4367,(R Z7633 u28 28),(R Z461 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5350 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2380 126),(R (R Z5962 u68 68) u75 75),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3412,(R (R Z6769 u28 28) u68 68),Z3412,Z3412⟩⟩,⟨⟨(R Z779 u14 14),(R Z4636 u117 117),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1790 u43 43),Z5456,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2632,Z6146,Z2632,Z2632⟩,⟨Z3658,(R Z6875 u68 68),Z3658,Z3658⟩⟩,⟨⟨Z1105,Z4832,Z1105,Z1105⟩,⟨(R Z1974 u118 118),(R Z5634 u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6406,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,⟨Z3839,(R Z7050 u75 75),Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3860,(R Z7079 u80 80),(R u1 Z11 1)⟩,⟨(R Z1126 u118 118),Z4841,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1984 7),(R Z5643 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),Z6418,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z288 78),Z4229,(R Z7295 u80 80),(R u78 Z288 78)⟩,⟨Z1378,Z5253,Z1378,Z1378⟩,⟨(R u108 Z2173 108),Z5762,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3209 126),Z6628,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u78 Z477 78),Z4446,Z7654,(R u78 Z477 78)⟩,⟨Z1639,(R Z5356 u90 90),Z1639,Z1639⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z5972 u68 68) u80 80),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3425,(R Z6778 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u18 (R u1 Z814 1) 18),Z4647,(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨Z1818,Z5462,Z1818,Z1818⟩,⟨(R u116 Z2642 116),Z6166,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3670,(R Z6886 u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,Z7123,(R u65 Z28 65)⟩,⟨(R u71 Z1163 71),Z4883,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z5667,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z6464,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4267 u90 90),Z7367,(R u71 Z319 71)⟩,⟨(R Z1445 u84 84),(R Z5273 u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5785 u117 117),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3261,(R Z6713 u68 68),Z3261,Z3261⟩⟩,⟨⟨(R u108 Z588 108),Z4490,(R Z7736 u28 28),(R u108 Z588 108)⟩,⟨(R u1 Z1677 1),(R Z5376 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u107 Z2432 107),(R Z6006 u68 68),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3472,(R Z6811 u68 68),Z3472,Z3472⟩⟩,⟨⟨(R u20 (R u18 Z878 18) 20),Z4688,(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨Z1879,Z5492,Z1879,Z1879⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6204 u75 75),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3713,(R Z6906 u75 75),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3990,(R (R Z7191 u75 75) u80 80),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1210,(R Z5201 u90 90),Z1210,Z1210⟩,⟨(R u120 Z2070 120),Z5696,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3031 57),Z6516,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4295 u90 90),(R Z7463 u80 80),(R u7 Z336 7)⟩,⟨(R u29 Z1556 29),Z5301,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2302,Z5838,Z2302,Z2302⟩,⟨Z3322,(R (R Z6733 u68 68) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z696 78),Z4546,Z7769,(R u78 Z696 78)⟩,⟨Z1724,(R (R Z5404 u90 90) u117 117),Z1724,Z1724⟩,⟨Z2469,Z6056,Z2469,Z2469⟩,⟨Z3570,(R Z6836 u68 68),Z3570,Z3570⟩⟩,⟨⟨(R Z966 u84 84),Z4769,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,Z5593,Z1924,Z1924⟩,⟨(R u62 Z2781 62),Z6260,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3760,Z6963,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z163,Z4046,(R Z7245 u75 75),Z163⟩,⟨(R u121 Z1277 121),Z5221,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5726,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z6566 u28 28),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u1 Z396 1),Z4332,(R Z7596 u28 28),(R u1 Z396 1)⟩,⟨Z1597,(R (R Z5323 u90 90) u117 117),Z1597,Z1597⟩,⟨Z2346,Z5868,Z2346,Z2346⟩,⟨Z3373,(R (R (R Z6754 u28 28) u68 68) u75 75),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),Z4583,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1759,(R Z5439 u117 117),Z1759,Z1759⟩,⟨(R u121 Z2542 121),Z6120,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,(R Z6857 u68 68),Z3616,Z3616⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z4795 u90 90) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1952,(R Z5613 u117 117),Z1952,Z1952⟩,⟨(R u120 Z2859 120),(R Z6318 u80 80),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3806,Z7003,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,Z7098,(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),(R Z4845 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),(R Z5649 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6426,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z296,Z4235,Z7332,Z296⟩,⟨(R Z1390 u75 75),Z5258,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5767,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3230,Z6644,Z3230,Z3230⟩⟩,⟨⟨Z496,Z4464,(R Z7691 u28 28),Z496⟩,⟨Z1654,(R Z5361 u90 90),Z1654,Z1654⟩,⟨Z2401,(R Z5984 u68 68),Z2401,Z2401⟩,⟨Z3433,(R (R Z6784 u68 68) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z827 1),Z4654,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1831,Z5467,Z1831,Z1831⟩,⟨(R u116 Z2647 116),(R (R Z6176 u75 75) u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3689,(R Z6891 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R Z7130 u28 28),(R u65 Z32 65)⟩,⟨(R u71 Z1171 71),Z4892,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,Z5681,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6474,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4275 u90 90),(R Z7415 u80 80),(R u71 Z324 71)⟩,⟨(R u29 Z1464 29),Z5286,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5821,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 Z3293 126),(R Z6718 u68 68),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u29 Z618 29),Z4506,(R Z7742 u28 28),(R u29 Z618 29)⟩,⟨(R u65 Z1694 65),(R Z5381 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2437,(R Z6018 u68 68),Z2437,Z2437⟩,⟨Z3505,(R Z6817 u68 68),Z3505,Z3505⟩⟩,⟨⟨Z917,Z4702,Z917,Z917⟩,⟨Z1895,Z5497,Z1895,Z1895⟩,⟨Z2725,(R Z6214 u75 75),Z2725,Z2725⟩,⟨Z3737,(R Z6917 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4010,(R (R Z7197 u75 75) u80 80),(R (R Z87 u68 68) u82 82)⟩,⟨(R u120 Z1223 120),(R Z5206 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2075 120),Z5701,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3048 121),(R Z6536 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4300 u90 90) u117 117),Z7572,(R u7 Z340 7)⟩,⟨(R u29 Z1564 29),Z5306,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2310,(R Z5843 u117 117),Z2310,Z2310⟩,⟨Z3327,(R Z6739 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4552,Z7800,(R (R u78 Z702 78) u80 80)⟩,⟨Z1735,(R Z5410 u90 90),Z1735,Z1735⟩,⟨(R (R Z2480 u44 44) u64 64),Z6076,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3579,(R (R Z6841 u28 28) u68 68),Z3579,Z3579⟩⟩,⟨⟨(R u20 (R u18 Z971 18) 20),(R Z4780 u117 117),(R u20 (R u18 Z971 18) 20),(R u20 (R u18 Z971 18) 20)⟩,⟨Z1928,Z5598,Z1928,Z1928⟩,⟨Z2825,Z6276,Z2825,Z2825⟩,⟨Z3776,(R Z6972 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4203,(R (R Z7251 u28 28) u75 75),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1341,Z5239,Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z5732,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6580,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4350,Z7607,(R u65 Z421 65)⟩,⟨(R Z1602 u93 93),(R Z5341 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u62 Z2354 62),Z5902,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3380,(R (R Z6759 u68 68) u75 75),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z751 71),Z4623,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,Z5446,Z1763,Z1763⟩,⟨Z2566,(R Z6130 u28 28),Z2566,Z2566⟩,⟨Z3642,(R Z6863 u68 68),Z3642,Z3642⟩⟩,⟨⟨Z1079,Z4802,Z1079,Z1079⟩,⟨Z1959,Z5626,Z1959,Z1959⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6330 u80 80),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3823,Z7026,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,Z7102,(R u65 Z20 65)⟩,⟨(R u7 Z1141 7),Z4853,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z5657,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z6438,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4247,Z7337,(R u7 Z306 7)⟩,⟨Z1426,Z5263,Z1426,Z1426⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5772,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6656,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),Z4472,Z7706,(R Z518 u43 43)⟩,⟨(R Z1658 u80 80),(R Z5366 u90 90),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2411,(R (R Z5990 u28 28) u68 68),Z2411,Z2411⟩,⟨Z3443,(R (R Z6788 u68 68) u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z853 65),Z4667,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1846 108),Z5481,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2665,(R Z6188 u75 75),Z2665,Z2665⟩,⟨Z3694,Z6895,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3931,Z7147,(R u1 Z37 1)⟩,⟨Z1177,(R Z4900 u117 117),Z1177,Z1177⟩,⟨Z2052,Z5686,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6492,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4283 u90 90),(R Z7436 u80 80),(R u71 Z328 71)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5291,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u108 Z2281 108),Z5826,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6723 u68 68),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4515,(R Z7748 u28 28),(R u78 Z632 78)⟩,⟨(R u65 Z1701 65),(R (R Z5393 u90 90) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2441,Z6030,Z2441,Z2441⟩,⟨Z3521,(R Z6822 u68 68),Z3521,Z3521⟩⟩,⟨⟨Z928,(R Z4715 u117 117),Z928,Z928⟩,⟨Z1902,Z5502,Z1902,Z1902⟩,⟨Z2738,(R Z6232 u75 75),Z2738,Z2738⟩,⟨Z3749,Z6926,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4023,(R Z7219 u75 75),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1235,Z5211,Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z5709,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6544 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4310 u90 90),Z7581,(R u7 Z344 7)⟩,⟨Z1571,(R Z5314 u90 90),Z1571,Z1571⟩,⟨(R Z2320 u61 61),(R Z5849 u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3339,(R Z6743 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z707 7),Z4564,Z7820,(R u7 Z707 7)⟩,⟨Z1744,(R Z5417 u90 90),Z1744,Z1744⟩,⟨(R u108 Z2491 108),Z6084,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3594,(R (R Z6847 u28 28) u68 68),Z3594,Z3594⟩⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z4786 u90 90),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1935,Z5603,Z1935,Z1935⟩,⟨Z2840,(R Z6300 u80 80),Z2840,Z2840⟩,⟨Z3784,(R Z6982 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4214,(R Z7262 u75 75),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1363 u28 28),(R Z5243 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2154,(R Z5739 u117 117),Z2154,Z2154⟩,⟨(R u126 Z3195 126),Z6600,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z436 u75 75),Z4362,Z7615,(R Z436 u75 75)⟩,⟨Z1606,(R Z5346 u90 90),Z1606,Z1606⟩,⟨(R u62 Z2365 62),(R Z5957 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3386,(R Z6766 u68 68),Z3386,Z3386⟩⟩,⟨⟨Z775,Z4630,Z775,Z775⟩,⟨Z1771,Z5452,Z1771,Z1771⟩,⟨(R (R Z2611 u82 82) u118 118),Z6138,(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,⟨Z3651,(R Z6869 u68 68),Z3651,Z3651⟩⟩,⟨⟨(R u18 Z1088 18),Z4811,(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z1968,Z5631,Z1968,Z1968⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6348 u80 80),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,⟨Z3833,(R (R Z7043 u28 28) u75 75),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R Z7118 u28 28),(R u65 Z24 65)⟩,⟨(R u7 Z1148 7),Z4866,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),Z5662,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),Z6452,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4255 u90 90),(R Z7356 u28 28),(R u7 Z314 7)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5269,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5777,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3257,Z6680,Z3257,Z3257⟩⟩,⟨⟨Z548,Z4484,Z7718,Z548⟩,⟨(R u1 Z1668 1),(R Z5371 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2427 u43 43),(R Z5998 u68 68),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3449,(R Z6807 u68 68),Z3449,Z3449⟩⟩,⟨⟨(R u20 (R u18 Z866 18) 20),Z4675,(R u20 (R u18 Z866 18) 20),(R u20 (R u18 Z866 18) 20)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5486,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6196 u28 28) u75 75),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3707,(R Z6901 u75 75),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3955,(R (R Z7178 u28 28) u75 75),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u20 Z1193 20),(R Z5196 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u120 Z2059 120),Z5691,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3019 57),Z6506,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4290 u90 90),(R (R Z7448 u28 28) u80 80),(R u71 Z332 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5296,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u108 Z2294 108),Z5831,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3318,(R Z6728 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z685 78),Z4528,(R Z7756 u28 28),(R u78 Z685 78)⟩,⟨Z1712,(R Z5398 u90 90),Z1712,Z1712⟩,⟨Z2451,(R Z6042 u80 80),Z2451,Z2451⟩,⟨Z3563,(R Z6831 u68 68),Z3563,Z3563⟩⟩,⟨⟨Z954,(R Z4720 u117 117),Z954,Z954⟩,⟨(R Z1920 u117 117),Z5588,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2744 u61 61),Z6248,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3754,(R Z6934 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4034 u117 117),(R Z7232 u75 75),(R u20 Z157 20)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5216,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5713 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6550 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z4322,(R Z7590 u28 28),(R (R Z386 u68 68) u80 80)⟩,⟨Z1585,(R Z5319 u90 90),Z1585,Z1585⟩,⟨Z2339,(R Z5859 u117 117),Z2339,Z2339⟩,⟨Z3353,(R (R (R Z6749 u68 68) u75 75) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),Z4571,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,Z5435,Z1755,Z1755⟩,⟨(R u57 Z2509 57),Z6108,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,(R Z6851 u68 68),Z3611,Z3611⟩⟩,⟨⟨Z1046,(R Z4791 u90 90),Z1046,Z1046⟩,⟨Z1946,Z5609,Z1946,Z1946⟩,⟨(R Z2850 u56 56),(R (R Z6310 u28 28) u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3792,(R Z6992 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4225,(R Z7269 u75 75),(R Z269 u14 14)⟩,⟨Z1369,Z5248,Z1369,Z1369⟩,⟨Z2161,(R Z5748 u117 117),Z2161,Z2161⟩,⟨(R u126 Z3202 126),Z6610,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z462 u14 14),Z4422,(R Z7643 u28 28),(R Z462 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5351 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2382 126),(R (R Z5964 u68 68) u75 75),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3413,(R Z6771 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R Z780 u14 14),Z4642,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1791 u43 43),Z5457,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2633,Z6148,Z2633,Z2633⟩,⟨Z3661,(R Z6877 u68 68),Z3661,Z3661⟩⟩,⟨⟨Z1110,(R Z4834 u117 117),Z1110,Z1110⟩,⟨(R Z1975 u118 118),Z5636,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2933 57),Z6408,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3840,(R Z7071 u80 80),Z3840,Z3840⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41331 ok41331)
