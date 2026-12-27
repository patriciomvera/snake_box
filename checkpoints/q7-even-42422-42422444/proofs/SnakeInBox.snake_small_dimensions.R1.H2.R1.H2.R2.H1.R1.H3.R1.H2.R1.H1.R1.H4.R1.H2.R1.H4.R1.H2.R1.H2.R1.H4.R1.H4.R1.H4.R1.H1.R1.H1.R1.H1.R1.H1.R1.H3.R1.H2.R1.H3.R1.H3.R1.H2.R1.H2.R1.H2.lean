import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s26263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6715389547731715719196) (lf 57349) (lf 57349)) (node (lf 8707709976289488486540) (lf 1008911876090298432) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1531272257522401300) (lf 828753601236353050) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3211553)) (node (node (lf 253963) (lf 1008900880973791272) (lf 253963) (lf 253963)) (node (lf 11437512780695877238806) (lf 1008922871206723668) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401054597152) (lf 891813892429758502) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342673)) (node (node (lf 1269787) (lf 8412535047308448284716) (lf 1269787) (lf 1269787)) (node (lf 106115691421881) (lf 1103473178237517846) (lf 106115691421881) (lf 106115691421881)) (lf 1941733) (lf 3473789)) (node (node (lf 1351717) (lf 100062672257078) (lf 1351717) (lf 1351717)) (node (lf 7181393995) (lf 7453232280287582666764) (lf 7181393995) (lf 7181393995)) (lf 1121531563521802424) (lf 105558888153099))) (node (node (node (lf 1597579) (lf 837755297430192156) (lf 1597579) (lf 1597579)) (node (lf 12819243183) (lf 1116998268757917760) (lf 12819243183) (lf 12819243183)) (node (lf 47834326425623) (lf 882795691481792544) (lf 47834326425623) (lf 47834326425623)) (lf 3309867)) (node (node (lf 5435957261) (lf 1008908577555300392) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 126450683035734) (lf 1531963) (lf 1531963)) (node (lf 7181459491) (lf 7453277332776530870314) (lf 7181459491) (lf 7181459491)) (lf 3539291)) (node (node (lf 15944730714125) (lf 1026915279751938092) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 101166210834470) (lf 13624729795) (lf 13624729795)) (lf 1958065) (lf 1116978478823964700)) (node (node (lf 56628540153895) (lf 100062672404534) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495254455284170764) (lf 7969885229540465754124) (lf 1495254455284170764) (lf 1495254455284170764)) (lf 16510730462) (lf 136347495497739))) (node (node (node (lf 11074117765) (lf 1116978477548503068) (lf 11074117765) (lf 11074117765)) (node (lf 11215841098488869093392) (lf 1008922871206674504) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101272277) (lf 828753601907441700) (lf 15101272277) (lf 15101272277)) (lf 3522869)) (node (node (lf 12013756563) (lf 7114129448) (lf 12013756563) (lf 12013756563)) (node (lf 12685107373) (lf 1035953265466703962) (lf 12685107373) (lf 12685107373)) (node (lf 15369789605) (lf 8781560002974881234992) (lf 15369789605) (lf 15369789605)) (lf 3408231)) (node (node (lf 2214846487) (lf 1008900880974168108) (lf 2214846487) (lf 2214846487)) (node (lf 5704818693) (lf 7010429357724455305228) (lf 5704818693) (lf 5704818693)) (lf 13651140118577370775602) (lf 94563771711499)) (node (node (lf 58827831877675) (lf 102260353335354) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040730831) (lf 891794094777696276) (lf 16040730831) (lf 16040730831)) (lf 3383707) (lf 123151745499147))) (node (node (node (lf 1269899) (lf 8412724189696705167388) (lf 1269899) (lf 1269899)) (node (lf 12550856883) (lf 1026943867054456904) (lf 12550856883) (lf 12550856883)) (node (lf 53332690034767) (lf 909828290805055524) (lf 53332690034767) (lf 53332690034767)) (lf 3506497)) (node (node (lf 47832447049751) (lf 126450683035688) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115691372703) (lf 1103463281961631756) (lf 106115691372703) (lf 106115691372703)) (node (lf 2040039) (lf 972891881070067792) (lf 2040039) (lf 2040039)) (lf 3506547)) (node (node (lf 10625612834976808796176) (lf 837769592289312822) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 126457663250626) (lf 7969687071156861091852) (lf 126457663250626) (lf 126457663250626)) (lf 8121147479) (lf 1008906378532012043)) (node (node (lf 26941055082509) (lf 1116994970223034426) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 7453178242589612261398) (lf 1728595) (lf 1728595)) (lf 3211543) (lf 1117018059967332363)))) (node (node (node (node (lf 286727) (lf 8412490002516081475612) (lf 286727) (lf 286727)) (node (lf 3288719403) (lf 1116998268757803072) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237781) (lf 7453277323980437848090) (lf 121510599237781) (lf 121510599237781)) (lf 3326241)) (node (node (lf 1433745) (lf 1116987273641295912) (lf 1433745) (lf 1433745)) (node (lf 105015642742935) (lf 8412724220483030745172) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709890961617) (lf 999900283486847014) (lf 123709890961617) (lf 123709890961617)) (lf 3473749)) (node (node (lf 85231410240267290920763402) (lf 7822257251347178405932) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115624304824) (lf 909811795379175450) (lf 106115624304824) (lf 106115624304824)) (lf 61030076833871) (lf 85764591550475)) (node (node (lf 3020234789) (lf 8412670160794827784246) (lf 3020234789) (lf 3020234789)) (node (lf 113263322349706) (lf 7969759128750899150860) (lf 113263322349706) (lf 113263322349706)) (lf 1007725) (lf 105560230330379))) (node (node (node (lf 873787397950750852) (lf 864776896133988380) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 16040452267) (lf 1116998268757950528) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 972868784883023904) (lf 1777753) (lf 1777753)) (lf 3440941)) (node (node (lf 1187981) (lf 105557948629032) (lf 1187981) (lf 1187981)) (node (lf 11585104751532957909018) (lf 1035951066443415638) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504007331) (lf 7453340383171314171946) (lf 15504007331) (lf 15504007331)) (lf 3375457)) (node (node (lf 1279038238836817932) (lf 954857684774584364) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235375299) (lf 134703463465030) (lf 15235375299) (lf 15235375299)) (lf 1712305) (lf 9328721960)) (node (node (lf 100067236438178) (lf 1008906379203444790) (lf 100067236438178) (lf 100067236438178)) (node (lf 6376005711) (lf 8781559983183671934988) (lf 6376005711) (lf 6376005711)) (lf 135255903944894) (lf 1026937269984591879))) (node (node (node (lf 13221798021) (lf 8486457122796149047324) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 1117009263874179144) (lf 11879702701) (lf 11879702701)) (node (lf 52232909840411) (lf 7231889378995314442276) (lf 52232909840411) (lf 52232909840411)) (lf 3359035)) (node (node (lf 1946329107) (lf 1008922871206674472) (lf 1946329107) (lf 1946329107)) (node (lf 12684992669) (lf 1117019159478976602) (lf 12684992669) (lf 12684992669)) (node (lf 61029808136231) (lf 891820490707484740) (lf 61029808136231) (lf 61029808136231)) (lf 3391851)) (node (node (lf 4228112411) (lf 1116987273641672748) (lf 4228112411) (lf 4228112411)) (node (lf 116561454579844) (lf 7674512144379207122956) (lf 116561454579844) (lf 116561454579844)) (lf 2023651) (lf 1026915279751708683)) (node (node (lf 102816082665643) (lf 1035930175722291258) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 7231862348601457147924) (lf 14966972615) (lf 14966972615)) (lf 3260685) (lf 7114276875))) (node (node (node (lf 3020005381) (lf 8486529180390187106332) (lf 3020005381) (lf 3020005381)) (node (lf 12550824083) (lf 1035953265466703944) (lf 12550824083) (lf 12550824083)) (node (lf 12913148743045081579550) (lf 7674728330355460833316) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3227975)) (node (node (lf 84023517546408279781031942) (lf 123152416636968) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911309471) (lf 1103473177566429196) (lf 105015911309471) (lf 105015911309471)) (node (lf 109412288176133265261609034) (lf 7969930296323065118788) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3408249)) (node (node (lf 2885984291) (lf 9150422830154240180278) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 891789696731185164) (lf 44535120453701) (lf 44535120453701)) (lf 7986667575) (lf 1116992772475125814)) (node (node (lf 11068532857727317475340) (lf 1116994970223067194) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5704933395) (lf 7453250300183650320406) (lf 5704933395) (lf 5704933395)) (lf 3326231) (lf 136347495776263)))) (node (node (node (node (lf 548883) (lf 819740898920677404) (lf 548883) (lf 548883)) (node (lf 3154468903) (lf 8412670166292385923136) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 7305766421785276301338) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3309863)) (node (node (lf 1695883) (lf 1026920777309929512) (lf 1695883) (lf 1695883)) (node (lf 9076626847213796245654) (lf 8486529211176512684116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709958062288) (lf 7674728331454972461094) (lf 123709958062288) (lf 123709958062288)) (lf 3408215)) (node (node (lf 6862900449933387776138) (lf 864785691287486508) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1597507) (lf 1103478676735262756) (lf 1597507) (lf 1597507)) (lf 1958119) (lf 954848888546885643)) (node (node (lf 6778363941) (lf 100061598629942) (lf 6778363941) (lf 6778363941)) (node (lf 7315480645) (lf 891813890684928012) (lf 7315480645) (lf 7315480645)) (lf 2007229) (lf 123151745351687))) (node (node (node (lf 4630618117) (lf 864776897476165660) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959783715651750) (lf 8486529200181396406336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348809) (lf 111063023042592) (lf 53332287348809) (lf 53332287348809)) (lf 3178801)) (node (node (lf 1712273) (lf 105560230330408) (lf 1712273) (lf 1712273)) (node (lf 105015911211163) (lf 125351439925334) (lf 105015911211163) (lf 105015911211163)) (node (lf 55531981545509) (lf 891813893100847152) (lf 55531981545509) (lf 55531981545509)) (lf 3514795)) (node (node (lf 846763051944411276) (lf 954857686116761644) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 46734143692867) (lf 5534689831825006821388) (lf 46734143692867) (lf 46734143692867)) (lf 974931) (lf 125351036780551)) (node (node (lf 26940786663461) (lf 9150611981338590085174) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 7231817312605183361044) (lf 7449731147) (lf 7449731147)) (lf 3227907) (lf 1117009263874179083))) (node (node (node (lf 1187973) (lf 1035913683047989276) (lf 1187973) (lf 1187973)) (node (lf 11879686289) (lf 126450683002952) (lf 11879686289) (lf 11879686289)) (node (lf 12765696388194831515674) (lf 7969759141945038684196) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3522875)) (node (node (lf 10182981046450943836164) (lf 6040502312) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738356211759) (lf 9150612004428334268512) (lf 35738356211759) (lf 35738356211759)) (node (lf 13208400242012120989734) (lf 909835988728627270) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3539307)) (node (node (lf 10671579287) (lf 8486529189186280128556) (lf 10671579287) (lf 10671579287)) (node (lf 125358554259588) (lf 7453160222693544607756) (lf 125358554259588) (lf 125358554259588)) (lf 1859763) (lf 837769590141796363)) (node (node (lf 837765199746654346) (lf 8412670162993851039802) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465225) (lf 7453232284685629177876) (lf 5436465225) (lf 5436465225)) (lf 3244303) (lf 136348770959450))) (node (node (node (lf 95118293049477) (lf 9150620974244193681436) (lf 95118293049477) (lf 95118293049477)) (node (lf 169328146415636) (lf 1117019159478976584) (lf 169328146415636) (lf 169328146415636)) (node (lf 1843297) (lf 8781541981979301953572) (lf 1843297) (lf 1843297)) (lf 3457353)) (node (node (lf 1515671) (lf 1117018059967332392) (lf 1515671) (lf 1515671)) (node (lf 12819292335) (lf 1103464382010146836) (lf 12819292335) (lf 12819292335)) (node (lf 109412288176132714901618730) (lf 7969930297422576746566) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3506553)) (node (node (lf 12013838499) (lf 8412580088802280210486) (lf 12013838499) (lf 12013838499)) (node (lf 12101460473106039095364) (lf 6125057699778824273932) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 2023607) (lf 102260353220619)) (node (node (lf 103915460059277) (lf 8486529196882861523002) (lf 103915460059277) (lf 103915460059277)) (node (lf 116562394103954) (lf 101165404782618) (lf 116562394103954) (lf 116562394103954)) (lf 3277083) (lf 819740897712603164)))) (node (node (node (node (lf 1335429) (lf 8412535038512355262492) (lf 1335429) (lf 1335429)) (node (lf 7449468967) (lf 105559156768832) (lf 7449468967) (lf 7449468967)) (node (lf 48934106587159) (lf 7969885237237047148570) (lf 48934106587159) (lf 48934106587159)) (lf 3162411)) (node (node (lf 927837191354318986) (lf 102259413696552) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 136902151184567) (lf 9150621005030519259220) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181475939) (lf 7969903258232626429990) (lf 7181475939) (lf 7181475939)) (lf 3391835)) (node (node (lf 837756402512576650) (lf 954857684640268332) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13356277955) (lf 882795695173042212) (lf 13356277955) (lf 13356277955)) (lf 16040911023) (lf 1026906483658555403)) (node (node (lf 125355869642914) (lf 100062672371766) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436383245) (lf 999900281742016524) (lf 5436383245) (lf 5436383245)) (lf 134156258083004) (lf 125353654517832))) (node (node (node (lf 1220741) (lf 85767947354140) (lf 1220741) (lf 1220741)) (node (lf 35737416605737) (lf 9150620994035402981440) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769429) (lf 909834881834975264) (lf 66526963769429) (lf 66526963769429)) (lf 3391797)) (node (node (lf 1812111379) (lf 6040387624) (lf 1812111379) (lf 1812111379)) (node (lf 855787295844155546) (lf 136347495776342) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1603336999258325028) (lf 7453376415266868084784) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457381)) (node (node (lf 8117414155484147122316) (lf 1026915279752052780) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6778593349) (lf 6124985642184786214924) (lf 6778593349) (lf 6778593349)) (lf 1007667) (lf 819749693805658123)) (node (node (lf 1400875) (lf 864793387868880954) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 7969687075554907602964) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3318163) (lf 7114244107))) (node (node (node (lf 221195) (lf 1026906483659063324) (lf 221195) (lf 221195)) (node (lf 450611) (lf 125351037190216) (lf 450611) (lf 450611)) (node (lf 14832803997) (lf 7674638258362913259556) (lf 14832803997) (lf 14832803997)) (lf 3375425)) (node (node (lf 10537312389) (lf 7114244136) (lf 10537312389) (lf 10537312389)) (node (lf 106115691405495) (lf 9150621013826612281444) (lf 106115691405495) (lf 106115691405495)) (node (lf 15503777959) (lf 1071965575314260038) (lf 15503777959) (lf 15503777959)) (lf 3359091)) (node (node (lf 14966579351) (lf 9150620983040286703660) (lf 14966579351) (lf 14966579351)) (node (lf 98530627489893313900199942) (lf 7231817308207136849932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2007269) (lf 100064886849590)) (node (node (lf 26941055131685) (lf 1008908577555529786) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 7453340371076686266388) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3195157) (lf 123154631311456))) (node (node (node (lf 774704907278172292) (lf 94562832187432) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 34638307581975) (lf 1026937269984608340) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287299617) (lf 828759099599880230) (lf 53332287299617) (lf 53332287299617)) (lf 3490125)) (node (node (lf 1777813) (lf 7822239236948668891180) (lf 1777813) (lf 1777813)) (node (lf 35738356162593) (lf 1103489670777962516) (lf 35738356162593) (lf 35738356162593)) (lf 7315742765) (lf 3375485)) (node (node (lf 15235080355) (lf 100061598515254) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 7453223273088327909388) (lf 1663051) (lf 1663051)) (lf 25233924214) (lf 102263910383674)) (node (node (lf 130303739076749) (lf 1116994970223198266) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 936833390257373210) (lf 48933972254741) (lf 48933972254741)) (lf 3473693) (lf 1008892084880736284))))) (node (node (node (node (node (lf 155653) (lf 774704902646890524) (lf 155653) (lf 155653)) (node (lf 8707709974640019669132) (lf 1026926274868215872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307530437) (lf 7453232287984164061210) (lf 119311307530437) (lf 119311307530437)) (lf 3244321)) (node (node (lf 81605370723245044590002182) (lf 1026915279751708712) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 1026937269984641108) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025212121) (lf 909828290939273254) (lf 123710025212121) (lf 123710025212121)) (lf 3375445)) (node (node (lf 50031738724379) (lf 819749697295401004) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691421873) (lf 134702523662358) (lf 106115691421873) (lf 106115691421873)) (lf 1941677) (lf 3506557)) (node (node (lf 2751766563) (lf 1116992771199664182) (lf 2751766563) (lf 2751766563)) (node (lf 113263322349706) (lf 7674593209172499939340) (lf 113263322349706) (lf 113263322349706)) (lf 1007723) (lf 105559156588555))) (node (node (node (lf 1335443) (lf 837755298369716252) (lf 1335443) (lf 1335443)) (node (lf 16040468655) (lf 1026926274868363328) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 972867685371379744) (lf 52232641372183) (lf 52232641372183)) (lf 3326251)) (node (node (lf 3288604689) (lf 1026922976333217832) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 7114276950) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 7969786166841337839658) (lf 15369789635) (lf 15369789635)) (lf 3244383)) (node (node (lf 18143888187405) (lf 1035922479140896812) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 134702523826218) (lf 14161600707) (lf 14161600707)) (lf 16040730801) (lf 94560953106443)) (node (node (lf 88858040197222780681601030) (lf 1116992771199811638) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 7674755338759085572108) (lf 1695823) (lf 1695823)) (lf 16510730430) (lf 136348770959432))) (node (node (node (lf 13221601413) (lf 954848888949997596) (lf 13221601413) (lf 13221601413)) (node (lf 11215908654132681342992) (lf 1026937269984591944) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711885013) (lf 7453232293481722200100) (lf 16711885013) (lf 16711885013)) (lf 3359031)) (node (node (lf 14161240211) (lf 136347495497768) (lf 14161240211) (lf 14161240211)) (node (lf 12685107357) (lf 125351439925338) (lf 12685107357) (lf 12685107357)) (node (lf 15369543845) (lf 891817192172601406) (lf 15369543845) (lf 15369543845)) (lf 3457383)) (node (node (lf 4228128799) (lf 1026915279752085548) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 7231790286609372577804) (lf 125908377182403) (lf 125908377182403)) (lf 2023669) (lf 94564040146955)) (node (node (lf 90068884478223274941366282) (lf 102260621770810) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 909808493555613716) (lf 13893198023) (lf 13893198023)) (lf 3178765) (lf 125351037190151))) (node (node (node (lf 1400971) (lf 8486511165991677591580) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 1035951066443415624) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034719) (lf 936849888569327652) (lf 53332690034719) (lf 53332690034719)) (lf 3522881)) (node (node (lf 10256632915856606773254) (lf 7114276904) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953575607) (lf 1103464381473275916) (lf 12953575607) (lf 12953575607)) (node (lf 2040037) (lf 999917876880851032) (lf 2040037) (lf 2040037)) (lf 3539315)) (node (node (lf 10625756950164884652048) (lf 8264979114614571089974) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15436669122) (lf 738667307118886924) (lf 15436669122) (lf 15436669122)) (lf 8121147447) (lf 1026920777309929483)) (node (node (lf 11068262641749675245580) (lf 1026922976333479994) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839167571) (lf 909809593067241494) (lf 5839167571) (lf 5839167571)) (lf 3227927) (lf 1117018061242564708)))) (node (node (node (node (lf 155659) (lf 8486276978811053899804) (lf 155659) (lf 155659)) (node (lf 3288719399) (lf 954868679890862144) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 909828290133966874) (lf 121510330671253) (lf 121510330671253)) (lf 3162407)) (node (node (lf 1695889) (lf 100060390408232) (lf 1695889) (lf 1695889)) (node (lf 7010591510958326464662) (lf 8486511196778003169364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1013431976714764496) (lf 1071957877524906022) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490133)) (node (node (lf 85232590831888008332066826) (lf 8412553061706957799468) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115624304816) (lf 134701180551200) (lf 106115624304816) (lf 106115624304816)) (lf 1648378493627318318) (lf 819740897712504843)) (node (node (lf 55528357437477) (lf 8486457137089800208438) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436432453) (lf 7453277316283856453644) (lf 5436432453) (lf 5436432453)) (lf 25502367852) (lf 105562445267008))) (node (node (node (lf 1089541) (lf 864776896402423836) (lf 1089541) (lf 1089541)) (node (lf 12819226791) (lf 8412724209487914467392) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348821) (lf 909820588183601184) (lf 53332287348821) (lf 53332287348821)) (lf 3457325)) (node (node (lf 11879456909) (lf 954868679756480552) (lf 11879456909) (lf 11879456909)) (node (lf 11585104749883086422042) (lf 123152416637014) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1035953273856082082) (lf 7674755355251759988778) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408225)) (node (node (lf 1279039888305586188) (lf 954857685043019820) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8338874188302428700867) (lf 108864000188486) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 130857723101360) (lf 116553870016523)) (node (node (lf 126455515504802) (lf 9150593966940080570422) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449747535) (lf 7453160227091591118868) (lf 7449747535) (lf 7449747535)) (lf 3162371) (lf 1026937269984591883))) (node (node (node (lf 188423) (lf 954848890023739420) (lf 188423) (lf 188423)) (node (lf 12953460911) (lf 6040502344) (lf 12953460911) (lf 12953460911)) (node (lf 12765696389844703002698) (lf 7305676355290286866468) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3391803)) (node (node (lf 5704425491) (lf 1026937269984591912) (lf 5704425491) (lf 5704425491)) (node (lf 864795044787617948) (lf 136347495776346) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13208400242012121219142) (lf 909834889216999492) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3441003)) (node (node (lf 6375596059) (lf 8412724198492798189612) (lf 6375596059) (lf 6375596059)) (node (lf 125357547602052) (lf 7969660049559096819724) (lf 125357547602052) (lf 125357547602052)) (lf 2023635) (lf 94567328989228)) (node (node (lf 102815948431523) (lf 102261695512634) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 7674584206371291693076) (lf 16040714439) (lf 16040714439)) (lf 3293453) (lf 9329000538))) (node (node (node (lf 3020136461) (lf 1026906484061798428) (lf 3020136461) (lf 3020136461)) (node (lf 837769598262853778) (lf 125351439925320) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101321423) (lf 7969876235535350530084) (lf 15101321423) (lf 15101321423)) (lf 3260743)) (node (node (lf 12282159251) (lf 1117015860944044072) (lf 12282159251) (lf 12282159251)) (node (lf 12819325111) (lf 134702523580428) (lf 12819325111) (lf 12819325111)) (node (lf 109412288176133265261609002) (lf 7674755370644922777670) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3424633)) (node (node (lf 2886000675) (lf 864791188845625398) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 909804095509102604) (lf 48933166964805) (lf 48933166964805)) (lf 2040055) (lf 864793387331960843)) (node (node (lf 11068532859376786243596) (lf 8412724206189379584058) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107619411) (lf 7453277321781414592534) (lf 6107619411) (lf 6107619411)) (lf 3162395) (lf 136347495776267)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822239228152575868956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243499) (lf 8486457142587358347328) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 7453340374375221149722) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3408169)) (node (node (lf 1433759) (lf 1035927976698888232) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651826838) (lf 1026937270387376212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709823844560) (lf 7969876236634862157862) (lf 123709823844560) (lf 123709823844560)) (lf 3424599)) (node (node (lf 711654513434574986) (lf 864785692227010604) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4765294659) (lf 134702523777060) (lf 4765294659) (lf 4765294659)) (lf 1958095) (lf 85767678558219)) (node (node (lf 125905692565667) (lf 1008906378532274230) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033730061) (lf 909828289194442764) (lf 5033730061) (lf 5033730061)) (lf 1941725) (lf 123151745351691))) (node (node (node (lf 2483200005) (lf 9150449837458353291292) (lf 2483200005) (lf 2483200005)) (node (lf 1450033) (lf 1026926275271098432) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 118759604551712) (lf 66526963769431) (lf 66526963769431)) (lf 3211569)) (node (node (lf 14027202705) (lf 1116998268757737512) (lf 14027202705) (lf 14027202705)) (node (lf 102816351084699) (lf 1117018059967332438) (lf 102816351084699) (lf 102816351084699)) (node (lf 59930162274341) (lf 909828291610361904) (lf 59930162274341) (lf 59930162274341)) (lf 3375461)) (node (node (lf 990878240020267148) (lf 9150539918246993887276) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5704818755) (lf 5682263784414951669772) (lf 5704818755) (lf 5704818755)) (lf 974899) (lf 125351036780555)) (node (node (lf 1333091880732508196) (lf 1035927976967716918) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989319) (lf 7305604288900155785236) (lf 6375989319) (lf 6375989319)) (lf 3260675) (lf 6040502283))) (node (node (node (lf 1179780) (lf 85769021210652) (lf 1179780) (lf 1179780)) (node (lf 12953460881) (lf 7114244168) (lf 12953460881) (lf 12953460881)) (node (lf 104576584825607806998102042) (lf 828759099465662500) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162431)) (node (node (lf 10537312403) (lf 123151745466408) (lf 10537312403) (lf 10537312403)) (node (lf 35738356211743) (lf 1035951066711900256) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007335) (lf 936857586492899398) (lf 15504007335) (lf 15504007335)) (lf 3285391)) (node (node (lf 12819095707) (lf 1026915280154820652) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 6051225687487578062860) (lf 56630687899719) (lf 56630687899719)) (lf 1728691) (lf 864791188308672523)) (node (node (lf 837764100167843978) (lf 8486457139288823463994) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6510223439) (lf 7453250299084138692628) (lf 6510223439) (lf 6510223439)) (lf 3260687) (lf 1026943867054456839))) (node (node (node (lf 6346382602072256233604) (lf 1116978477548781596) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 20669825044) (lf 136347495776328) (lf 20669825044) (lf 20669825044)) (node (lf 53332690018385) (lf 7969930278730879074340) (lf 53332690018385) (lf 53332690018385)) (lf 3490121)) (node (node (lf 1777815) (lf 1117019159478976552) (lf 1777815) (lf 1777815)) (node (lf 12819292319) (lf 1103472078591655956) (lf 12819292319) (lf 12819292319)) (lf 1941613) (lf 3539321)) (node (node (lf 15235063971) (lf 9150449851752004452406) (lf 15235063971) (lf 15235063971)) (node (lf 1477229061188665412) (lf 6272631652368769122316) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 16577781943) (lf 102260621656075)) (node (node (lf 130303739125901) (lf 1026922976736215098) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 882790193923620890) (lf 1744981) (lf 1744981)) (lf 3293467) (lf 864776894657396764)))) (node (node (node (node (lf 1597573) (lf 8486322014807327686684) (lf 1597573) (lf 1597573)) (node (lf 7449600047) (lf 1008911876090413120) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 7674755346455666966554) (lf 52232775721031) (lf 52232775721031)) (lf 3195179)) (node (node (lf 1187857) (lf 954865381221548072) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 1117009263874359380) (lf 16711622839) (lf 16711622839)) (node (lf 7181492323) (lf 8191264187117543702566) (lf 7181492323) (lf 7181492323)) (lf 3440987)) (node (node (lf 1286173) (lf 94563771940908) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 1103496268921569316) (lf 13624713411) (lf 13624713411)) (lf 1958125) (lf 85769020735499)) (node (node (lf 125355399856260) (lf 1116992771199778870) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495254455284219972) (lf 7453340366678639755276) (lf 1495254455284219972) (lf 1495254455284219972)) (lf 16577847519) (lf 126453166161992))) (node (node (node (lf 1351813) (lf 1026906483658915868) (lf 1351813) (lf 1351813)) (node (lf 26941055115281) (lf 1116998268758081600) (lf 26941055115281) (lf 26941055115281)) (node (lf 66526426865737) (lf 936856480001851424) (lf 66526426865737) (lf 66526426865737)) (lf 3424565)) (node (node (lf 1812127763) (lf 123151745351720) (lf 1812127763) (lf 1812127763)) (node (lf 846779546229620890) (lf 1026943867054456922) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 13134568224772871192612) (lf 7969885249331675054128) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3506533)) (node (node (lf 990895282651824268) (lf 1035922479141011500) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4899512325) (lf 6272559594774731063308) (lf 4899512325) (lf 4899512325)) (lf 811091) (lf 837764092583575563)) (node (node (lf 25841543503907) (lf 7822284280641524072506) (lf 25841543503907) (lf 25841543503907)) (node (lf 14027448523) (lf 738671705165398036) (lf 14027448523) (lf 14027448523)) (lf 3326211) (lf 9329000534))) (node (node (node (lf 352267) (lf 1035913683048022044) (lf 352267) (lf 352267)) (node (lf 483379) (lf 126450683035720) (lf 483379) (lf 483379)) (node (lf 123160135106716) (lf 7969786163542802956324) (lf 123160135106716) (lf 123160135106716)) (lf 3408193)) (node (node (lf 14295474325) (lf 136347495612456) (lf 14295474325) (lf 14295474325)) (node (lf 106115691405487) (lf 1117018059967381604) (lf 106115691405487) (lf 106115691405487)) (node (lf 9076870067985174806694) (lf 936859785516154954) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391859)) (node (node (lf 14966841503) (lf 1116987273641803820) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 7305604284502109274124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007253) (lf 954863182198259723)) (node (node (lf 26941055131661) (lf 1026922976333447226) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206735) (lf 7453367392674450538516) (lf 15101206735) (lf 15101206735)) (lf 3227925) (lf 1117015860944044043))) (node (node (node (lf 139275) (lf 954857684640038952) (lf 139275) (lf 139275)) (node (lf 65424633159703) (lf 1035944469373567060) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585320401457315920) (lf 7453277330577507614758) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457359)) (node (node (lf 14564139157) (lf 819749695953223724) (lf 14564139157) (lf 14564139157)) (node (lf 175926223028272) (lf 1103496267847827476) (lf 175926223028272) (lf 175926223028272)) (lf 893029) (lf 3391869)) (node (node (lf 12013887651) (lf 1008906378532159542) (lf 12013887651) (lf 12013887651)) (node (lf 6107553867) (lf 7674584201973245181964) (lf 6107553867) (lf 6107553867)) (lf 206716307161176) (lf 1116994970222805003)) (node (node (lf 6936768500368374268044) (lf 954868679756546112) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1531272257522516036) (lf 972862187813208090) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3490077) (lf 1026906483658653724))))) (node (node (node (node (node (lf 286725) (lf 7822194192156302082076) (lf 286725) (lf 286725)) (node (lf 8707709976289488437388) (lf 1035933474257174592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510330785989) (lf 828755800259641370) (lf 121510330785989) (lf 121510330785989)) (lf 3277089)) (node (node (lf 1187979) (lf 1035922479140667432) (lf 1187979) (lf 1187979)) (node (lf 105015777091735) (lf 116555346821204) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025212113) (lf 936849888703545382) (lf 123710025212113) (lf 123710025212113)) (lf 3391829)) (node (node (lf 50031738740763) (lf 9150404810258172526636) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389105) (lf 1103496267982045206) (lf 106115691389105) (lf 106115691389105)) (lf 15906676909) (lf 3539325)) (node (node (lf 3020202019) (lf 954863182332723254) (lf 3020202019) (lf 3020202019)) (node (lf 13826089098) (lf 828755799320117260) (lf 13826089098) (lf 13826089098)) (lf 1007707) (lf 1008911876090232843))) (node (node (node (lf 1597587) (lf 837755299711893532) (lf 1597587) (lf 1597587)) (node (lf 11745452199) (lf 1035933474257322048) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 101166210138144) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3375405)) (node (node (lf 5436088337) (lf 102261695397928) (lf 5436088337) (lf 5436088337)) (node (lf 32439015923739) (lf 136347495645270) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789603) (lf 891813892698193962) (lf 15369789603) (lf 15369789603)) (lf 3318163)) (node (node (lf 1279039888305635348) (lf 94565114118188) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235342531) (lf 134703329247300) (lf 15235342531) (lf 15235342531)) (lf 1941713) (lf 100059182333963)) (node (node (lf 88859811084653856798556166) (lf 8412724203990356328502) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 7969903243938975268876) (lf 5436465227) (lf 5436465227)) (lf 16510599358) (lf 116554004594699))) (node (node (node (lf 11074183301) (lf 8265096193911231774748) (lf 11074183301) (lf 11074183301)) (node (lf 11215908654132681310224) (lf 1035944469373550664) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16711950553) (lf 7674593222366639472676) (lf 16711950553) (lf 16711950553)) (lf 3408183)) (node (node (lf 7748434236364146507923) (lf 116554004594728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 1117018059967332442) (lf 12953559213) (lf 12953559213)) (node (lf 9003074083391570215076) (lf 909831590682116158) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539303)) (node (node (lf 6375612447) (lf 1035922479141044268) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 7305577262904345001996) (lf 125908377182341) (lf 125908377182341)) (lf 2007267) (lf 1008900880973791243)) (node (node (lf 90068884532267570048622602) (lf 1008908577555415098) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 936830091722489876) (lf 14966972619) (lf 14966972619)) (lf 3195149) (lf 125351037190155))) (node (node (node (lf 1663115) (lf 1008892085552283676) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 123152416637000) (lf 12282388627) (lf 12282388627)) (node (lf 53332690001999) (lf 7453340379872779288612) (lf 53332690001999) (lf 53332690001999)) (lf 3547567)) (node (node (lf 10256777031044682629126) (lf 136347495645224) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575599) (lf 76974068596748) (lf 12953575599) (lf 12953575599)) (node (lf 16644882660) (lf 1071975470918910040) (lf 16644882660) (lf 16644882660)) (lf 3252619)) (node (node (lf 1335331) (lf 8412553067204515938358) (lf 1335331) (lf 1335331)) (node (lf 15436726471) (lf 101164465258508) (lf 15436726471) (lf 15436726471)) (lf 7986798679) (lf 100064887128118)) (node (node (lf 11068532859376786292772) (lf 1035930175722438714) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107603027) (lf 828753600967917590) (lf 6107603027) (lf 6107603027)) (lf 3277079) (lf 126450951569419)))) (node (node (node (node (lf 548875) (lf 774704904928591900) (lf 548875) (lf 548875)) (node (lf 4228259887) (lf 954868680159297600) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 936849887898239002) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3227943)) (node (node (lf 1302667) (lf 100061598367784) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925158) (lf 1008922871877861460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709958095064) (lf 7453340380972290916390) (lf 123709958095064) (lf 123709958095064)) (lf 3539285)) (node (node (lf 102815008792731) (lf 837764095804915756) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115624272048) (lf 16443179040) (lf 106115624272048) (lf 106115624272048)) (lf 13503516619794991923246) (lf 837755296490422283)) (node (node (lf 6778331173) (lf 954863183674900534) (lf 6778331173) (lf 6778331173)) (node (lf 7315529803) (lf 7969786150348663422988) (lf 7315529803) (lf 7315529803)) (lf 2007277) (lf 116553870278663))) (node (node (node (lf 1409392645) (lf 8265006121918684200988) (lf 1409392645) (lf 1409392645)) (node (lf 16040452263) (lf 1008911876761583680) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603593) (lf 909823886718533664) (lf 48934106603593) (lf 48934106603593)) (lf 3506477)) (node (node (lf 14026940557) (lf 1008911876090232872) (lf 14026940557) (lf 14026940557)) (node (lf 105015911276715) (lf 1117015860944044118) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876069) (lf 7969903260431649685546) (lf 1876069) (lf 1876069)) (lf 3440993)) (node (node (lf 103914386186381) (lf 8265096202707324796972) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 134704134553680) (lf 1613893) (lf 1613893)) (lf 1007735) (lf 9328869416)) (node (node (lf 126456052375714) (lf 8486529194683838267446) (lf 126456052375714) (lf 126456052375714)) (node (lf 5302214727) (lf 6051225691885624573972) (lf 5302214727) (lf 5302214727)) (lf 3187075) (lf 116555346771979))) (node (node (node (lf 319495) (lf 85767947468828) (lf 319495) (lf 319495)) (node (lf 106114751766673) (lf 123151745466440) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765696389844703002650) (lf 7453250307880231714852) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3440955)) (node (node (lf 5704491029) (lf 116555346772008) (lf 5704491029) (lf 5704491029)) (node (lf 1564735) (lf 8486529217773582450784) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219110) (lf 936856486981271620) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457387)) (node (node (lf 4228112407) (lf 1008900881645305900) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276495052932) (lf 8191020978444014092300) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2023603) (lf 1116987273641295883)) (node (node (lf 6862972516324592599178) (lf 1116994970222919738) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 7969732111551181389844) (lf 16040845519) (lf 16040845519)) (lf 3162383) (lf 136347495645191))) (node (node (node (lf 80999653353768227677749252) (lf 9150611967044938924060) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 20669939748) (lf 1117018059967332424) (lf 20669939748) (lf 20669939748)) (node (lf 15101321375) (lf 7674737337554715590692) (lf 15101321375) (lf 15101321375)) (lf 3293511)) (node (node (lf 100066162565266) (lf 1035953265466703912) (lf 100066162565266) (lf 100066162565266)) (node (lf 12819325103) (lf 1103496267310956556) (lf 12819325103) (lf 12819325103)) (node (lf 109412288176133265261412394) (lf 7969903275824812474438) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3449251)) (node (node (lf 11208532131) (lf 7822284278442500816950) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852103) (lf 936825693675978764) (lf 48933703852103) (lf 48933703852103)) (lf 16712130743) (lf 102259413696523)) (node (node (lf 97318390292645) (lf 8486511182484352008250) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 909828289865531414) (lf 14295916739) (lf 14295916739)) (lf 3195163) (lf 136348770959466)))) (node (node (node (node (lf 1138821) (lf 819740899860201500) (lf 1138821) (lf 1138821)) (node (lf 7449468971) (lf 954868681233039424) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834291348) (lf 7969849208440028119066) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3457321)) (node (node (lf 1695903) (lf 100062672109608) (lf 1695903) (lf 1695903)) (node (lf 9076653868811560468630) (lf 9150611997831264501844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 7674737338654227218470) (lf 1859683) (lf 1859683)) (lf 3490135)) (node (node (lf 837756402579759242) (lf 8412580083304722071596) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 5033746499) (lf 101166076616740) (lf 5033746499) (lf 5033746499)) (lf 1958063) (lf 85767946993675)) (node (node (lf 125905692565637) (lf 1026920777310191670) (lf 125905692565637) (lf 125905692565637)) (node (lf 7315480589) (lf 936849886958714892) (lf 7315480589) (lf 7315480589)) (lf 1941693) (lf 125351037042695))) (node (node (node (lf 4630683653) (lf 954848888547246108) (lf 4630683653) (lf 4630683653)) (node (lf 26941189365801) (lf 9150611986836148224064) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526426882121) (lf 122058139484192) (lf 66526426882121) (lf 66526426882121)) (lf 3309873)) (node (node (lf 1204243) (lf 116553870278696) (lf 1204243) (lf 1204243)) (node (lf 855787295844221098) (lf 126450951569494) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1603340847750594628) (lf 972878686393663536) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3391845)) (node (node (lf 990895282651873428) (lf 94564040491052) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 6778560579) (lf 666609712812425228) (lf 6778560579) (lf 6778560579)) (lf 1007715) (lf 9329000488)) (node (node (lf 162730472685604) (lf 9150620988537844842550) (lf 162730472685604) (lf 162730472685604)) (node (lf 7449731143) (lf 7453178241490100633620) (lf 7449731143) (lf 7449731143)) (lf 3285391) (lf 123151745466379))) (node (node (node (lf 1138699) (lf 1116978477548617756) (lf 1138699) (lf 1138699)) (node (lf 864788446912544912) (lf 136347495612488) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101305045) (lf 7231916400593078714404) (lf 15101305045) (lf 15101305045)) (lf 3211583)) (node (node (lf 14295408787) (lf 125351037157416) (lf 14295408787) (lf 14295408787)) (node (lf 96111964126363120197550110) (lf 9150621011627589025888) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16040911047) (lf 972886383511928902) (lf 16040911047) (lf 16040911047)) (lf 3342703)) (node (node (lf 14966579355) (lf 9150611975841031946284) (lf 14966579355) (lf 14966579355)) (node (lf 47834057990211) (lf 6272586616372495335436) (lf 47834057990211) (lf 47834057990211)) (lf 1108019663920054450) (lf 100060390408199)) (node (node (lf 837765199679471754) (lf 954865382698156090) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510223433) (lf 7453277320681902964756) (lf 6510223433) (lf 6510223433)) (lf 3293455) (lf 1026943867054456843))) (node (node (node (lf 702640716170477700) (lf 819749693805658152) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1499191) (lf 116554273046612) (lf 1499191) (lf 1499191)) (node (lf 53332690018337) (lf 828755801064947750) (lf 53332690018337) (lf 53332690018337)) (lf 3391821)) (node (node (lf 14564139159) (lf 136347495776296) (lf 14564139159) (lf 14564139159)) (node (lf 7084410014100092207262) (lf 1103473178103300116) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 7315742821) (lf 3187075)) (node (node (lf 11476983971) (lf 954863182198407222) (lf 11476983971) (lf 11476983971)) (node (lf 1477229061658452038) (lf 828752500785184780) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 2039929) (lf 1026922976333217803)) (node (node (lf 97318390243469) (lf 9150611983537613340730) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972369429) (lf 891797393312579610) (lf 48933972369429) (lf 48933972369429)) (lf 3375389) (lf 85766739132444)))) (node (node (node (node (lf 1204363) (lf 819740901202378780) (lf 1204363) (lf 1204363)) (node (lf 11879702699) (lf 1026926274868330560) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 8191264180520473935898) (lf 52232775720983) (lf 52232775720983)) (lf 3244331)) (node (node (lf 2214731789) (lf 102260353220648) (lf 2214731789) (lf 2214731789)) (node (lf 16711688377) (lf 123151745499222) (lf 16711688377) (lf 16711688377)) (node (lf 6913024067) (lf 7969930279830390702118) (lf 6913024067) (lf 6913024067)) (lf 3473755)) (node (node (lf 18143888236565) (lf 94564040376364) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 1103500666968145956) (lf 14161584323) (lf 14161584323)) (lf 16040960209) (lf 85771235967004)) (node (node (lf 1026915284114751620) (lf 1008906378532306998) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495254455284219916) (lf 7453367388276404027404) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 16577847487) (lf 9329000520))) (node (node (node (lf 1613957) (lf 1035913683047874588) (lf 1613957) (lf 1613957)) (node (lf 35737416605713) (lf 116554004594760) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769417) (lf 936859778536783904) (lf 66526963769417) (lf 66526963769417)) (lf 3473717)) (node (node (lf 10403094675) (lf 125351037042728) (lf 10403094675) (lf 10403094675)) (node (lf 855786745484361882) (lf 123152416637018) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1603340847750348836) (lf 7674755358550294872112) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3539301)) (node (node (lf 1302559) (lf 94565114232876) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 6493920523659648335884) (lf 55531042054213) (lf 55531042054213)) (lf 811059) (lf 864785690750451723)) (node (node (lf 32438747504683) (lf 9150449853951027707962) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448519) (lf 101165002129428) (lf 14027448519) (lf 14027448519)) (lf 3449251) (lf 136347495612427))) (node (node (node (lf 614411) (lf 85769021243420) (lf 614411) (lf 614411)) (node (lf 417811) (lf 7114276936) (lf 417811) (lf 417811)) (node (lf 1826911) (lf 882806693040783396) (lf 1826911) (lf 1826911)) (lf 3440961)) (node (node (lf 14295408773) (lf 123151745499176) (lf 14295408773) (lf 14295408773)) (node (lf 106115691405471) (lf 1117019159479009382) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892581) (lf 972888582535184458) (lf 1892581) (lf 1892581)) (lf 3424627)) (node (node (lf 53330676293663) (lf 837769591081353270) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217821735768159698950) (lf 7453178237092054122508) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023543) (lf 100061598367755)) (node (node (lf 24741897609229) (lf 1035930175722405946) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206673) (lf 7674728321559367811092) (lf 15101206673) (lf 15101206673)) (lf 3277077) (lf 125351439925259))) (node (node (node (lf 385041) (lf 94563771711528) (lf 385041) (lf 385041)) (node (lf 11437512784544503578662) (lf 116555346788436) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1585320401457315872) (lf 855785095410728998) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178833)) (node (node (lf 1777849) (lf 819749696221659180) (lf 1777849) (lf 1777849)) (node (lf 175926223028256) (lf 1103500665894404116) (lf 175926223028256) (lf 175926223028256)) (lf 7315693613) (lf 3416479)) (node (node (lf 15235113123) (lf 1026920777310076982) (lf 15235113123) (lf 15235113123)) (node (lf 7181295691) (lf 7969732107153134878732) (lf 7181295691) (lf 7181295691)) (lf 25233924184) (lf 1116994971498381370)) (node (node (lf 8707709976289488486564) (lf 105558888218688) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1531272257522515988) (lf 7231862351899992031258) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3522845) (lf 85769020833820))))) (node (node (node (node (node (lf 548869) (lf 774704903586414620) (lf 548869) (lf 548869)) (node (lf 1433647) (lf 105560230395968) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 7453250302382673575962) (lf 117112149942421) (lf 117112149942421)) (lf 3293473)) (node (node (lf 1302673) (lf 94565113888808) (lf 1302673) (lf 1302673)) (node (lf 101717107859607) (lf 1117009263874228308) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025179345) (lf 972878685722574886) (lf 123710025179345) (lf 123710025179345)) (lf 3424597)) (node (node (lf 50031738707987) (lf 837764093523214380) (lf 50031738707987) (lf 50031738707987)) (node (lf 869299194305118384) (lf 1103500666028621846) (lf 869299194305118384) (lf 869299194305118384)) (lf 1957999) (lf 3383707)) (node (node (lf 6778298403) (lf 8265096208204882935862) (lf 6778298403) (lf 6778298403)) (node (lf 13624688778) (lf 7453250294686092181516) (lf 13624688778) (lf 13624688778)) (lf 1007675) (lf 1026926274868150283))) (node (node (node (lf 1597603) (lf 9150422815860589019164) (lf 1597603) (lf 1597603)) (node (lf 12819226795) (lf 105560230543424) (lf 12819226795) (lf 12819226795)) (node (lf 103367511405016791359471638) (lf 909818389160312864) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3391789)) (node (node (lf 5436219409) (lf 1116994970222805032) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957909034) (lf 1026943867054456918) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504007363) (lf 909828291207708714) (lf 15504007363) (lf 15504007363)) (lf 3342687)) (node (node (lf 1279039888305635340) (lf 1116987273641525292) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161633475) (lf 107764488560708) (lf 14161633475) (lf 14161633475)) (lf 1941681) (lf 105557411561483)) (node (node (lf 88859811120685952352403462) (lf 8486511180285328752694) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 8191264172823892541452) (lf 5436465223) (lf 5436465223)) (lf 15973728446) (lf 116554273030155))) (node (node (node (lf 13221666949) (lf 8412670146501176623132) (lf 13221666949) (lf 13221666949)) (node (lf 106114751783085) (lf 116555346772040) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354476007636) (lf 828755800930730020) (lf 136354476007636) (lf 136354476007636)) (lf 3522871)) (node (node (lf 1220629) (lf 116554273030184) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 126450951569498) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 972881985465417790) (lf 1892455) (lf 1892455)) (lf 3359083)) (node (node (lf 2080595991) (lf 94565114265644) (lf 2080595991) (lf 2080595991)) (node (lf 125358554259650) (lf 7453151215494289850380) (lf 125358554259650) (lf 125358554259650)) (lf 2007219) (lf 1026915279751708679)) (node (node (lf 90068884532267569981440010) (lf 1026922976333332538) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 972858889278324756) (lf 16040714443) (lf 16040714443)) (lf 3244301) (lf 126450683035659))) (node (node (node (lf 1155085) (lf 9150593952646429409308) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 1117015860944044104) (lf 12550824099) (lf 12550824099)) (node (lf 52232909938767) (lf 7305793448880598712356) (lf 52232909938767) (lf 52232909938767)) (lf 3457347)) (node (node (lf 10256777044239291965446) (lf 1026943867054456872) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953575583) (lf 1103472078054785036) (lf 12953575583) (lf 12953575583)) (node (lf 61030076604459) (lf 7453376426261984362564) (lf 61030076604459) (lf 61030076604459)) (lf 3375481)) (node (node (lf 2617548835) (lf 837769593363054646) (lf 2617548835) (lf 2617548835)) (node (lf 126457663250626) (lf 882782497342226444) (lf 126457663250626) (lf 126457663250626)) (lf 7986798647) (lf 1116992771199516683)) (node (node (lf 11068532859376786292748) (lf 102261695660090) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5704933443) (lf 7453232285785140805654) (lf 5704933443) (lf 5704933443)) (lf 3293463) (lf 1117019160754192486)))) (node (node (node (node (lf 286739) (lf 9150359765465805717532) (lf 286739) (lf 286739)) (node (lf 7449485359) (lf 8265096213702441074752) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406036) (lf 999900282681540634) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260711)) (node (node (lf 1433739) (lf 1008906378532012072) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925142) (lf 9150593983432754987092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709958095056) (lf 7305793449980110340134) (lf 123709958095056) (lf 123709958095056)) (lf 3359063)) (node (node (lf 102814874558611) (lf 9150422824656682041388) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115490054320) (lf 134704670638112) (lf 106115490054320) (lf 106115490054320)) (lf 1648378493627121710) (lf 864776894657298443)) (node (node (lf 3020201989) (lf 9150539923744552026166) (lf 3020201989) (lf 3020201989)) (node (lf 5436432397) (lf 882806691430170636) (lf 5436432397) (lf 5436432397)) (lf 2007261) (lf 6040387595))) (node (node (node (lf 2483134469) (lf 8412580074508629049372) (lf 2483134469) (lf 2483134469)) (node (lf 16040583343) (lf 9150593972437638709312) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882133) (lf 108863999754272) (lf 66526426882133) (lf 66526426882133)) (lf 3522861)) (node (node (lf 1450129) (lf 1026926274868150312) (lf 1450129) (lf 1450129)) (node (lf 105015911276699) (lf 1035953265466703958) (lf 105015911276699) (lf 105015911276699)) (node (lf 59930162520101) (lf 8191264189316566958122) (lf 59930162520101) (lf 59930162520101)) (lf 3490145)) (node (node (lf 121506572230797) (lf 8412670155297269645356) (lf 121506572230797) (lf 121506572230797)) (node (lf 4899512387) (lf 134704671424600) (lf 4899512387) (lf 4899512387)) (lf 974947) (lf 123151745089547)) (node (node (lf 126456052433063) (lf 1026920777712959542) (lf 126456052433063) (lf 126456052433063)) (node (lf 6375989323) (lf 828747003763834900) (lf 6375989323) (lf 6375989323)) (lf 3195139) (lf 1117009263874179079))) (node (node (node (lf 581639) (lf 1026906483659030556) (lf 581639) (lf 581639)) (node (lf 12953460909) (lf 125351037157448) (lf 12953460909) (lf 12953460909)) (node (lf 12765696389844702937114) (lf 7674611236765148987428) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3506491)) (node (node (lf 5704425477) (lf 1117009263874179112) (lf 5704425477) (lf 5704425477)) (node (lf 35738356244535) (lf 1026943867457142880) (lf 35738356244535) (lf 35738356244535)) (node (lf 13208400238163494748198) (lf 972885284000301124) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506539)) (node (node (lf 6375596055) (lf 9150593961442522431532) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276495052932) (lf 8781316788803793485836) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1859795) (lf 1116987274916986924)) (node (node (lf 783720904639398026) (lf 8265096210403906191418) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 828753600833699860) (lf 1712209) (lf 1712209)) (lf 3211535) (lf 136347495645195))) (node (node (node (lf 95118293082253) (lf 1035913683316555804) (lf 95118293082253) (lf 95118293082253)) (node (lf 20669939732) (lf 126450951569480) (lf 20669939732) (lf 20669939732)) (node (lf 123160269275294) (lf 7969885242734605287460) (lf 123160269275294) (lf 123160269275294)) (lf 3408201)) (node (node (lf 1237141) (lf 125351439925288) (lf 1237141) (lf 1237141)) (node (lf 12819325087) (lf 1103500665357533196) (lf 12819325087) (lf 12819325087)) (node (lf 109412288167125515646877738) (lf 8781560015069509140550) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3473785)) (node (node (lf 11476967587) (lf 864791190053584950) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852101) (lf 972854491231813644) (lf 48933703852101) (lf 48933703852101)) (lf 2023655) (lf 954865381221548043)) (node (node (lf 97318390292621) (lf 9150593969139103825978) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 738675003700281370) (lf 14295916691) (lf 14295916691)) (lf 3244315) (lf 774704900767809564)))) (node (node (node (node (lf 1204357) (lf 8264961085922410414108) (lf 1204357) (lf 1204357)) (node (lf 4228243495) (lf 9150539929242110165056) (lf 4228243495) (lf 4228243495)) (node (lf 48934106587207) (lf 7674728324857902694426) (lf 48934106587207) (lf 48934106587207)) (lf 3522857)) (node (node (lf 1695919) (lf 1116992771199516712) (lf 1695919) (lf 1695919)) (node (lf 12953526455) (lf 1035944469642133588) (lf 12953526455) (lf 12953526455)) (node (lf 6913040483) (lf 7969885243834116915238) (lf 6913040483) (lf 6913040483)) (lf 3359067)) (node (node (lf 837755303000948874) (lf 864785693569187884) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 97322144410151951708749891) (lf 1103489671851704356) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 16040911055) (lf 1008892084880637963)) (node (node (lf 94569074278532) (lf 1035927976699150390) (lf 94569074278532) (lf 94569074278532)) (node (lf 7315529797) (lf 972878683977744396) (lf 7315529797) (lf 7315529797)) (lf 1810621) (lf 125351037042699))) (node (node (node (lf 1155205) (lf 85767678918684) (lf 1155205) (lf 1155205)) (node (lf 35737416622125) (lf 1035933474525855808) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287332425) (lf 909831583300042784) (lf 53332287332425) (lf 53332287332425)) (lf 3375413)) (node (node (lf 1543675923) (lf 5771952168) (lf 1543675923) (lf 1543675923)) (node (lf 855787295844221082) (lf 1117019159478976598) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1603340847750594596) (lf 7453340386469849055280) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3424613)) (node (node (lf 990895282651873420) (lf 1008900880974135340) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5704851525) (lf 6051198665889813790732) (lf 5704851525) (lf 5704851525)) (lf 1007699) (lf 136347495235595)) (node (node (lf 162730942472228) (lf 1116992771199942710) (lf 162730942472228) (lf 162730942472228)) (node (lf 7449862223) (lf 7674539170375017906196) (lf 7449862223) (lf 7449862223)) (lf 3293443) (lf 126453166162006))) (node (node (node (lf 106507) (lf 1008892084881145884) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 123151745499208) (lf 1466419) (lf 1466419)) (node (lf 15101304989) (lf 7305703376888051138596) (lf 15101304989) (lf 15101304989)) (lf 3350935)) (node (node (lf 117108525670547) (lf 126450683002920) (lf 117108525670547) (lf 117108525670547)) (node (lf 11732417495893935505438) (lf 1117015860944126048) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 16040911015) (lf 999907981276201030) (lf 16040911015) (lf 16040911015)) (lf 3482023)) (node (node (lf 12819095703) (lf 1035922479409578028) (lf 12819095703) (lf 12819095703)) (node (lf 56630151012419) (lf 828747003226963980) (lf 56630151012419) (lf 56630151012419)) (lf 2040053) (lf 100060390408203)) (node (node (lf 1417261) (lf 9150539925943575281722) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 909828289731313684) (lf 6510223377) (lf 6510223377)) (lf 3326223) (lf 123152416636939))) (node (node (node (lf 774698310208405636) (lf 864785690750451752) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 30239992635415) (lf 1008922871206690900) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332689952801) (lf 7453250308979743342630) (lf 53332689952801) (lf 53332689952801)) (lf 3457357)) (node (node (lf 1515669) (lf 819749695013699628) (lf 1515669) (lf 1515669)) (node (lf 1581121) (lf 134702523645972) (lf 1581121) (lf 1581121)) (lf 893035) (lf 3219847)) (node (node (lf 12013854883) (lf 100061330079798) (lf 12013854883) (lf 12013854883)) (node (lf 1477229061658452036) (lf 7231862344203410636812) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 206716307161176) (lf 102261695397899)) (node (node (lf 103915460010125) (lf 9150620990736868098106) (lf 103915460010125) (lf 103915460010125)) (node (lf 46734814781461) (lf 909811792090497050) (lf 46734814781461) (lf 46734814781461)) (lf 3440925) (lf 85767678656540)))) (node (node (node (node (lf 1335435) (lf 9150404801462079504412) (lf 1335435) (lf 1335435)) (node (lf 11879702695) (lf 105560230510656) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 8781559990880253329434) (lf 48934106488855) (lf 48934106488855)) (lf 3260715)) (node (node (lf 3288473613) (lf 102260621656104) (lf 3288473613) (lf 3288473613)) (node (lf 136352328261814) (lf 125351037190230) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181459523) (lf 828759099868315690) (lf 7181459523) (lf 7181459523)) (lf 3490139)) (node (node (lf 18143888236557) (lf 1008900880974020652) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 134702523793446) (lf 15235326147) (lf 15235326147)) (lf 1958097) (lf 1116978477548142603)) (node (node (lf 125355869642884) (lf 1026920777310224438) (lf 125355869642884) (lf 125355869642884)) (node (lf 1495254454881517580) (lf 7453376395475658784780) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 16040845503) (lf 136347495497735))) (node (node (node (lf 10000375941) (lf 85769021095964) (lf 10000375941) (lf 10000375941)) (node (lf 35737416572945) (lf 116554273030216) (lf 35737416572945) (lf 35737416572945)) (node (lf 136904298930389) (lf 972891874627551264) (lf 136904298930389) (lf 136904298930389)) (lf 3506485)) (node (node (lf 10403111059) (lf 126450682888232) (lf 10403111059) (lf 10403111059)) (node (lf 12953559227) (lf 1117015860944044122) (lf 12953559227) (lf 12953559227)) (node (lf 15369789637) (lf 8191264192615101841456) (lf 15369789637) (lf 15369789637)) (lf 3359079)) (node (node (lf 2214846491) (lf 1116987273641639980) (lf 2214846491) (lf 2214846491)) (node (lf 6778691653) (lf 828743704692031500) (lf 6778691653) (lf 6778691653)) (lf 679987) (lf 954857684640038923)) (node (node (lf 32438613270563) (lf 954865381221662778) (lf 32438613270563) (lf 32438613270563)) (node (lf 14966989007) (lf 882786895388737556) (lf 14966989007) (lf 14966989007)) (lf 3547567) (lf 136348770959446))) (node (node (node (lf 1155211) (lf 1116978477548650524) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 136347495645256) (lf 3959873587) (lf 3959873587)) (node (lf 53332690034775) (lf 891813892295540772) (lf 53332690034775) (lf 53332690034775)) (lf 3473729)) (node (node (lf 117108525670533) (lf 125351037190184) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575611) (lf 16442679328) (lf 12953575611) (lf 12953575611)) (node (lf 16711999717) (lf 1071967774337515594) (lf 16711999717) (lf 16711999717)) (lf 3473779)) (node (node (lf 53330676293661) (lf 837769592020877366) (lf 53330676293661) (lf 53330676293661)) (node (lf 13826056386) (lf 7674539165976971395084) (lf 13826056386) (lf 13826056386)) (lf 8121147495) (lf 100064886997046)) (node (node (lf 59926403964941) (lf 102261695627322) (lf 59926403964941) (lf 59926403964941)) (node (lf 123159329751184) (lf 7674755343157132083220) (lf 123159329751184) (lf 123159329751184)) (lf 3162391) (lf 125353654567012))) (node (node (node (lf 647185) (lf 94564040146984) (lf 647185) (lf 647185)) (node (lf 11437512784544503578646) (lf 1117009263874195540) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1585320401457250336) (lf 882806693175001126) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244369)) (node (node (lf 118759605059732) (lf 8264961094718503436332) (lf 118759605059732) (lf 118759605059732)) (node (lf 175926222913568) (lf 1103472078725873686) (lf 175926222913568) (lf 175926222913568)) (lf 892973) (lf 3441021)) (node (node (lf 8338730055520019054755) (lf 1035927976699035702) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107521091) (lf 828753600296828940) (lf 6107521091) (lf 6107521091)) (lf 16711884985) (lf 954868679756480523)) (node (node (lf 8707655931444491223180) (lf 105559156654144) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1531270608053633044) (lf 7453223280784909303834) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178785) (lf 1116978477548240924))))))
set_option maxRecDepth 524288 in
private def p26263 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x52415180bb03b6071431086a50be617c4084407580ea05346038be9029202a410685cf0bbe1bd42ff86311856028c17c8161023637a4336414d847e2f840a680a317ed053613c814d02d608345fb82f90caa1b943068c0a8cab016c05486030c3a05840e1811b03ae19b2306c04d0bc638d416ac0f7176908fe0b5805b009a08340a482a3038e187430d86e50dee178c30686010caa37cc0518be304f2367411f82d49be705242e78bed17c60be40b0811d01ee2eaa2e7c149009a09e46fd4075980601d40518c2680eb31dc01b80a900be01d42e745ed85f2090a2e7cbe701760524151805b021217b437b86011c46309a041c61d0c361b9437b85e30b9e020c07245f1823e309a041c467010517ae0e385cd9be617c22d6c6f50bd5029e051805d014e11e42d685cc9c6b02dc0714e33831a343a718c16d0335031607580c49a23018c6884e2f877e14aa2e9c5d3010538b60788294814f0e940534da9809a36a2715c01900a538a61f58d169c4f02cc712c3bf0131177636985dc9c470be40b04e21870222e270fc4d70355387636d86c080eb046c03a4e1b8422367270cc063043a026270bc251013118d6041863501c90e2603283889c2b087c04c438580ca0f141c24e138ad2344a708c3bb1b8d383e031822903aa009c1e383889c1b01941e383848baf175c0414d2188ee3482705c5cd01051b6e37e86db0a813826127830a85ab0a8c16a4e078856058a702c47707b1380e17b81d704a936a605d814700b60a8c13c81091bf636e42f745af8026020c6d485ae9c031a943104dab80c636aa6ffc16f040137f62e780829a43020c1ec8d210b9937ee05d80e29bf30fac22f844c8c731bf431c4df784720bfa325c6fd0c9537d66dc86029be71b4c30f4df1877a37be18c835e9bdb188435285ca9bd702ac0fa82549bd3075c1214de78dd619726f2c21f0351378e2bc8de18b161ba437e86fa9bbf18f430ac6d70c2937766c3826e9bb71ab423e46998dfa1a626bcc5630af119266bc86488dd71bb437545d58baa020a6ecc29706111a1637e86849baf096c13745c185f617043244dd584b609b26e9c0a90cd9372e12d8dca9ba3070c0418da90c35186637a86189b9f158c6df4dcd8dca1832122c2f70489029e05380829b9709b46b582a89b931c1c3244dc780ca0e126dfc26d1b0f361c2bc407780be01da120c61b1b7e090231cc63904d9171637b85c49a2715042c58d130db1371637b861a9b8701346e1466d80be00dc03945d18ba2020a334c6e50cd1184630886a50cd9370e0b581a49b8300ec0294dbf8dee18ca6dec065077602626ddc635010516d62da80829b731b942f146358bc61b942e845b58b6a174a2dcc5b90c6936de37a85de9b6b1b4c2f845e5831a2a9a2dac5b50bca038a6d9c05f00e936c60a380e28c171bd43054daf852e0c3a6d6c6f70bd936ae0b781d49b531bdc2e745ad8b5a369e2ff8162822b018408a4da5810e09526d1c5e50da6183a6d0c6010bb31bdc2ec419f80c6067a695c0651a55367e2dc86108d931bf4364419f844e07420ccc1990032067a08cc061023136760b581a2823302fc08c4d9b86320d8a6ccc01b004e065a6cbc03d1a391be637c858a9b2b018408c4d938792122a323c5110b4516fe2df86469ad735ac324417782ee05e42aa4d918ad6363e2218d8d8aae0a742c04d8b8abe15da6c4c1030249361e3748d858dfa18e22bdc6e90af516f62de86eb0aed360e37585bd0cba0bea6c0c33707f535fe2b28353084935f62b68d718aae0a6c2c0447f8b1611fc6b886fa8cb305c401445c18b8219626bdc68707f935e62e0865905f935de32c86438e0e190a6bac47b1ae71a146b8c6fd0d5535be0af82fc9adb036c09a463b8c760bf42de865c9ad71c1c31b4d6984de05ce2c581730c75359e1ea847a9acb09640d0827c8dbb1b742a046878dda1a1a34bc6970e0e17d26b1c56b0b45358634f86b10c9d357e3418d5d8e0e1a5a6adc6970e0e1b9a6acc44d0a821a6c37686dc9aaf1094341868f8e0e1a3a6aac2b70572099c0e74d539a9615526a8c5f71a9f1bb431d4d4d84a6092c04c451b8a3616626a5c023004a12aa6a4c17d0452073a6a3c2c70b31351611281ce9a8715dc23d86ad8dd61bb43564d41885a34fe1f183fa9a7b005c01283489a770adc15d806302de089c0e74d3985be0ada69bc06507860c841c44d3585820aea329c087011611ba16bc20d04860b5c31886f50ca5001e16285988003001c0018001074e0db420f835901ca34ce3358d318da61792697c4bd1a5b162c35b81738dda1bfa0b8c17102e61552695c3c5071134a61e680989a4f24fc16089e09a4b155c2b585809a4702bc0294d218dea19f268fc4850b310e0e032831b07050d861de831906c13476058805287070eec1c14d1b877a0d7a68cc58b05f61bec37e865a9a2f16141c084f7089634562c586971a271c1c37c4d1184520742276c58509ee0e042764d0f8af212dc37486b58dfa1ad2686c1e51a17162c31586d70e0134262c2838108a1341e06181129a0b10f42be4d038ac615ea680c3ed07de00a267fc57b19fb14cc1364cfb8b0e097c16782a699f3161422f83eb0895286e21883d519e5280650d8433086a280250dc9fd087a286a67bccf712ee10f44c94cf7886610d44bd4cf5834206ca679c35306e1) (q (ReplayFast.packedGroup 6 0x181432b8dfd1b62039408581630342020c1f5844b07a61a746ae86a908f6142c20f83b880032de407b8133174604fc5a38035173a341c04580fd174a00046f78b9e84ef028c13d8b79048a04cc5d1813f00b202ec6e0808b01fa2e9423c827701ee186c0b142778c0617fc6dc85b10cca0394188835506be2e7a120c16b048209dc07b8293005a091213bc24102d6082c13d824581e22d42120c0a30482091407b816b0e062d1c01a8d971739091607b816b027e028c105861b04ee0a4c0168ba316f203f45d2847902c609146e0429381461c0c5a3427783b200bc0198b46848305ac051820b04f603dc13b80b1048237045bc427b8146047c7204277852609ec13b80bb02d604fc02c80a30416013430d85cd0b0e39045d18b47048203f45d284790c0d39060ed86fc9c7f2fdc7058c2a8013300c0048c769c7b17fc0b08e3b84da361432d82fa9c7311e40b14e37877a0f7a71ac5250b31386e013834a9beb155c2cc447588ea10740b18df501c903a621180e89bf719946d34dc38ca21502305c3f901a1181e0b186030bb637342d88dc3093a37ea122c0870112082430385ff0b7209143054ded9bda0bd22eec5dd0b65382e004816b041205345b58c3103b6027c0e18e010b9603dc0ff4619806e014a305c16b0c1618640d181c704ea0a8417a4e07854a344a2e6c1090b9a071a702c0411b6537ee0688dd507ce37e62dd86369bdb08bc2d04dcb877a0d9a383c0371b6507fe5b5861b03fe2f0a381c1db0e0507fe016806c83f707fc2ca81fa848305ac10481d904811c1669684ba8e07082412040098012309a37dc3bf07bd1a5634a867a8c67357422540098012320a002c06d000a070a004c6fb01ee0022230c0bb027e171c2e185c91b7216b430280e30212058413a82a105ee0bd2004c20901462e040ed811f005e04fc02d8bd10c6602e4016806d0b8e170c2e485db0b5a186430280d10216070c0b183e51baa002431b86651aba118422546fb81521bea380c0ad00ed0d3618c834c8dff00fc03c402f805e05a437ec06d1bda070a37dc13f01e203dc07e8be717a2326405d811d0df6370462146fb814608240ec81690066070c30e861f0bb636e430280d11c0e039218fc58b0cc60bf218ec31f063a155237ac6430c6d090612081c28c1f048430746ed8dc61abc23d46e581e22fa2370c3e51b01183e05c85e2852737a43078d311b610a2e145854d05251846308835a8107053c04145e38426178a36ec3a91c091b5e0a08e348dab161c6e544f18b0613c2277c58309dd13ae2c184ea89d3160c27444538b0a114a227c585089d112e2c2844a8213016408441a3809a068a0e1c05b0385042e02c810a86b7013c1ad406d80ae01b21acc04f06b10d76027835c834f01340d341a5809a0692074c04b01d1039602580e481cf012c07340e38096038a0e3c05b038d0a9e2c382a688a31614228444d8b0a1132155c58705550aa62c382a8838b016c0e246d38dda1b72349c6ed0d251ade37686b68d631bf437046758dfa19d2313c6fd0c4d16c637285b08bb71b942ed46658dea382a2d5c6f50b55198e33286628ca3199432846418cca1902317c6650c5d185e33286168bfb19942fe46af8d621aba34fc6b10d3d1a5635886948d171ac434546798d6219e2339c6b10ce517ee35885fa87731b5c1dc43178dae0c5a366c6d70d991b0e36b86c28cef1b5c33b46718dae19c235cc6d70d7116ee38385ba8d8f1c1c36346bf8e0e1afa32bc6570da91a9e32b86a68d03195c34046058da618122c5c7050b151b8e381858a8dc31bec2c546df8e02162a36cc6ff0b15150637185408cf71b842a046678dbe15022ddc6d90a810ee633d83b8862f199c18b40138b76004a2dbc5b7002516ce2d980128b6316c400945ab8b56004a6f9c22705be07526f4c04d1c3536c605d804b1b6135b622c8d6c8c6304fc3184d9d8b0a37e26a4c0631a9135160318d449a0f0124029407980be01e21c3c065070d075603181d4839b018c0e641cf80c6073a0e8c06303a1074e03181d2881f156c207407380be01ca262c559098910562ad84148823156c208440d8ab61032209c55b082516062ab8580996f0184683411380c2044a088c0610221045e03081168def00ec69141338162370203ac075026603c466246a589460caa32ac1d7032d18ce02d8b8117a2076c05c8121038a1734084463180b202e408e81088c5707a4310c63d04871b5c315420d858a07f2099c075026603c4659413380ea090c1068620826304cc2cb81308c4303c4653461b8c36047c08e8b468c372dac0908bc2841b08342f8c0f1181508360b5820d0be2178c05c860d81e203bc5eb45f181e203bc2f5cc31023a2f5a2f1c05b02920a8c2f58108848703c4641407580ea323465b8c131952082c02c816b186e028c0a68b9b03b6047c0e186210d4a172c036802d17b203dc662414d806e02a4029407580ea302463d8ca117d60164151821702d6178a03ac075029a090c6038be9170e027c61582f9023e05242e78df502c1090e106805b02d6090c5f08b5102920a8c04f81db038e188435285cb0be62f8c08f806d00060422121c16b00b608342f88b5d17ee027c0ed82f90386186c37b8633048517c60b5805b041a0a8c2f1c1c70bbf187411fc6e50bc6173a0a6c20d18ee300c5f38b8100b6) (ReplayFast.packedGroup 6 0x1f1a2efc0fb026917362c5852d0aed0aae37c825b1b920aaa2e5c6770d39170e127852a8b7b096c15545b782de073a2d6c05d00b60e8a286cde10aed127602c805702be049a230cd9d07a716f434d43b9877e0f7404c43a3893213ba1abc3e508a10c5e00b819685ab387426642a3808636ca108c02d0096027403686d71b6e170a036c12300d9077e22b813a838f2ea42648b9e838701b416a816282d702bc0b2c03d00a50526108816b0df90286021807680ff11642cc407d8ae21682002c32506461552000c001000a026c615809d0c322e1a03ac31d069100060028001038e2d7404e8bf6800300140b2800100ea01f405080f700fd028603e803f029101f60e3807d00ff2e4c04e8c3080fb08840b5807f00fa026c026830501e2095430d81df0262075c05c81c30c3a188c70085db1b72195c3fe80a1013a02945a88ba31b62148c0d0850d1751028603d8b6b014200b461e80d10b6e0ccc6cb8c38847f1b4c34d844a8293026c0294075847e05240b280f7198a36a403a423f82ca00140a480f700fa17cc08d80ef047d05260b2816b000a01f40a481c703be02e42f18b9b013a30da0efcbc3013a2d1a0e3c09b0c3105260b581490546071c30e8db90b9e077c07885ea847f05ac5c98dd303ae070c30e8cc5047e2fb20efcbe3023a2eaa0a4cbd9023a30da041c5130b4100c61f2844a801319e431f4005800a301c0008031194e0884057830501e203dc004825517d22f4c5c381d7028e02ec0168121185601b42e385c30b9211846dc85ad0c0a056c072810b02c6117c6574031800200140b28ca90062329c6038149046603dc0048bd3170e02e40168121010617146d681df00da042427f8dd5050b18840f240838bc2020a0efc02d0b8a06240364031800a00046538c0701ee2f4c0048b87024200c2041c5cf0dc900c607b81310ff900be2c38d18800b05940008005005e17c404180af044208440b5805b009a00c412a81d7038637146fe83a3050a30740ad860703bd0a161db83a9183e148c60d41df976a2fdc04c805f16ba04c4091871c810705045fb4031860a302a017c0af0442020c033802f02ae03c401880ef0262077c09f8c3083bf08440b5805b009a30c40ef85ff02c20bdc12a81d703861c746e28099074637f20efc05b0cca0e8c38e8098806303c40ef402f842205ac02683170062077c01786f718c107fe6db8da683bf047c618403180ce088402d830501ee095430d81d70386187c6e28e010c0a37f42e581ff00da058c016803107a62f6c6cb8bde810708440b5808303be2dac09f80ef0c362d1c05c85cd05422e4c0ab8221060a0a1417a41df82ae0884108816b00b6013402f80f101320e8c618813f03be17542e9811b1c0218140b08e030385020e108816b009a0c5c30c8b51172602ec110805b060a09540eb81c30c3a36e46d8827501ee186c2e68083054211d45d340838c3e36d405d808302150c5e09f814717c5077e02d805f1ba602640eb83a31ba1001600080af02ca00042ef8c130be20ee45ae8bf702862c24108816b00b6013413c8607176a00b409186d7016e17842f38d310b6617142ec8dc51b3e174c00280d1034e077c19983e7093a0d5c18b86de877317c45fb860d17fe00dc1dc460d84f21834108816b009a1b5c2f085e71b8a367c0e181891bd117c62f88be08c1b2ed4303c0f71815177e0b280010bbe17cc108802f0c0e1bdc632460782d6183c6d486068be7019c108816b023e186c61b82a3038e18746dc85cf01de2f8a2efc5df02ca05ac30c85f28c0f18345d580f717d917ce5cd85e31b5202e45a880ef168d177e0b2821102d6177c08d87068bbf2e6c30d82a301de071c2ef8b508a17025c1ef447582b60bd20e2c03f1b65059660180010a16309c6418b81013a047c09f80af18ee05946468305044209540eb80f701fa03c45e88c9917ce02e4016847500da326c0ad846082cb059407b8bd082cb048405c821305460524307810902ca05a42f98c431c0200ec32a81c48b570b2428182028a170024000446785ba02621e8c22102b6389a1dcc1f500ed0d561898358801302bc30c40018002002465942d58b8a1802004c0010012329a149c22f1a5109ee1e4836480130004605800902d6082c13d81db0386380430f8605013e016c02680011c1604fc08f81630baa11c41d183d319b602c41ef427b800205345c94277863209161e4835e80eb03bc5f6400180ea05340008ca101ee2e2c63d8211181230b408f809d005e2f540168c7b042204fc0b580b90b9a0a9402c804d059a38f46db85ad0b561994085824501ca03c45f5424586220d542338cb9197e346c65e859f07563302017c1dd005d00060a68075001238fc000820b180e2d740b582d50483028c091802d1c81000e12d82a68003000437280bb00022e1c08f813f014601341668003036231340998cab01ee03f45e98cad08f2058c30186011b7236b436b810904b237546b582a6800700045c3811f027e0164051820b009a03dc07e8131195a000c6268dc10fea02c4655847907a237ea001c18103c207ec3f7400182d604fc02c80a30416013412081b104ee00ac000824503b6047c01681c30c3e37143028dfd02c60f4c07b8d1d17bd0006026820b02d606c413b8003027e0164051800103b6047c0e1861d0c3e188c6e28db91b6a))) (q (q (ReplayFast.packedGroup 6 0x3c1e24c8b509e0b37842be4f018ac2143277dc29f165d3be6219850c9dab057c3054e8188ae3a020e1c09d03850906104824097f713d45fd429380be0a4a75fc0b91d7d39be27a8e6e80db00b403646dd814a1b72618c4f5186130f60568c3c9a730afc69c40c382aa030a269c4d31da91d2e27f874a9c17161c7054b7382aa32da0cecefb033a015c02e85030a022dcc0cc8b7896e714042818ef8833b140c77d805700b614045b9808b1e020e24013801b03392dce7828efb00ae016c281850103322dca0cec19d16e73be45b94f058a06014c00c801b039e025c1c44efb81523bea781c53b08a13bee2818efa9df33be40c681890e913c06044808b1dff073c01383889dfb0f3411480989df700dc03b4ef98e6606443914ef781b6104a3dcc05d0f7233e43e44ef58b0e1b7a779c54d05693bc60c881e89ddf09841464eed8a6a162a1e9c3d319f13bae1718e869dd30b347434ee7831613f45ed4ee5843e06ba771c6b50c253b86011801703353b7e0b681ac9dbb02b43364bfb867e30c25b7cb6116de2fea76dc455081d34ee15d81ed1a753b6652180cd1075030e0618d94852702a414941a382ce085c0d1470781521c1a404c809067e201276bc4d51d1535160ba8d4480fb01f417a47ef8fde06240c688088fdf1fbc0c887fa86a3115c1a84ed58a9215142a78177043e06aa769c4fb09693b4612c8d129d9f13ec68741a589920692766c3e507f53b2e6c1857c8c17182c2404ec9890e11ba763c197098934ce699835c96c3048c08e8b609d8b06c417f4ec3829e3b0621180e481c7053c0714ebf805a048406845db8bb617ba75ec54f08253aee377857c9d730b0c0894eb78c8209ca75ac5610aed3ace71384bc9d63361c70e4eaf8a6609ba756c5770b761b9a755c56f09b53aa633586691a62174400580e497eb126427a84b696d336141394b5b96b62fd40908b6896b7048c08e8b5a975315645d4414784f2085c5f440bb828e02ea753c6390dd13a960c68dd49c8339042be4ea3832213f425e4d739ae61002750c3e31afd3a7e162824f061d3a7628285989c77096471d4e9b9bf209b274cce2704d93a5e1668d629d2b0b7c15f830a9d27341c6eb46958aca1a546bf4e9189c6066a747c26104330b0415b41a584320692746c01b0042009c68084109d170f2c1b34e8986360e22743c5710b453a160bb81a89d070ca42aa461b8c3615f2740c2c9026e077c05e8d949cff1b7c36684e89cfb1b3434e4e7b8d8e18da5f0c2bf17c135662c2825f0206356273cc69f089939de15f85989ceb14442b785a09ce713fc1cd4e6789f6399a738c3ed069539be19e8e6d893212d26bdc5310a6635ea735c457091d39a62b882e30b49399e19c84b49ccb19e435d4e638dbe19dc1d04e618db2353c13645818886160272fc43d0a1939761c58c7e9cb7159c24d8d129cb30b34323c56f0c8d395e0f08b849b4f13dc6d34e55892e344a729c26b0aa93946305847c9c9f34546ce4e4d888a16022f8c5610be1392e22e8e498a0e169a723c67b1c8b1a2c1fd4e4388de169a5dec507059a168a5d7cbbd175e047c59f4e418dd236146eb474b89ee1d2a71fc05f002a018c00f819b040538f625b8e278d7218f265fc2c500be018c1278cbe9c3b09641374e17818e04e2705c5830ef1380e6a78dd49c032eec08f8b369bdf02146f3c01500a537460b98dd49b8b15dc3748d851ba936ee24c84b69b6f0e042744db18702112a6d4c3e507f9369e24c81c11b3f0e042774d7b87fa34a61378d078c821a32662c015003e065a660c45d089932fe2818200997b1b7c35c84b49973080c659c015003e066a2f5c5eb09d532be2c386b0854f161c1534cad8c961912655c5770b7e1bca654c25b1ad1329e02f806108ae04da5afc123023a2d7a650cd7b0db1326e5d183fa9933165c1874b6f82422dba646c22502ea06aa63dc21f188531de465833911693196297853b08490a9e27c81c10df237241534c6182f605f42aa4c4d99f210cc22f86990d5611f2621c16d035530f638082c91b6502ee05d863498730f2c1b24c37843a073a618c499097530b660e809900c20aea615c38f07162d0a613cde11a05307e24b849b135d182e35786e2806b00d4305450f89ce143a60ec063044e026260dc0b701762cca605c0c11b2918d6025863480930124261819a97ff012401444a7894e15cc2aa4bed812e022c5f5ce2b03552ed60a880bf01d90f0e1e18bb497d305046dd80e697cf054c158822705e92f8e6a7865c97c30b6413082b497b7125c25b4bd987c610ac1fe4bd58d7e1aca5e9c44508ae12325e8c4550b312f0e22a840c976b0c841b34bab8d6e1b2a5d4c5010b312e9e2ab83518592140c2cc4347868e006c1a84ba584b219041364ba38d161b8a5cec0cd080116b627a85ac97371a1435a84b50a760fea5c5c33f073d2dae02c80570be52d4636f86cd09dd2c2636386248fcb19346a78dd68f8f10bc381c6e507f91bf602c805b0b791b9634586f10aed1b5e25284a300511aa62a484c48cab092470b46238582166230fc5150a2602641ee848e8c3b145404c461b9bce0bf230cc4410915183e214860d81b6103a303c5fb0be7033409445f1885e14322f5c6cd0dbd179e16682fc8bc7178c27b87e48bc71f942c1805900ba016c37186f90d3e1b1c277853b08a2) (ReplayFast.packedGroup 6 0xfd46e380830a9a150c2ae83c70b4e0b347ba8fbb070e009c04b81cf06f23e5c2ca82bb0202357c7678ad715722b2c2158f689d9f15e437486990d620d5c29a894703223b3a6afcac30b0a357a7cbcf991c1a0fd46e380830a8615741e385a7059a3ee47bacdc706f2140c3118f3104663dd422b8f97201228ec4588a1f106206342178fa4a0130bec32e86eb0af226dc47a818d1c753dd61198e6f147628b47ba85789cdf0bec32d865d0d321bac2bc8a1d95ae2ae467c8aca87eb383450e8fcb07ea15642808f5d0582188c6e3838708ae02540418f31004a0ca418d854d022634ec2624e45867a39bc650ce450d750fd650e8e111b8e0e1c04b80271942073c1fa4fdf8b2e115c08982ba9f8f0f945f3c3e315490fd6041855d0a9a0de41fa85930b2a122c15d8429020213dc2c18be71f563da480443f59f8e3e647ef83f49f8f0b0c22b8f329943371c1c380830a86153450e8025012a38441bc85030c46115c0898d3503723c1c8088ca09ebb14047e34a1d9eba28727e5cf411b8d383616f8e0d0b4d3d762808dc7070e3cc4194831b0dee131277fc191031a21da779c2bf05be169c77983c70a2a3bfa50ec3791b8e0e1c04b80831e82009c2a6855d143a13cc2ca8503039e0aec08085831abe3d747d58439085e3f2c49b4f5d8b063d748044f69867e3cfa6afcbe71f8a3da25f3c6e30d621a7c37483570aee2b1250ecdc7078e169c16f8387004e006c1bc8f31143a020c2a1854d0116025c12a82c10c46116c0cd8be71ed6080a50ecf9901060b7c2a1854d0116025c12a82330b060b04311845b03362f9c27b8a1c97cf0b0409781ef05752876166820317ce04c40638d19145628746af8a229e5312947944cfd8c8233f280bc33f1935405621b833d07f5404e35b865ca02310a4248500f89f21b8a806c4f7066e10dc805c3e5193540267e589489d5b09647565007867e2e6a7f0cfe10d120fea802cf311b8d400e27d86b0a0033a645ed4fff8312232a7fec1b9074534a669484009ff709845f082d90ada0a646a2828c9bcb00646f24fcb8b063f2a7a8c42d07c63d427fcc4970ace3d527fbc2590ace16ea7b6cf6d15113c7e78f8bd89feb10bc21d8a4c9fe726ac7e7894e9fe30644753cea71a053fbe6a28eee9fdb10a42864feb8ad616827f4ce3d1f993f9e12c8fe59fca18f41364fe589321ae425b4e7f8a0e39fa7f1c5671bc53f1e7638fc69fbb3a6425d43f59cea0fd427b8e751f82160c4348fdd10d90fd627b8fc30b0621a440c849b0ace096436c8ed10a1a353c1fa826e9fc31ae47364fdf89ee160c2c586e30c8219e47e080cd1fbe01ac1cf83371c3a25f27efce1d12013f7624d86df0ad61b347edc5a11fb3141c2744fd78abe15e27eac04100f13f4e2c18de29fa306447c14fcf83223f3612c826c9f970cfc27b86e30db23c1c33c86b7073e07745fd4fc987c60ff2741c3271d053ade75b858a9f8f3ee41c44fc5885e10e45534ec7804e006c7634fb9812e022c7dc4fc389ee3f0619f8fbf8932160c65e4ba5974a162a7dec2bf04c20b6415b4fbb89f613fc4a94fb984aa3cc2763c32906363b1a7dbc34909893ed60668f0a9f4709647d14fb389ee3ec60af831e9f5f0cfc7694f0b9af63c2a7d6c4f71e353eae2c1850c9f5313dc7824fa7859a169a7d2c0cd1af62da27d1c18104d93cc61dd8f309f4306345ed4f9f819a3ac27cec297060d3e6e1dd83889f330bac7cac5710b493c2678483fe9e8b13dc7a24ca19f2e160c65080cd10da213c27b8f009943160c7ca8ab309ee0f8c6504f699ed22b427cbcadb15623c8c4354f958b0635ec27b850c9f270f543054f91867e34fa7c7c33f09f6326a7c6c58309ee1ac2779cef30b493e2e27a86b09f1309641f58d129f0f04042274f85831a3e0e2c1849909ea3e0669684b69d4f09647534f7f8b06126427a8e7e9efb147c2d04f7b957a3de62198aa296d32da42bb4f7780ca3404206840f0636035c0144c4d989a21aa7bac6e90d32289c67c8a1e989b28cc6268ab09ee710f421a8aaa9ee3158477c4f6f99f22ada7b6c43314f13dae0dc8f06874713d41d14f6988562aca7b3c53f04d93d961968e6c9ec70bac2b885a89953161c6544f618d161aea7afce7d08a13c0e37c8b511aba3c0a7aecd1506ad3d6e217843b14a53d6621c8f57885e2aaa7aac2591bf238727a9c28f017f054405f81129e1715dc3748d850d0a3c2a7a8cd0707f93d3e0c0832d0989357e67c8d5f17b13d36753857c9e971ac436c86e91a9e3d26757857897472e8c1ff4f478c6e09b27a2c49b16a13d0e219843d14792da65b486e89e8315ac0414f3f87ca0d5c6af83fa9e7b033442e4f339e66020a79dc18d11e93c8e1f18f229e7328b450a8a3b144e28dc78c83571ab6362a79bcd4f0d3531360af8c4c9e6b006c0cd4f338a861662798c3c70a551f1e1f187c69e5f09341024f2d84b2396a2dec5bd1ad63752795c49b0aca16ea794c16f09893c9e0668bd89e4b0cf46a04f23819a1f1e2b087c69e4310dc2158a529e3f1a343208e1c9e3b14f41374f1b8db2353c70e4be980962fa25a8c58316a13c6621b843914e53c5e06684011a0e09ca78aca790862290a789c43114f93c460ba822503a93c3e2b585a49e1b10dc21c842b14a93c1e2c184f51e0d3c2e1fe8f098a7e09ba155c5870555)) (q (ReplayFast.packedGroup 6 0x4ea81ec2b9056e018c2a6903ca09b0b7c184504b858635b2824c5850b062b2a823c9a3133626dc822c45f1a2d410e2c28583144d41062c285831341173637985cca07f14e4299850c9fdf05547f7503d85be35566aa82b90452168a81dc5610ac6264a81cc26105d615c44158294a06f025c2374d49856a35242aa4da181a236840b1503585be1692819c583133a40c637c8d5d1a113cee22c8f3aa05f13dc27f895aa05b1164815c2c3175140a627f8946a04f095c136502582020ada7d2c2d91f49408e0c4826ca01704046844fef8126056c6aa4f77859a18e27b4c5631df13d8e0c08dbe8cbb05c40cb46398ada0984161863883cf0b0c314865d05f60b3415a813b0372019c0f34f3b8886408a70bc6d90dbe353c121827103d2019c70b4f3382023cc613082eb056d3bce13082eb05693a6621b8c4c9c1b06247e64c4d8b0a402a5b4c6b10cb60bfa31cc2b51a8a383230ccbe105b23fba212c31b070d0fd67e689b687a71094349869a86f3343c374853d0c710ca62998e98864f0fd430c8dc707a60ca41938f4106f1287634f84fb0dc50de61bc8adb159613ec2c28a1c96a33cec7e643278652371c1e383bb064e28341608503070e006c01383d307ea0de42ba8b511ec6020c2d38f330aba0b3422c8f69189a066c458829f0af22da40c68b151bc12da627d8a3296a32af4567858509f6378c2ae808286530c9c1c38dc707ea0c6c2818329098a02540418f310a9a07b45a84327870e0f4c33d83271f76371c7a08f991596256c56d8b69136d0c9e77983269a773eec55e894d159e26a45b4c5851ed50c9e1e983870cf63eec0138dc7012e073c18d8327004a0f1c04a83f516d2044c04185a70a9a157416682bb0b2a165c7b4840d144e10a42c2850c96d33eec1c3831b064e006c01384591eee104c21480c71a761614296894716d22b0a626cc4d1585287637c8d5d1439408e06d8414a043140c31150198bee17f46a7858b0a7209ba808ce2717b53f2e219843d14a53eae27e8f6a87a73f2c1e94f7587d6112a763c1912045383614d8eee9a6b06440c6888087a70fd41e9861988aa384430c4b51804a156c2808ec71a6a188c22c811287a70e1c6e38f9901060f1c2d382df0a9a39d41e98327004e0fd42ad837916a21164161859909e6140c28088290202160c36c86f91a9e357470684991fe63c1c2288cf90a7e3eac49f4f0792923f3c4d14e0d958a38345684b51870e371c18d8329004a0f1c1dd809506f2044c78385031a6a14ac0dc81ed098a13dc5a84f0786360c9c01383790cf620a47ba84f70b2e104c06385830db23f446a78e1d12092d467838b5109362b627d5c19120213dd62c1886d12aa2b4451a8ad9136213e40af849b0d621b645a8865b1a9e0bfc0ec8fcc9ed706445d24e5f815614aa444c191031a2222706ccf91565280627b8de2905b116477b482b9a8a0ad2414c2bb056e089c0e743d39c1a0fd45008dc7070e009c00d8e5f01060f1c2d382cd0aba0f4c22c82c31eee3ccc21484f31f550f4e1bc8f6b105a20ac1e988289ed7160c7ba4b6983222da2757c19110fd28061bc811b1402371c1c38095004a044c75780830a9a3dac69a4eaf870e009408d8dc7012a044c18d8327004e0fd404b8a0109ea160c0e780830a9a157415d8597204134ee36c8d4f081a104c21480c71d5e1432500c11b06f2371c1c38095078e0094194831b0226280428182c11cea020c2d38f310a9a157416682331a6a34ec0dc84c51b063d145184e5f88aa4062500c387004a046c6e380950226009c04b83f506f2073c0418f5d0a9a13dc15d85972032160c36f86cd0db21bac73a90251402141c274852f0936397c5344a018b16198c2d385a1059a15746b78a010a1940967eb8acca0471b64808cd4f0d6e09c480884baa0433fb4206501f923e10d449b501d886a2a9a80dc18911cd40661dd8618a0230cb406384129fbf10cc53e43f5870e40641fa867b8a023b1a1fac3f50cf6406449884ff150a0e1c19483270b0a2a4c0c8901115363f7c5d2898ca02319ec1fa9019126213fc5428585202140661fa867b150a0e1c18d83291b8e0f1c2c2850320322a4c27184dd098a2a6c54b81810abe15e43748d851f9a3d8c4c6501989f640447a08a9aa0231b643758fd71cea2a5a804c2391a3119ee6e38f410cf53f7e2ab82610ada15527dccd4f1f993ca679481ce8b8714046e3838707760f1c2e18ec69f4b0a5c777467b9c1a19ea7cbc5631c753ce61f589289c7713dc7e94a0d8a06170a33dc3f51c76285c1fa8f9912da096473a8a130936160c2b18a0d06f2371c1e385a7059a282c1f5867b0a8216ec34f85bf0dce112c13f841d0aed38ee7cc83f51e7214046e38387078e020c194831b0b4e157426282cd03023cc41198e3b1ed2263a79cc3f51f32371c1e380830b4e157416685831e723dd67b484f31bc53da679882331b053ce62c18a8709ee2a544c78a7f09323e226c1cd830af13b3e13082bc87a710cc1e94e6f87d629fa6afc55f1bc50fd61bc8e751c1a0fd46af85590a023d7416086231b8e0e1c04a83c701063d04798802506520c6c2d3854d0aba08cc26282cd03da34ec7ef81011cde3ce26afcfcb07ea38347cc8dc7070e025c04a83bb078e020c01380250b4e15342a1855d059a3dd40e78d5f1fbe123a6afcf991c1a) (ReplayFast.packedGroup 6 0x11a67ac8101047a004c7a7846909ea160c36c8d4f03223f34136853f206511a624c84f50b06250447f893704b20fac2b485bb0d6611a27ecc5691bf23f327e0cf0f073a11ba7c3c6d30db13d962b482591bf13d668258f4f802608f47e184f5130e416c7f34eaf831a3aba70bc19104b2385a369c2590ad21b4a7a1c10102693b8e33986ba9d3310ac7c84e7384ae0ada730c32d09752fee0c88e168c5706443154b19893213aa489c18d1fcd24462158a4e8f87064475181e90c5e1af23d4c5850b06251a3cbc1911fc91e5677181b68eaf16142c18ac28d47068426645dd9b3a1a7c6bc439d9ac60f34787433b878a11ba197ce830711023673e84e880270b0c0468012827306447304013821236d411e81390026254c4d7832f0b0a2b0a197c6d91a9e3f340c488ee802704e40098109047a160c3518db50dc619cc1ea832f15063cec54f84e1065a10c46798ac0865f160c1ea86e30cf21be41c0875707360e7402c832d06760cbc79d8583125e1ea44c482590bb91a8e6da87968bcf38f41364139802604246da823d0586179c35181390f2a14d429c8339128e06447ee47958db21adc19c8ea3128d04e62c286f90db2357435b83d50672398c0338ea31262116406d893d02721a9e0808d9c8d473d64305c58514b9179e0848db50bce0ce47df45e78212004c2c18db50db21adc2348fd1123111a67b28f3a87cf11742f38f0e82bb0e041cd4013821236d4351801314d60cdc21b8c4d1585004e35189111b6a08f408d82a10b061e5448986d91a9e1b8c34586790d621aac21b87c5133e250c3e182591f9a0f5419b826f031e0614305847b193639cc6a080cb02ba0ebc23483e70d4e004a489cdb5047a1e5e490897d0db2353c7e6818911791e561f283330b061e5c3ca897d0702096468b86f91ad2117436383e91fd614bc7ec49119b6a3d0c51146a387e60d1c6da823d1d3224447e0833f122610dc3518946922708f44928f590322066458c4911847a36d474c8a270b06244421b833d17f6244c1f18fe092233f444884e998b0a3d3c19f8e991eb326047b589249e9f0f942c286e30cf20cfc1c08d17189a11cc1cd4f4394060ccc5194bfb83222fea1bbc6bb0ce60dda796c381067e3b3479f868902021b347fe82ba9da30cfc7864ebf87d64112709c25907d6384a74bc33f189936d627b8fba86cf00141b347579aba1b1c3ab4bfb9a5a2fea6bcc583201d11862b084609aeb02541ef4cff8a0e11747f54c37812e08a472149758a0e3a5a3e6c10120ed1ebe6ae844c8f430cdc1ea84371aea3b323cfc53f20451e4e1a98c5e8f23062411c8c588eaf0e04684844f0a76117427485071fd51a8e8318a5d0cb61aac1ea847b08ba3c3c166905711c518e6011802707e108f61758638846f08f411b85d28213138c08445ef85be40f22d8c3371a81128622e8fda893f05bc61b446388ba16921f4c5850db2353c7e6803304b21b8c34f8ed109420d021bec45d1f0d0d062c28d170da634240a5849f017236d2084d07302110cce1f28381086e0cdc1ea83fb073619dc34441098542046c81687af0f220d0481790490d621b8c2c586ab0cf21a2c320810914be268c56587cd0f9e252421b833707aa326c2008d410c1611ec1cd83e707d2033c0a2837d08d216c43514109a05e162c32086e30d3e1a2c816811b14820f9415083fd189a032c06783370666260c3d0879f124e29cc68b8d0908c604242f785b18b6206147e6434188720d0481490630dd2340c21c904112f21b8c19b868b07f61d56298850c868310e42c2879307ca161421c82a120c63134371858b184e1ba41a0833706661a2c34f86410eae1d544c088f707fa342468b80cb08c604242f78cff030a16c23c9c4f32102158c7a746e58ac61b923c8d0690f223fbc55f8ad71e5a345c22e8e748f2341c4834858b0c821b8c34f907f08763d647a18a57123e1e443c9838104b2158c1f283571ad209b468b8d130172033c0c2814b093e36d23d7d02d210a41f483086e30cf225d44c78a8714922a6c3d789330f6209641ea83811ce60e7419d832f0bbb162c3208d6904da06140ee8f030172177475f4975a0fa418435886e9210e10f46bc8974a10f1ac43748c271b1613744c55085a0fa418454789872107158c6f1508189fe13dc4814f4f87ca09642bb86e91b0a1a1436d826d1d9a12547a746e58dca3b326dac1091b6a16ca83fc6e30d16309c4bd86e1133941f627f84f7126141e668a9078a0f70cdc626507987ca113283bc3e51a1141d600c802706913e965f08d450ae23e92839c2c320df3cc4086906ea0c71a1435885850a6e160c83183faa0e316142c18abca0df0bac7cc8e8720db144c237506b8a62326a81fc5cd0c8240fc136502989ee40a2834c4f709fe2532833c4f71519419629c826ca0c70cdc52e462b8c5609b2830c5850b062a1282fc5630abe262a796d04913562b547f78f2d15ad417612c856304f9416e46481891259415e11c82fa9fdf2afc1f28a8e9e87261c21d897a9e1b0f8c64d4a4194823c347a18fee9feb099c15a4a4194823fd482b4a4194ee2a3c21a8a40a0b3018400f8828a0af299c2168aac9fdf29fc2188a48811b15ac16f90351ac60f34237808d1fdd41566e39053878a0f1c7f542b980c2018c15c50518a7e0964823426784ce09a4014504f8152)))) (q (q (q (ReplayFast.packedGroup 6 0xd02258c1e7002604242588adb0c1e10cc558460f8212079c2588ab10212004c0f384b115b615843ab8fbb0a1912c683984f70961177612c8993184d12c608481e70962160c2ee89011ed224e22eec4b10212079c1fa84590b06162c32085dd1ee226547fe8259085209bc063840f20960f840808d0e8bbb2a7c2198ffc896304240f3801312aa13e42c182c31a2a04240f38013156612c408481e70026255427c85830a9a1be46ae8ac50fc636747f981011aa912c60f380130212255456282c30b0613e437c8d5d1fe6393c55941e78026079c12b82610bba12c456b894d135206446e744b183ce154c1fa84590c1e12c41fa84590932160c2ee81e704c2095c2a98bfb11fe250475683eb126d17760f3855307ea116430785dc91f726847f889468bbb079c47d85dd04c2095c08485cd9f761734320826d03221ea475d45dd91f6004c4ad81e70b520fd422c85532092177269ccd4d061d264e2148993081d2fee24c84f50b063b1a47dcd3908b212c424c84f50b06079c13082570aa62fec76388fb08523be269cc4b109ea079c130825717f61e5c69c88fa8f2f13d43cb462b89d239f422744b18026126427a858303ce09842588905127e15a47c489488963079c2a983f504ae064422c826d0c7a1ae4618832d1ded079e0f384b1129a13f41fa81090c5634ea687c5832061264e0638d6886530ca425b44b18962079c27a8499132624dc2b08e331101264e0c884b1093213d41fa81e70c5640ec68746a788ba345a258c1e700260fd455f894f093213d42c18aad07d618ac4c9446189ea160c0c886d91a9e1adc25841e79e02079c23084330d4e16141fa893d09fa3dac27e862b13313c0627a846108521a9c1fa8ef988b2161416180db1ada103c08083e12061393e8128d9c88c3118435381e70212393a75dcc271205398627e85dc9c9f16147f3893d1f763c02230c6a703ce13d41618e1711f63cc4080846110fa063481f4e1789ea3f8247dc5851e02309c47d4e139d7612da6ddc92b11fa24d41f18eac9a7310cc21c89288d4f079c81486a7128e24d424c85611c6621fa353c3f5205234e4315c19108b20b0c1758ef3207215c406d81b9105604ec07a8067082a3bc4315832d0c5214f43534d3983ce40a45fdcdbb17f61ea477c893497f73f9c2198f7b1322160c7b545dd83221b6435b8d4f04e609b4063853d1cc2104a142c19104b23f620f3d07303ce004c2ee8101050917762c285a917f617740c8893f07d63dda5fdc5a90a7612647278ab88bbb16142d486d91f721772142c01303ce16141fa84590b520b0c15d81b917f612641428191120a384c49f4bfb8b52256c70b89b6850b16141fa8459002616a436c8d4f050a3f344824285858641445fd41e783ce004c4a485a90586064469c82df1f4a0ad44d182590509079e00983f51292064406d81e69ff70bac2b8882a88c310cc2304dbb8ac2158c4c846a78d6e12ea0f3c0131596252451485a908b2239411c81e70d6e36ea142c1b905620c2c119828504d916a627e84f512b50fd635383f50b520424544894b159e13e42c185f1154d16a635383f502123fec2d489530b0624e46da85f08b531a9c08483f51ff60b0c3ab85a91ffe41cc4d74fff887236d461345a98eae10e427c8fff05d615c47988ef3020206e42f8850d0a5e14c42d48a9e9fff13e421c8c27207e06244484ffd8b0613e46138f0113293fee4978a93058635e434f8a831ff6262479881011b3a29e27fdca930b0624bc27c86d91a9e3ffc7e646a787ea004c08482c315a2255454a8adb0b0613e43538d158bde04045628d151b3a2aca353c1090026255456d84f90b062b4416186e30d3e2b147fd8f310d4e2aca7fdc95515b62b141f28ff30b0613e44d882591cb6191c56c4d55858635527f9ca3509f2160c1668d19047223c22d4cd790df21a7c363844d0b5213aa7f7c7a9128e23f427a8c269fcf13f47f0c191207d3aee35c8eba8b53117428385a89d5b158c7564fdd8372141c2754e4fa0923ddc24c8e4f15953dde36c86e30da61a7c6ce89a2932726ac7b28ff287eb0fd40098f771fba41cc7f0858309ea264a7f0c94d155626a40c8842f1d4d264e36c85f11a9e24dc7e789929fbb004c56b8aad1fba41cc4d54fdd87c6126427a85831f0d3dde5468a8f125a29dc7ed8499032215846874f598ad2391a1fac1091b6a3d641fa8439207e06443d48c270be241cc47d43f59eb2004c82486d91a9e1adc1fa842b157224fc0c884b198620fe413943f58026412436c8d4f20e63c1c7bb8c4d093212c41fa4f77a0921b646a78f0707ca411c7e686d3032224fa7acc0131eb23f6c8398f769fb713f427a89309eef3ddc0c88931125223e42c18f689eef40fc2198a7d130a160c5d24f59858629fc4998a9b09fa160c0c88f591e622e944c74f598202393c54345dd936e24144cd85dd13453d3e68383fe8c671ebc31b45cb8d7a185c67a44699ec230c21cdc5cb07350fa631986b2802704240098469159e252c2c184f907d23fec4d282590db2353c81188e687d3004c0848469159e252c27c858314560fa447382391eee34621f4c469002604244a58acf09f21f543e9811b0542269455d8aa70b0609646b483eb0ad20fa2234c01308d225340c8907109fa1b646a78fcd047a26a2415c26110563bba74dc2591d35) (ReplayFast.packedGroup 6 0x1b260fc56d053639324d9c5831cb5051e02681468b6b012c2da461180963aa20d2c4c90c2206924d7c1411d75259e02c80ba849b00ec32c4247849a091c04c422f8ad616841178f0e8a3315bc28c85a28ecb1d944db8d8b187e2604739857d0dd21a144d7899912ce16c4840898d1ab6156c71a49af88aa2684370898c92cf41043584765987e1d942b588950a3e138427185a1136626bc60f846d077213ec0c685e70c1e096c4b34d8b888a362c4db4fbb86a63352739c4351331356e2cb82c90582123440e896708ba26644d0856107d6040c2bc8d5b0899362e61f8429090e11044c68ff1130136060668dd6987f26646c58c3f0926110422289a1131a26dc4c083eb0ac236042bd4d7b9a9a34e42ca852a987f115c40e899913420fac22a898d1b1603341fe8d7b0d121a0c346868b0d721a3c32086f104de14f44c08c3f0aee26da61fc455131a0cdc61f899913420fac6c58feb08ba35fc76989b309be26ba6c5c9990852124c22a8e73131930fe7f98999187e26dc787844508ba124c4d0859708aa115c1f5898d103a03346c583fd1ce710b44c04d8b8d061a346ae8641089a375c13781011ce6259a61fc9991b16124c248845508ae11744d0898d1f7620741f58ffd0d0a1a6476683fd089a112c08e838b187d3ff62b0857a9b1726642148441131a26041f18d810dd214446c589b29b031a146c04ff38b3e123c2488455130210a4222898d136e3fc64cc83371a821a2c3788d8b1cea26ca6a8cd511bad3b6e2208eda8c3b144c30e4fef88d6020a7f3c2e705ca02627ecc2bf20993f460af847c9f77263421789989e5f01bc79740478086011c09840eb81d60a427dcc0a900ed3ede16381de9f4b0f941ff4f93859e18ea7c4c2651b293e1e2528c50821f14041018205098a092425281d481a7043c06981309ef7080c102824903a93dde06d8441091a04c4061840e9ed707040f24f69888212327b2c1c11ada39ec2754f5b858624a25f3c18917cd3bde0ec82fa9caf13fc651c5871ba1327e6ea81d900051e461ea879098a3140477b4c479e7214aa5c6cc9f1cae311a5c4c4ff1f252df60ad82b683bb2df46518b8d03ba316a5becb7d03b207845c44b7d96fa076c628408f810a023c12a4f59843a074279cc0971e7135d60438d749b4b024c6d24f3981160952799c67b0711074e0b781d29e5b3c1c0984cb58112025c65a4f0782a63652780c1c10b790c5e01183169df32a941c08ab8870f0e1c251831b09893bde00c80271f6d3b4646481a115153b1e072800b0cc93aee05b80e49d2f093c1024e81849e07f41858e7d844e0752737c23911c918ee31d826c9c9f14042ac8e33858624a400941bf837e16ba07ac28d01ea0a5270bc22b03552f9e82b8be31ba904260848be7150d384e46188cf086e23aa6e7c8c307aa23aa6ddc4ff03d5363612d82a69af306240d94d6d831237526aac4410925098e1318d549ad3010c3804d5584ca00a269dc22d0355331e1ea8480996b0f7c295433389ee0cca619ccc7196a0be46194d1588ae37d2681c25b04b2258a49bc3d5126d33a647581a115a930b6037813694eb02640378e80926f0cdc21b8ce89253115c2cc491980de0802233c2db08cd23ee164806f049a080247cc8f9087610bc48d48f9925210d448c482b9eb6291c21a8a7c8bbb177421d842f1495177653a8435147d173619e8fbe8a3b06444ac418f831e173400984570ab60b0c2cc85dd0a3a152c306451d8026115c2d1851d0925177616185dd055e35b22eec2ef05da004c22b82c320b212341dc84928b9b004c220818e88d30f6c1ee8c2c847b1264274418f88d2063c13082570b9a08f2234c46909ea063c130823d207e064474b8fee88d3063c130823d09ea160c70b8c2711f10df622e8e6a831f08f4234818f06fa23ec2c283e51fce240c7538ead095e309a1bec46905863cb424c85831fce36ea0c7c469047a063c4988ff11319063e234823d06fa063c49544698fa6004c161905908ae40e42b882eb1f32183c2ee882a86fb08f47ed8499058611a4830837c88d324ac0c88e1287470bac323418f858623e41c08d030dd21a6436483a303720aec0c7900a86fb309c6bc86d90dbe1a7c37586cd0702362c1d1898b037239d41be82ba86830bac743423d847a35541308257209224dc1a0895b159626dc19f8d14868312641a083e508d224fc69d890488d3064419f846886832a941f18340926f412453f89331536263c54383eb126d355600982c308ae11142a383f49a770cfc7ac4d159f9e2fee6838ecc88d311a476647af8f5e1be24c9c4451b1924de24c82848fa70b0c177810d056d17761dc85dc8c1f0bb428a85a28bbb03d4249434193463d94783423d868208f408485851b6a0b0c2ee84990db23cb4084858514fe1b4c6878f33131d177680b8a9a847b16146da82c3047a17740c7860f202e24c2307c18f0b0a126479688f91f0e24a22eec23d0b0a36d42c586411fa217741f290168bbb3f3c4c644b188ba079a1a0cdb5068241245438ed115490d0616185570026115c1a083f59c6a124a1a0c4450025079e22b861f0b41063e1f28f3882130f94737401383ce12c408483f515762b3c4a5801315a20a840c790731349063e2c184f90b16190437c8d5d0db211643ea87d30236158c12c85dd1ad209b41f08185031e)) (q (ReplayFast.packedGroup 6 0x20e1e2808295e30efc7644aed96962ba607e8b3e95c334dc5a34adf81e22cfa423c4c906260ed41ae48458fca3af23cac2c900de04ea302d05717c6408a1a7c0990c3a38bc04141798b0605e2143cb57175d084658d8b1707322b9a0bcc5850b0e279a0a4c14917be0e4c5a4414987320e2c5a340ef804e05e4628834e81db03b407780fd04222c3a077cb0d01db094470c8529049e155c0778275053e2bdc0eb814d15d601b42e486050246163c2ac8b2d02922c0c0798efb0926422c40b813d01d9052603685c90c0a048c01685570ab605040e1881708e2111c77d40ef81de05242c88503050e08942e3c14d04050a1e0778149050e03f42e385430a8e16441288503051e014c01b820305d63c420a4c03b0291171e07982878a52163c24982871a5e2cba143c0f70aae093c077829f050e075c108814d15f50846294858f0aae156c57041498ab238c2077c1d701de2c7c07b80f115ea2c04108814d15d103be42280ef01e22bdc422824f01de03cc2e380f10492052459745c78b1e124c24683db02b232e20a4c58f0b2208cc0eb8adf162637ac0f6813b15d62c8c04e812300da00b40a488470b8e37346f4879517e92b8e0a0841f01cd0f661d3847906da0f62570c493148121160a6909d01ee03f429481d715f6163c2c8813b0aae156c2498aed08f22b845718af1024618ac422842f10cd2b862c78493160a2b840b5839915f12c1612881d715be08446e08ae695f72bbc583821115f92bb65768afb04222c1284ec25103ae2bac581821115ee386601c8052997315642c882510a06195470c805f1971426e0c688c29df7155c77d508b96262bdc56fc62b0ab2155c56f908b085e2b440c688ea95bf15642ab855b085610cc56f5099885e293a287c2150a1d004631a861100220d6284bc1550229425677f88aea11f13fc0f44d0f89ee343a6c4c15f1b113a6e2b18e9a9e9303347a44e018206304a3efc4fb09ee1f7a095c06b019a04aa5f7c3e3085e0ff25d9c1c100ca017c031806100d62e1c5aa838102061de25b7cb6f176516ae02f80630b552e8e27d8ba2811b0e0427b808d08952eee03583a0975b38045d64b6396c62fbc0908bba96cb057c5b44b5b96b62d925c6c1c11719406e031806105d63b3a7dfc11f02c5398e010801506950096013802504d537d62818df49a6b13dc2c183eb07021b4c36584e8922713d4489425d840602ac6d940c984ba03241374d2f8aae156c5204adf952a06344674aa78ac6361c7e648d99a6a406c4a5462ba11e033446c87f71cc618ac0c6909491b3031c84783f90b1e15642c885570276019c46c843911b62acc0c684fb212e34bc23c8ade91b3031c84783f90ab2155c553909b211e0fe40c684fb1f7e23622f2c5e511a52a9e2c8858f0276019c55385590aae426484dcab30876293a84cc4290b1e124c1e7909789f60e8473284bc954f15642ab8aa7155a425627d8328a12714f4136508f8ab2155c2ad8a7f14f2423c19484f514f9424609187eea11f15642ad88c5031a29e2846c5590076066c0b781990b2216340a686f70401422e2ac855b15120634464507389fa41ca423c5590aae211c4365089892e32f2315c5590c55421e06688409ebf13d47df4e638aae156c53f80cd10a921861ee8492869b00f41a648478ab2156c423843910c1377e27d8e628c57033442744ed8c560e04276853b1ebd35e65328f7315ad18ae27b83810c551a8e2b386a28d7f377c6bc42b385662dcc6a444cd84b2159c0d09023099a1afc31b508580de081203fc55b059201fa83fc18b17e941ce0c8832897372e6c2bd4e1b8032386a831c18d06512df60aa8b7c9d530684754505b85c60c3282ccfeb07a2358a6a1c56108be350a828c4410829368605b81411b41413609f81c29f73115c0894f038b26165c1004db1806e3ee2372c4390dc90fa61f28499067e3b4c1c083e89aaf34fc1f18d5697e30fac6d84b579e062fc45ab504b88b2104a781c12316ad39360a180a50bad2fce11481d4978f159c0d08e4c97830ef41b245c199f60b3c2e04b678b063c0a5accb59024204745b34b5996b2048c5f94b6596ca2d125dfcd1b1773006c0294bb396962ee408f8bc697632ec408f8bbe96cb2f0408f8bb296af2d9408e8b5697e304845f85047831a0624480465d8076197270fc2c7026d05d60ba8e1e816b02d4089503d8ac615844bb4d5588aa355281dc25f055138e602d805916a9218e6cb8492902f029471c40ed9dc203b23fcc8170ff20684431422582ea08940d444d389a631ec262503980960134140420d8a0608321bcc22d035d0ca61bc852f06510de61bc8578a067117c23e50318b2e103a170c2e1061940b614b830c9b17126435c86cd1b1612da704c2c51c1135866b0844ca05313ec56d502582ee06b2712c0b1029f056c712410b817204fc08540e9829e03a280bc0b1090e1bea807c4431a4913460d084d08cdf1a14337500b9bae3ffe6838bd888c7140c00341a5859a118a0b3c3b502ce0692306c4590c1936760818d9c9ffb0b7c2d382df057e3fce290830a9fe3033470e4ebd84b60aa2754c25f04f939ce22c8d469cdb108c6444e5b8aa2152414845bb8b0e096c2dd4e4d84be0b3c13e4d8b963206040dc81fc9ab73af4262423d89ea08f258cc4f5163130fe27a8e6c8527056c149406d813a) (ReplayFast.packedGroup 6 0x140c7bd4b4389ea3f925a0c4571eed1f0e27e87c2967f13f47784b3d85ca30da59dc2c51d2d17be15f85ee967306640cd816f1e0519660228658966f02747df4b3580860c6c1a5430386061662599c455087e122a115c22b035d2cc619f843917352cbe29f82a896470edc1024b1b865a286a58bcee314352c1e281807e960b159c754437787aa0dda581c5111dd52bee1668e0895f3376c75a4aed853a3a7a1bbce6706720dda574c4971ccd2b8e1638dd895c33b9c8098df689a315a41a984d095bf11043064a4d82061eba423c457092519fe1f28da9089a19f60638f428cd710ec37046358ab23a72308c2cd1f2917a62798f5a8ba3125c27d85cf9a5a399a2e6c4551ed116d62ad8bd08a83125c2654125819a049228bc06b1a1607aa254c4a903a9136610281fb05822fca25cc4ff0d61107e6bb827c883b06341e544018b0e097c36d43cb8dbe162c35c864107950f6627e81910d6a36141e5d093096d0f1e8318898878710cc75a43b78332066c2818dfe876b0f8c2b087028753125c2b28540873713d42e6435d8ade11ac28b85a086b7159463284ce800b00141af432198ee0c8419b88bc86ab07840ed8c4886430cfc63b43139bda16920abc15704560bd2147c137007e04d213cc6d90a6a12d2116c0bd022508a627f84fb1285083e27f894883b306340ec82728417056c323420985be0e720d3c5610abe2a840d384dd153d069e2b081a720c613d455141d99c4e12e20d4ceb90569069e2b088d082ef0afc184417582aa0cea0b3c2611f1105262a58553051d051e27b838107362fc209ecfef10c20262073c0cd1d261002072c1e30c4209b205dc5050989029e0b98e0c809b10bc7c840118b0a41e2007c2c7061500360bb81aa801702ec0078b4f00162d140738ed68017002c59e817515be2cc405d8b49166a0d5457683a702820db420f804d001a0042007c00b167a05d405d8b4906aa2cd456f8b310282012c1d5800f168a2ba45a583d9083e19f2026c36d0279003e0728b3f001e2ce4570800b167a02ec5a48adf16622cd4026866a801f13645f68364801737bc0058b4f001e2cfa005c0bb16922cd400580a702922d141048b46801f37bc0b58b4315be2cc407e8b4b001e107c20e8b4501cb03945a6400f81762d245a5836f166a11e41d5835515be2cc40a08a4d092203945a282090626051c5a383c5001d02ee33f80bb01d302c45df40bb82ea06a428f8b4f15be2cc459a80e9169a0edc0a08b451a3a108c00c803d0c222d0c423831316720d7426380bb164505261e38223160104f60a0841f028d02ee13a81ac816b08646a282bc814f0f2c005822316020054691404d883a013402e814507520d54005820b014e02ec31a811b016a2cca074caed01620efc0728b45001604cc59b80e9167a05ac6f78b4301323854189836b04462ce45a78b0502cd03a66cb813301620efc0728b4500162d0c189836b027a2d1c0328099167e05d459a80a304662cdc0788b310282107c0a383b5169e08b41148b39167607ec0d880e8828f18441ac413d81ca2d145a1836b02ea2cd4051805d075a2cfc0788b310282107c00840e983b221e2073c32106322c6a072c24506420c645a18149048a02c45dc400f8016081c1078b011679002e007800b1692021c59f80fd169605941b78b42801f002c5a4800f01d22bea007c00b169204f459a800f1682055c0a9815b1662306c5a68ae916961074072835b0bd1003e0058b4906aa051c1e18b3501ce2ce4026813d042e003c5988159160e2d32007c0e7167201340058b4906aa0f0c09e82170ba2373413c81a7001e16d21e1c0e9168a025402e8b4706420d7a1adc6810db90d560528b34828f131c0748b45012a0d92074c0e9166203cc0a341a386d20d520a3c00b169203a45988b3502b22d3423b8b4b09220db420d8a4c81d32bb459a800b1692029458b80e716722b8c074835a80172cd40738b390a522cf410580a301ce2ce42e78b4d0786051c02c800b166605440a98b3116822cbc13c81a28b9f173c0ac8b308b9f0554599815b1682039c59c82790b9e068e6d181a287870ecc1e18b4483472d040738b3902662cdc58181a2828f039c59c804d027a174c6988adf1662051c5a6815b02aa2d042e78b32828f2cd40738b39165e306c0a98b4115f2051a597c13d01ca2be620e8aec8cd703f45a543c3876e0ebc1e144d798c207521adc279168106a60518b3481d304f40ab815302b62cc460d8ec11699039e57c80e7012606a400c808700a5039e5ab84c709ae13645a78b45076a021c0b28b4304ea2cd40748b4901ce2d0459780a30cfd03a61da8313014a0da4597835b168219ac0a9815b1a62306c0748b4c96af021c0498bea965f04f410d83b51646108c5a681551666306c02c85b4964718445f4805b001a2cec1ae84c719192c6e5a18b4707162d2258bc3d90d0217a2073c22b01622cd40a08def1b2e014c7128b4300322d3418981ab0846131c69980e6960f0ea46904b058162370459b8b03836219fe2948b3c8cfb19fc33e8db91d8d2c06057809887872d1c5a784d507852bee1d28ae116890c7618e8bfe84132bec1048b3c95f705ac61542098412050457ccadf166108260ba804f00ba0e9405286650cfa2ba405283d9169505d610382090416083c59d8b3902ea2d3a57acde500a5))) (q (q (ReplayFast.packedGroup 6 0x8f611e8a43116a06343058c368b9715846f140ab815619b2230c18b1dce08e42e5423d847a11845f3891114c12f9e3058ca108562fac45b4461847a11845f3860b1d320f8c7c74be794c2293c1f18a6b208a2962525c60b21050e8e4bd83a314c5118611e8a4118ee11823cad06d0b45118611e8dc287eb13dc535423d847a1e541fa83e307ca292a1fac33f019a0ffc344868d0d72190478e8fae847b1e5411e846107ea20dc1f18ba3983e13844088be70fe91e5611e846107ea182c76c8c1f09c225f45278a690ad20f8c7aa85f1893629aa258c6c90d810fd62ab82c308ae12c43ca842907e912c622b856b0c1e1e642228bd308da04f2230c46109623a5c2f88a548f8f29c47fc89828be308f474f83e307fe1a0c3468d5d0c8238744c18f9908ba29cc5f88a5e89631184258860b09f61ac436c86e91a9e1a1c7a4804d106d1186258823d058611847e385f08f2b0d440c745f189f63a7c22b860b0f8e326c063842903be124c03383cf19dd118611e82c3194e115c30584610a8e150c3e9860f1fde04f404c84291e16031c3ca84fb0be2397a230c2c30c1624a41a884f3031e17c4415846112350af627e82bc8f8f182c74f8ba289631f1c5368799047a182c1618457149e10bc2b08f0b0a1a3ad406384f30dd204d449486850d3229640868543096219fa710ce2111813a665298ec114950af60c882bc9cff03348054e5f9fc2246a703cedd1cbe19b263bc33f09f6182c36c8c9b0d0e14c42868c768f8f29b45278ed90f8d370e3058a6d14c229ac27b8cff9ee2293a650c33f1ebe29923aac755193531de5338e9914a92d3e19f8b310a5e14c46508ed28af72d3c2bd4be78c1620f4597c18d092e291612c8ff71e8d28f624b8a3c85ab125c12f85670342356467f82d4947f298c4bf8c77107928f612f85671b862f421d4cea50c820ea23d7c6f91b92040c73a864708ba0b3459787ae937f07545f982270b451a9e27e84f51249112e1678be687d3158452742a588ba293211ec23d089628fc5218a4707d21a9c1c082a51fd5112e11e844b137e3f0c52e49bf867e13ec7608eb709c229ba333c4291af9112e52c83e5089639d422e8d1714d5112e52c83e514d229ac24d844b0d4e3faa225c38109ee182c73f43e987d628f211ec60b047a296451f8a5f09f61b64343804d149508f64df860b1c0e13ec11e8a4714920e04371869f1c72291473a845d089614c46f1423d847a39d422e833f09f60fa4539882b18990a962838f7e847b0f9419f84fb0c163b1c1c0849907d230fc11e845d0d661ae428385a11aba1b1c2ae907709de0a943334ec78c164224537423d870208f271cc60b1abd381e4df860b148629b41f28a6b09ee0e046878d1708ba39d4534855f0936381c7a249bf938e27344e189bf067e13ec71c8c4c9d830cfc1c083e919fe08f275cc2cd05513ade30590889d53057c0c6863a9d3f292419f8a6c9d3b064441d4e97a10e2922749cfaf1ec23e42740c29d1fb1182e2c1860a9c73270421789be9c63111424647038a5a14dc38145df8202177a672ccd5190e13246724e2f89f637aa6f9c2c50c6936de27b8db69a8710cc6a145af819a3c7a1ebc3d70b5d0e9e1068df31c110d661d383589c4b141403f4cfb859e3bdc67d4c3d826a30f40984e1589f612da6f6c2c903f937ae2c286d895f310cc57c49b389f226ca598c4fb16612f0e2208bc29bd3160c7d44ccf8abe158c4494c5b94d60a9c4904c53844e2eba5e2cc8d1ddd2eb6629857f18b52db622c84148deb1bd4140423d987e2eac11e4b5396a62eb208fcb6d0242047c5e24b6d801604745b64b63999e2e5c1cc8ce096a72d8c091811d16a5379622a83f0986b04c40098d9496bb015c02e8b5c981f059c0d48d94973330d45cc811f181d377e16082b49bb7115420a4cef867e377a469c0d508210eae217843911a50e961d383ab074a33ba6e6c03b0335160614d856d0b0136a62ca84f305d63bcc7ee85a29b470f74295407d80fa169a62cc35316b50aae27d82aa857b033475b41a983520af2627c0631df92dee6278b7b03b631626c9c2df1b130afc15a4d778312229a6b5c1911ba135862958d518b42351605886fa9a67164c2494d2d85be003a2d4c5a912aa13e456d466f831a40447524371885a350433783709a430b24160882704b6161c42f885510e613dc37c83eb1aba2fc422e8e751e5621c2685c43107d6117c34a4d0789ee21ca20fc41f05f932e66838da898ef057c081864898cb2f446568bc698a335446c44c499c3a35ac5e84649859e19245e84c3789f60f2a615c5a50d5e11747e84c1b834a186a5ffc49b0d452fb62cb83bd1b252fae27d841c84633b7c1184633820618cc6eb4be99ac240ea092c0cd2032049218fc587059e0c7a5efc5871e092f46167903a977f096c0c68b4297732a2427a8a8c904b0cf40734217904a03344ea4213842e084c63a42719a0e09c25d7c54d0a8e154c26b4b9b93462b2c562891311c92d5e22f8b3787d60f4c5f840d581aa0374014413f827e2cda5a7c4fb200d143e1d8850e969b13e47b54b3d858e3cba0c7c4ad031d0a260498b3c83470e9c0d141578512055a57ac0af15e90836127820c8217047408542e1852e0b8259dc50316752d2e02b8e388233054408c4b49815a0a8a5a3c5031d01187e22b861e968b) (ReplayFast.packedGroup 6 0x3cb23accdb50d611ca605e81168d4f39a41e68eea8c2f098416c8f531f79145e27f851682ef0b640bb40eb84ca03aa2f3c2e31bb10ff62c189f2837f06f40df427187c6033413883fc8b8309647b1446187ca3d3c6eb43f589f6162a1e3d099148508f645a8834805f08f41e38d91005d0ea616f90350f2a055470485ee805f0f1c11e8581005d0b56130815902aa02d414a423f817e0a52017c23f005e1a9c305858b0c8210744458fcf10f100be11f823d005e0b543cd860b1406248445e883b14c229ac11c815f09f22da216ac3c7047a110c017856b08aa17c43cc87590f3a244c394423f878e08f4270802f0c16140c58382c10b6a0e8c16a823f13fa27fc454896b14d2281211fc2c10a06138430583a907ea3ec436f82cd1ac63c3c7e085070a4211745be8d8b04ae29bc11f8a5c87eb22ec4bd891314c90ea63fa8811122620fa16aca5914c229ac75f8a4e805f0f1c11e858105aa0fd423086170c160ea43d1802f13fa27fc5028a69115100be16a83f508c21a9c1d486170f460b3c2e085e7047200ba30bc60b1372257444c890709fa062c11c858b1a32185c1668cf50c8e2722230c23d078e160423045e7977e24922e0c79710f111861e3823d1042117427083f505aa11843d189111746248a230c9b912ba2264483846113910fd616a823d078e280c4e38921117a1f1c11c85c1038229aa1d4ce75199a191a16ac23d078e0fd42c085e7160e138441e83a90f46097c16a89ff14ae22e41678ea885ab040c41c82d5106d20f6536895c862711bc1894839947e281216ac1030c16319416a83eb13f920de30588a9111622dc45f83eb1479179e5838455087e160448d423f89f6182c24b85e7031a22dc2b283eb1c4208fa410cfeb0a3e2cca1d4c60b104220f441b88390fea096c1f583a8923713842b587af0626117448d892314da2e8e27d8ba31172244c52e4ba3974622fc4898a6e9747097c24b85670bce35640c683eb116d29b630589c11386272444c8a6987d62cba491c83710720fac5d1491b92ba1e8e4bf888b09f619ba1fac23d160e0f1c50189c71076138453483f514c2057c52787a30f8f16044be47a38aca096c167841f034222f21fac23d160e20ec1e3843f0b02397a159c2df057e15c473482b31dd50f1e1e387a314da246c4c18a7304b2426c5a142b385662f821e3c7a3078e0b7c48d86470746182c841860b1abe25fa1e3c3f509f61e8c48d83c70c16420c4bc43c7878e246c3d143c7878e0fd430587c717ce040c62d86f91b9240ec16686471fc6182c7d5892298b7182c6b588f697cf0f1c3e383f50c162f9c62d8fab1005316e11e87a3058e0fd41e387c717ce158c30580db1fda32825f3c60b11ee1be44c086c71b4d1f1e3d183c7047a2c1c5f38103049e0b1430586f91b921f1c75e4be78c16420c40843c7878e0fd248dc2e307d10fd61fa891a9497156c739491b938e1e8c48d892104b629ac0e08c5b059a191c5348f450702296248dc25b047a182c162824f160e296441d81030df2372415487c7859a0c2a3d1c3a3054b246c1528a6d047a1e8c30586f91aba297c5338a5508be2fc453947a38f46182c22a8441123e295452f85f1018e0fac2b8856f0f8d247e22a84411db6152c2f8491b854a0c7653684fb139a182c2c586411d4a230a152c2a506391e6e58380128be31ebc48d42a587460a921f4c64709c90e8e27d83f4854b0a941f4879b047a292c2f88e3920c6182c1d18fb1059a191c45f43a38c16247c7d583a28be308f452580130be1292e3058b070b161ac433186e91fae17c45258f711d6a35ba525ca4b07451e6e1f4860b19fd0fa6152823d07d238e43cd864705d63a5a3cdc45508821ebc2ad90210c16248c3cd8e610a96246e307813c8f5f11b424643c385862f9a152c2a5063b280c27d906311510a961e184fb07860a9418e83c70c1637440c8891f1ee2246a18ec2a5078608f43058911063a1ac43748fd7078e37440c8891d0f5e248a18ec60b1006208474e8dd0854b0f0c11e82a5063a182c35886e91fae398c83188bf0c161ebc45c4e638c1627144e48e591f610c7658385f0854b0f0c30586b10dd2162c320823d160e3f5c2f883c7054a031c6eb42a5847a110422a8b070ab6182c76d841507c2152c2a983ef1fde0a941668d1904661234249846d07ba2d2470d8e63183a0c722f8d0630fe90f0e1fa85f11d6e24844e3825b047a24445308a4f07861ba46c2902311793ade11e8b070be317c441d4cff99fe29822f8c9c704b6182c527856114b21ebc1f58a690be2344a75ace5914a10a9630586470b4a27241528a5a9d330ee44234b198d661b1c58c4e978c1640f46f143e98c160fa46f14e5f847a11544e38a4f12fa296424683eb059e040c5f4c45d17d1370e680840e9b53040c6844ccd82b640dc17a431d863a07ea5cac5711b511e5e45e88991182096c3cb4b93972a2e3e5c9838f07162e3a5c9cccb07322e4a5cacb9519b60e4c6664d499bde3f9a677cf071b2a329e23685a499431164207841507da0d2c021813a98ef365470f47018e02124a61bc32d16d92f9e06d8459088204ec2498d6916d90a4613182909683407c219891a94c7298c2198a50922311645a08adf01b611045b68493091a010c0618c3c8f2b0b7c3ca9034916b2104217883684d32dcc08982691a91)) (q (ReplayFast.packedGroup 6 0x1ab4682403384fe00cc3b2827f006626644c089a907aa350c4d0427f84fe160c27b8de309ba27f213fc03304fe13dc2c18de31e0a246c2b0903d0736261213fc27f088213dc22a85831e96031c19a841486b737544b04335865a265213fc03309ee160c67b8f04830f24c449e85b1124900ce7cb8aa7006606242b182591bba061c13f87fd019a233213fc2590ac637740638d5904fd00ce7cb82590ac600cc6ee80c7030e09fc40680cd1ab224c20c3cf970066158c19a85790dd21b9c3798d850c96190c3318953030e09fc69485590bd210e219ac27f1f2e061c2b18a1f1a5228542178dd90aed0b466d3840084ff09fc7cb80330ac615e43748d850de6198c37386430c96254c48b8e0d116109fe7cb80330ac615e4375801304fe1bc435782d109fe2534406815f12fa10f465342d18ac63e5c2bc86e91b0a00cc84187a91c1a1614471427f922e13fc6f58a26830f00cc7cb85630af21ba46c286eb11de41cc4a38db51bd503862bc86e90dd61ad413c40c999ea1ff2026c587210500ce2b1827f0af21b9c32186ef0d861ba46c2804d1f2e15d45538e1d030200cc06480e10ab2061c7f88f8709ba0a7c46681ad152e33340d08bc7059a085c523902114fa20ac2688c870a0e120c2d341879f2e013406485630af21ba4342884b107e16c442940e18ac615e43748d851c3a1ad437580e11fe233fa070cba310d6212c1fc84fb04f1032601985630af21ba46c28e1d018e3562019c03304fe3e5c02685630af21b9c34786430dde1b0c3748d850aea03240708aab14ca35e426e88e915a633340d0835309a20b34725835a81c3158c2bc86f10d5e057c7e58cc714a640cc52e40c98ac615e437886af10a6219441f84331ace117c42e40339f2e013413f80330ac615e437886af09f621ac5678ab102be10cc8198ac28067158c2bc86eb1bd621742b185790dd2361406490830dd637ac70e8aa700661b9c321825920721bcc33186f10d5e1ad4551907115861f2421980e102be35bc7e88279030e12041688465066a0f5a13fc27f009a3e5c418856304b2377406380cd1ab2285213fcf970ac615e437886af0dde1b0c516827f143e10cc26e8a07116228dc6b384d1034211742838fa712f50e8e29d83fe84ff3e5c51984fb0ac6410c6f1404d8ac615e4374804d1f2e1a14164827f09e635ac27d84f30b6a343c1d1866b158509fe026827f1a5210e62b185790dd23e5c34286eb105637ac5988a8484ff013413f85630af21ba47cb86850dd620ac6f58a850af61d5419b8a6a809b013470285630af21ba43428f97184e162421c8aab0b62299221cc5050ac615e4374868508722a9c0c086e515460f8c6e88d3e984f38147cb8c65155610bc8388c2698cb158c2bc86e90d0a10e4598cc270eaa0cdc305404d8ac615e437486851c0a3e5c0268b31156210e469f8e21072e350c632404d955601345674e218ac62cc455887571ee138162b185790dd21a647cb8e051c4a2a3453e9061150a33e46a1838d1ee138167cb8b07151a29f468790611ee1376637486850b62281a372c43907ca1b946e8cead065a369e24a84c49b17018c02f82029b07140c71f4d6b8ab224a26adc1a115812fce2d58655210a026256fc54d17e62f9c2d14aa98b2e16546ad4921887a10d455443c7829a05ac10242d392420f1a13fc0db15bd038616980e104fd357e36184ce9ab3115422088630829314e2c18c529a5334a46a3c2c312212b7e22b82c9027601c456f84411ce22db2694c45701b611045b68345209e014a67dc5631fa52efe7c686e892a73f344a98ccd1c1a2efa4a9c88719f62292477c8ef1c1a254a687c4fb152533fe54988cd19eb06347e64ccd8ac63f346c181b120b9037e77283790a55035e06f80d70dad32d677281af06f232d2655c4591751329e663894c97472e8c4354c65957a2d3c5614c5b89fe0cdc3aa4c5389f21ac2486c4ff12190ba614b905a85ab0ba416a4b4f88722d3a616c2c5185903be0b680ee96bb01645ae4be7855a314a526c587149917ae2c185ea968f0b145a340ef803203ba15cc2b91fe92efe167890c974715ec4254b699e0a1c0c8304b3382f23c124cac6d91bc61adc29785610ac612d44ca4a6f88ae3edc05e8e1e94db0b0c09d4a69877e0f042d042d785f20b5a4d6c5630abe26b2530c4391fbd296627b8ace9487154c5be4a3f9f8a3db251ec46d0b4d27f62af89fc9317269c21c898a940b0f946d44a038a0215646a349ff9fb624bc27c8a9293fb15842b189969393093c6964899913207f24e3c0cd1a5126e60e081030b7925f627f84f7124925ee655905c84d30554134496b815a08024aec1891d4d1d563aa89238a6e0fea490c435087629e248dc97d08762622483c2f10ae2115441e8441027922fe2c38583121922f616486349177091c162830a808b0104022813a917313fc27b891685e30bc428a8e86916f115c6a347c781120a8a1d5c3ab0f8d0c061808598916b41a421c907c9153057c663480b89fe202a44cce05040121e625280d4907b15c41798ca6907711542ad80db088224445b68493058640846b4813a9073141c74348379fa206946b743fd8b0e0ff20a4c1490019073601381cc906b3f2c53248218206343a146ce2d05191f1e46284331191089e11384a88f470104098479987b602623cbc01700e2) (ReplayFast.packedGroup 6 0x27522eec4f71055085e06e843b1f0e0bc40d588110bba170c2c38583042e1c0a2eec3b50afa1ba440686ef0ce2037421d8f8705e206ac40881d50ae214141c382b509ee17741c880008bbb13dc54b8001071a33cc52343b581ba10ec7c382f1035620441da842f0bba170c2c3858313bd177621788030bba18dc3208d5d0de615e42af81a7156a281442845dd89ee360442943b581ba10ec7c382f1035620441da85dd0ac215dc374868517de3c142c38583042d17765ef85dc876b037421d8f8705e206ac4088505076a15f437486e70d0a20142b083e31a7e0cb426284950b7520462b8826105d608fa406cf8d14f9201627b8fb510a5200e27b89de90030f8c2dd43b58bba0ed43d4c4f7042d17767da88228b87378c2b0855f10a21ea453d443b8aea170c532849f0b06378c2b0855f14a210ec53d45c38b862da478285850b063cf483045c3a0fa25f42be8fb50dd21fd43428c5a81af153c06b904a874f2f847de8c8d074d0ffe06e8eeb05c6148481643fba0d210f44be43a7817e0a2a184ce0b1e090b4622b8a6f18ed08f6171830881bb037411e83f7006508f611e80dd00663e1c168824f074e0832168c2d12082137411e908104590b4606e82d1059232ac1fd803305a23e1c5a343fb81ba0b444e4803285a3037401982d107ef0b1c655428985120742168c4dd0a0208f406e801302f2158c2bc822d1d621ba483e890d116a1a14535832d07ee0b4211ec0dd047a0b1c01943a7851234b40ea423d8a0235aa06ec0dd09ba08f482f83a71c7626321d3c03307f603747c383a687f708f406e907d09ba0ffc1fd8849102620140d0863d031206d630a81b487ff33ec46643fb87f603740198575093e23e40c4806b0bba170c1c0897e87f700cc1fd84dd01ba08f482f85770dce190c6f483ff15f641721fdc4dd01ba08f482f85770dd236141fd8e0d18a623321fdcf8d126108f61fd842f087608f44bb43fb81ba3e1c01983a707f51e7e16f8e0887f708f426e83fb1e16033419b881087f70fec37485770a66157c4e3881a87f736143428b9d07f61fc43cf88008feb13dc406423d81ba00cc11e85630aee1ba46c28ff10d0a3e1c3fa895d074e200a3fac7f70b621fd211ec575087608f42b18f9e8f5303347a544b9819a3d3c7f840dd81ba00cc0a68b3a84ff0f546a140dd8972037413f84dd0f5210f44be88f68f53137425c827f01ba41a447b427f963609fc2be86e91f1a240a13fcb1b04fe1ea4841427f9636222c47f80dd20d225f426e8ee50ac615dc3748d851c3a02ac1ea827f09ee255c40681a1024624f258dc88b09fe2d62445c4dd199e15dc374888b1f1a221a445c0dd09fe2cc4445493d8a522e0a47fc0dd0972137447f88f7127925fe6e98b7891ef23dc4a0852d0abe25fa4a0c5790dd2361481185391bc524f647f893d0f523c1249ec8ff16b212e247fc0dd11fe13fc5a080dd087a41a247fc97d09fe13dc481857d09721bbc338803309fe23fc27b86e70c8613742b18eb1018e255c0d0905d059a0c2c49e8b1b155123fe06e906891ef23fc21e860b210623da47fc8ff210616144a04b59831240fa25cc4dd199e12e46f18b318b0a160c47144b989ba333c2bc86e9097213dc44344b98b1212e2445cf052106223c21e888a934f126c6fc40dd88aa355422083dd02ca014c06e8414801300245dd497fa106269c21e897e963305340b581fa95a7165c1024813900a38344094aab82be09fa491c9230d612a1612e81c50112075211fc23f04311f1e3e381d494d713fc83e8ecd09ee251a532c97d087641f248bc4fb122d243627b890c922f13fc441413587023802020c1350276010448b4a37866e355a516cc291d8a308a0bfc55502fe3402048c65308de0954048834e943f1d2c7824a0782620ac42d143c187820efc2d3480787320e2c5bc4803900a201c2d8880293532b141c08ada93432c645fa499994760e04514499591ce3dc446a42a783820a9c5de85ea9317140c5f9422d845a3c124c2c4f72051260663089be8a330b9428c422d845a378a20cc18b1f010a0620c82808c93057c324497b92f6266c2b289b492f7159c2b48ab692a73d5c546494d95722b5c2158a9a8e07161c2c1870313a9246e0d08103180523be5528bd9157d20a61a988ee8efb29fc54c835314911d563aa8e9e8e9f246c56d47218fda1c843be874f17661f42005cb591762002a15dcf7d091d067e688819f0b450ad608a815302aa1692116c55f0ac6262a0bec2b502fa20a44a6822c856b0aec15a822c929b024c0e782b4926f29cc1c08a5e8827165c20942b5856a054c15d492597da0d9248dc9f50382255248bc13b00ee021c6ca48ef892e132c5ea84b68657154c195425d84ba07f23aac339066e2a52372c5850b0e27a2356c50109890196032805f17251a3e19b8a888cd7130c272461380d636ea21cc43911e9119e2338e7c8107020c6e345e98a021294262400788aa001a2bdcc9719260da464e424b84960c140e78d8889a30b941a7449f90562ae454d842d14e507b60f6849e890324cc49b894e86571544195446584f630e47f54439870223921ffc98d119a068454b43d787ae294c523842b14c90f5e1eb8f21085a2aaa1ebcf13151906de30981b687371b7c35c833d096a14ec64d4371866e0dc219ac33706a60dc213fc43d198e))))) (q (q (q (ReplayFast.packedGroup 6 0x47c5fc811f16be2eda3efc00b16de0dac5ad44a58a0a12940c984c48ce719cc37147d994e210b454c47bb866e3c32046c45f011903be28084d301de06aa3dbca71156e16c454c44eb89360232258c4b109d517ae24d85ea847b0b1c11e4291807603cc148468f835618e4006416d82da1a3a3d7c1010f3b0b047984799831a23ca0e0d07f03821acc4d08dc90a0e3ba4001461790e6033454d45739532033443843a7874e15cc30b456d831a0a2e0c88886829315b42ab814905151e2e2ca830e8ef31a9c2378e688e9706444144537867a14da39ac339162e2ba238ec42d0dad15061f1842d1c8914de1a985651a7e355c344845d0d8615042d044b58a6e12d236bc3e30aca391a29bc5370dae1aea306c5710c1902ce05987988a83141c2a047039242298a36bc68b20291a3e69d8c7b0a5519f62a389288c1b0bac77745c394c2254a1d5d0630755009e0138f34844f375c33e8ebc82df0a942ba84ad009a1704659824f001e34b417282e7044e140c127834f11f605bc4df45c183320132064c0c9103914c606687fc8a5f06343fe44b38ac617040d342a589f6069c0c08328834f170c15284b30b96069a152c2a500421d5a0d3c4b3054a008455885830df2378c363852f034d12ce010804d054a170c25984f7146621ac5588a590ae2057c2198c1b15f112ce01082a509ee170c55887df10d63c8c4838a92807f00fc7bd41e9819a09cc2598f088317062c0f442a589f60134010857501c20ce415244a18b0a160c55141a78a6215c40d383810942345a2e1c04d00650386070852f0a5a32f2299c5850ba1103e7a5852d0a7237721f4cda30a560f6c6a4417b82f62b7a09ec7af02790b4604288ba85770b2465042b38b0a342a141c2b31f7902f609d80bd1e0d089e2b784e4841b15d414183e905ce0b7c6d882d0809b01340ab8575009a008417f857500420a0c106822516761e7c50680ad1c6e0aec32382271d550a0e14182ff8a221392141ccbf049e140c5068da307b63f9c1f4404d85fe01340108db520c641cc440887d110e160c7b8404d80420bfc02681d1160636d41fe89951b6a0ff46f1858b0a66157c320902312a10136010840f0506245c451804d11210a0e01082830ac624048238e5712c90a0e0108db51bc62504141440f85be191c6da89ad0eae378a1ffc3eb14990f0e24d830987d6023217fcdef05fe14641ae86471cea14441738d491a9a0ee46d18d7b0b2603f424942ff80420aee2ba84e48507161c4854217885230da0e8c29702ed055e162824f1b5d03767138ea281af0ce434740c58046044a023c0251d05008626e80dd0042085c0238b071f0e0b24837814d168902463298c4e808f140401082170026011c65581790122131455480d7018e1d2c7a54091808e0d140108217002603740bc82f103a20ffc2808559018a10a41fd860d0a9e154c2078090818b011c10b80db06860d14010801301ba15c40bc82f103a20ffc28085590afa1ba432582bb04c602442a784a50dae18340d580c501ea04041668f051d7a2432048c0db05e215c40bf8555080620440488f9502ae0a0c07f42bb8e960c22023c021042e004c2ba8a410afa011c2ba8a4109ee2cca0c3c3c312210086010883b042d008610b85590a023d6c06e8571107a05e47c382f108ae22f41ff8021098a06ac15d8551030e10a4532840f0279061e0bc857d0dd2061c50f85711fde0bc441e8099027a03d4166859f1d9608cc6d1418791721ac2023c6e90d0a05e40c384ff1bc1008610b84570ab214047ad80dd0ae220f40bc82f1117a0cb469e8d95008e0d24010813d085215f4374868514d61ac213fc5850b063de48384217842e0bfc13f80dd101a17740bc86f91bc6357429885610abe170c4288da91541085e06e883d042e115417f842904fe15c4178813d2036382c207cde30ac2157c3db42ff81ba0bfc406827f16650bfe06e821704fe241c80d8b3284ff09fc17f839189ee177217fc27f042e0bfc48380dc85ff13dc3dd84350f3909fe06e821705fe2034178857d0de6198c37886af09e615c41ff84ff09ee1fd4207870309ae17a426281d50356128c06a8387056a09fc554800103fa0e441c6852918762f7408e8c1689af0d141a1840309ad1c0e3ec878b0f3a2aac38e44d78ae2156413184bf0aa9103e1ff80dd0afa1bcc33182ff09ee085c17884f304fe135c207870289af007c3ec878b0e6a06ac0af8a2c881f085c06e857109e60bc417f880d07fe15f437886af0de6198c27f87f509ae165c1c3877906860d1427b827f056a098c207854f080e2044401427f90ca217441f827f10a52046043816490070bfc06e8571042e1564401817f05063a1c7ca86530c39200e1ff80dd0ae215f437886af0de6198c17f84ff0fea07c45b7440f8ab2155443c840e89af0d142ac8ba904ba101426b47f59172200c3fa480d8ae20bac402cf991d0e0b5483642ff85fe085a3bcccdd072a0e345cb8b4919c10bfe1ff80dd0882241c031805f20361d2c0fd823309ee017c030857d0de6198c3bc878b0e3a39045b082fe807f00fc5424803906e41a2381c4c50bd2153c25188d28bbb3dcc41a45c393b210f44e0443b8ae20b041758bc51de50ed61da86e90aee14b483543b58d0a248a10bc3b501ba10ec7c382f10356204438182170bba170a381c5870b06) (q (ReplayFast.packedGroup 6 0x75c1038dad0c620a840de8f9b039a31d233ecbe5016e3b0a276c41b084613b46434677871e0d240218b7e8a2f145c642438b87163212324c51d02c9187e27183468ba7147470c45c987262dfa2b9c52318f10e661cc8c7e8a3b02c464280a916fe14740588c8501160e647448c7e8a3b0e3c64141ff824607fc4d745178716320a276c0f317c912ee1c98c7e88eb15ac7f584750b450ebe6cc831707e1097e5a68e030c51089e83188a0840341d425241c9885a3a820b9cc1d189e168a09ac267175d02560198a3b136e0b3c4fc407d82e628e403e89f7012a21c409a81c91532019c56a815f0ae60ebc09281010f3a26d447f8f1a80cf019c09a41c980fa27dc09a82c1159216140e484550b6a18d42798ab715ba2b646f586f907d6126436386d3172a26d20e4cad51592161456e84f707021be46ae8f6e838b1154828413591e6256404a887102e628e411c81891592161428b4095812a2b5403e89f70f36240c54c40959592161404a8ad909f6162c36c86410d6e019c28e826d0a7a12ec19c8a70812b115c03e902b13ed01f609a8173147201f404a89b5059e0ebc001413582e628e404a89b510e204d456a81c90c9104d6033807c812b2b7427b809510e201f40b98a390b0e019c56a815f1f620b347ca845d08fe0f54538409595ba13dc03e81731472161c37c8d5d00060b347ca845d0f31000e2c3858b0ca2328c0c08d19000608cc0dc88f080fb25640b98a3911e621e456e406780ce26d456e80950a060b042da8a9900fa0b3409a85a50a9a150c15b8351020221c456490771e6e3fc209acab70a06025416085b515320f8c56e845d1a2e2b22033c06715ba0254160850700fa0b347478f951de62b24080845d037213b204ac06700fa05cc51c87e713ee0b3c4da85150a2620f45648add156e29d41f5882110e1019e03e82cd02e628e403389f7059e3a1c4da407d838a2a6403e806713ee04d404a887080fb071454c822710e2080403e859f1f322b744da80cd0b063eb2113c2010582140c03e87e70cfa167c3e9861e840327dc2c382010592115c45e8ad909f61be42c58dc90c82089a100c1c5153221c44fb8d81040218da0e2c5030ab6115431189f706a221c455b8ac902060fac75e864f0d3e342456e407d8a0601f404a81c51532156c22a862313ee21c410086371bae031c55b8c3908823b6c56483e107de040c08b8ebd18223054327841b1cf108066e48ebd0393040c56441c594e20254438813513ee033456483e5066e12e47d289b50d063a3c6ae87cd15b904d606683f31b0218fc3458ab70fb23f2204ac2c908ae2ea4272407d8b4e11b4272850300fa14ac033855906a221c456e89f71592384408a813480fb03b4124806713ee05cc51c87e706a221c403e8655107a11b44da85a10a962b240818c49018e3b6c2b9407d812a11ac03e40678a0605cc16085b51532019c04583db0a5603b44948ac910e20f947f7846b15ba15c41938573070226d414f84b919b62f5c19681c5171d019e3f380670caa0bbc51e40678a060b042da8a990fce14ac6d183cf14e20cdc1d787b70d121a3433b86410742019c10082050392060404c8fcd107a26d20b9c17313ee0b7c70488f882e7248447c85d310e214141628173153216d456a8ac90206097c327869f1245097e57d8ebc82e72b24490887102e626d47f8863f0bf618dc6e480cd04be040c2e449239b3a2ada490c8f90ba614145258a99058a15644948ad512072b24538833315b9174e56c84fb0ba523fe2c18adc87471a2c1d148f992b205cc4da84ff15ba160c36c8d4f1c1a23ca1d7c4f715b905ce0e889f702ae256427f858702e6055c4ac81d113ee096c1d745c99d7217223cccac917e22ada2e9c79919451726094806b1c1225621d7d02311e50e5650184e4846f25f46f041bb903e03344c741618b920e541d7805d013a01b42e98161030a06ec11b8d0c91e3140c6f6408d87d602321d3c2d9052e0e9a0cbc045032d222644488f10312255221cc04d087123de0c080209177056c60e48b98b1633f46f14177853205da37ac25903421bd470648b583421afe70682390d7d08f614c823c91171a146c281e90d61188627c8f64832b294c3108a4f032a294430584e314aa157c50048798472064a310c4ad005d065626e802e832706245a686211ad900a60ca81930051219627b8ca281c702dc071485d8a0220d42628d9702d614aa41ac1330dee14aa194ceff212a062448a428b81b62c1c2568db506520a2c2c1821781c2085c782428ba0c60a2a3b4c16f006507de56489a3034223920d8c2c112d20b1414f8d21059206c469b8bc106ca366c1b1808b012a268c00d8115020636cc5c78c0c8363266c4da898306a6225c162829f0592165427281f70ed2317c0d88c81106a2d2406f41b1836205ac6584769933626d41a982c5053e07dc2ca8769094a131466484a3066e263c06a8aa883ef07dc2618b9119920e640998cd28093386c02448518112021c17a484989aa30e241fc4e3005d18e61578c0a82e318e40b848378a46416241ac2251dca07ea415c089010e0bd47e0450b8112142a414cba118de078465d482384560de46b1481d84f630e42d0481b84ca354a409cd8704e5200e4208803124d20465e083651872311a401c2390a2d0cd61ea83348feb002c5ad8369023f) (ReplayFast.packedGroup 6 0x115c22a80ab02a200d42648cd319a205861c78b90828b00240a2815b044211ac58041458a0e05142718e87053d054610f80ee82970d4c2168a36828f14a4004414581fe002209fc6f7004103fe235846d1a99002628385010ab214ac6d184dd07b6121409f8e771be6002407f80208013141c2808da30a560f6c09f84dd0ab2121473b8df3001203fe0e9846d0242352411883b880131404283852b09ba04fc2428df301fe368c27183950cda156473b83cf08da0ee400482e50b460cb4354400988ba050c004887310aa051c42f414393f227840a389e8801340bc12d814311ca2524004902282870e14817845d1946050c4ad8147127d050e0c4806b017e10e45cf413f8a0e140429583db09ba138c6d18385027e0a7c019806708da2f040a08035099232c46178cd113320be46618c1d194a139c47a81a10ec9050626e8e2b035903fe07f8d991b9504fe28385010a56048623682f10771047e33d8d2a823b273453989271186046624d862081ff372c1b080fe8217126c27b84b1099503fe19284c481a3128c262400b96de047c1b7800a817f01f446d8353118502e682388750322224205bc87310da207c48987fe8147222458940a182be186c2be82cd18561bc204ec2eb04c206a203bc1a1006901ce42a8353108101b62e1894c809f013c04e8a88809f23240c684ad00da01cc027892d09c22a2c5468bb916862fd4337853f0d66273c6ae879d1f32040403b406d813a2a240368986813b138c039407799822a02039ca8d0b062a3c8338de30ac229da036c8c912262a32027ca8d119201b45478189009e096c5a18a8909ba2a2c2af8a411b89013e464806d151a160c0278a0f139e0afc16f86471516126c03985e7130d01ce547804f141e0b7c3238a8b0abe23240c48e0d1da21bd474d863d14ee1b0c21084ce80db2a340278a0f03ae15ac0c484e31512244c4c382990c3207044e7404f89fe2324036804f014e261a036c5831519013e546804f139e160c27c806d119213842718a8b1512126c20c406d951e378c17586470abe2a2a027c8791191012e2708822808706bc2b78e84804b3a2c0128366806f0ac473e4035984a174c5e7851d006e051401a8c85016e029423b8b7f009631fc151811b02c6180c6dc80431902013c33e4043806a321405b8b7f009631fc28e82a3008601dc16480a119060c6433b834b08b218d2027c035190a3204027836d00d9013e0508c83062a19a401a8c8500e60d62025c0a119060e2c01ac0350142320c0a68b7f01e6012a01ac0a11906365c63f80370ba62f3c28e8c87006a3004030804f02a202740ca836b19020ef404c850b190e365c63f80a11906174c5e78037006a300402780bf02320b0c0a681de813b054458f841b176a32041de8d1b06ca0c8c0b384a6806b02e408e8449006a176c085407389da00da036c0f3190d00de0508c83006e0eb464083b11092322a027c5d301fd00de0688c89006e013c0d18c84809f013c6cb8c7e809f01b464580d1190e00dc1b58849190100de0368c8b027e31f40688c890ba61474039804f006e084c627815901fd013e0688c890142320c0278c81013a321413b8e5c813b013c6408c870ba62f3c13b8d1b18fe3a341fc878c80e702940518120806f32240368c8b079a04fc63e814301a2321c0508c8300ba174c5e7851d0baa19942dc85ff013a2dfc02f80370282046c08e80731802075c0aa8099044617b463c414182860284641805d0cca17fc0a58817024331e42918c84813b050c2e98bcf024602dc0a5857280db05845bf80b70ba62f3c04e812118fe04fc63e821b028632240508c8300ba09dc640804f1bfa1714099814100d905860908c7f027e31f410d80d1190e322428e8b1f04ee32040278161190a0efc6b48b490592140c68f83de82c3050c0508c8300ba147405284791bf6046c15141218142320c1c98120827f192463f8c890142320c09f8c8b0526172209fc64918fe32240ad851d027e0efc60e80a1190605841e8805f0b9105860508c8318ea139c2e98bcf0a3a2c7c63c8133188205a41208b7f02c20f7a0d1cc8706de0db463f8277190104fe05b812081a3322432480d0824305345bf40d18a3a03441df83df18fe028464184870715034663f8517014334dc0508b7f016e048409f40a1984a070c64280a51b8e0f1464480a1028a11dc0de8162814303440508c7f0c0619a464484ed0345058638383511b610286050816116fd070e09f8d3702410286021851d1b66028418d83491c4a2cd209fc13f070a322209fce11190a321c23981c3184a051405281630c121a0409f86dc838705845bf81bd82361c1a0b0ce11016d050662081e118f214a405b413f86da034669b8c80816f3214324839880972f9402584bb17ca174c6f880ff1902405c736404b8282174c5e780b70096048c04e802d00ba147459089af03fe17846dc8d3108e2176430180d107260fcc63f803d06921bec1888c8902c216ca090cc810776147458f8121202e0f7c644813f16fe00dc03b83510e0d04866408c010776174c28e901707be3224244812116fe00dc61e8db28297028c711413f88e2309402b83b3009e174c5e7851d028a02740918dfb02c6081c3018dbd1b7205445f284231d7504862e98bcf005a015c1d9804f08e2052c0908c25013a04fc0e18dfb0c02))) (q (q (ReplayFast.packedGroup 6 0x47608e807c844b2bdc2cc41fd844a3b940fe427f8c3a358a06ec0dd1f9d09ee6378c6b06d231ca13bc33d03b109b614e8d2484d3081401d8b3884cb335413d8ce2848b2f245e6836f1795084e1158ee5060d05160c6821281ff005c61a40e1828a038410b80ff086a091422a8df3005d0916124804c81ff0514070821701fe0afc1228769058a20ec13280211562213c54f88d513b624e40c489b884cb085c07f82c5028a09260048198848b051407082171aaa3bac1718523205903fe0708145042e37bc6aa85cd077e03fc18583dd1fcd085e0a280e1042e1284004883b0492069a10bc03301c2051410b85cb01c2051427985b51a8e069c00482419966241a10bc5850b061f2c48340e181c210bc830821709f6172a10bc0e1085e418410b8a9309ee172a070c21701c213dc1698f5f1f0a103c1fc88c481c3085c5588a7d09f603841fc840e842f00240a2c1450b86090410b8a3e848305142e184f50755085e2c18021030213dc45c4145842e031c2ee840f09ea091401084dd03020514381421784fe0994134826d0302177412084f5042e069a136c26904ca09fc12688b884d309fc0108181072222e2132c43d08660652124c181049222e2126c4fb14b1092627b84fb15610916017843d048102462b882c11e620bac7798f9902aa02442d14241a03a00ba110c61d0132168c110852a847f13541228fea846322c43fe815f11d1089e2b5831284470cfc36b421b8a42358c1108474842b140c044822f0492145429584850df5084e19c84fb097a1af4320826d0a7a14e438242079baa04fa0ffc385064d079627e874a83bf125c67a818d1c79076606681d3831a09cc0ec83a30c7d073621685368387059420a84110b2e290a09ac0cd0269070665c8e1c826b10dc45483371ae5018e0318134800f156c00341bf93fa25ea0dec1530c7106de134909682fb15440be41ad8592262a0aec4f702b9069606683e5020618cc0d288448353147c6a841a3907e05ee0bd8181118213dc461860b117105ee4618021005d05a667489aa82cf371409f4163893636da0b0c4f71b3d05462c18f8a828b157c40941438302069a09fc13f028a27bc47b814513de050c0a889ed0abe15dc3748d8504da14e40a289ef138a050c0a889ed0abe15dc377867113b23c141a98375072e0dca0a8c4dd027d051e7d18020828b138c09f4143827e050c27189ee8287271421a89d88283063411c83d9036d04fe09f89ef138a27ac19c84fb028222840c684bd0d761a2c2c089d91a82013a0a0c9c513d6258c450833909f606347598cf4827f27ac27d82268243361467a4107958a063447240f58322328a077d0030dd1026e1ea83a11cca2ba2039cf991ffa00ca034c8730702217a033c87310aa217c69a881e80130024280814d00ce130c09986f70922401407e8b9280cf019c28f800910ba15242d0406789ba138c0108067029a0024280848f1aaa1244735859701f203f40348165078e34f46cd80871f720a1c3ff8073101e062462f40698012124407e8501070e00a60a68b92801311b426e84e300d237bc00485010ab211ac1a88655013614ac28a861d0b36167c16880ef020e165c2498d55058209ec1c285590d1e03d40bd826500521c1c0fd402989860cac01441078ab21404004806909c6137429580ef0b3e166c28a83510b3216d43478105051a05ec3838f02820b098411f40ef8b3e1174019829f06f2019c28e814503ee03bc2cc85b50906042461984eb093d03be033897b0b2e06c424981a1085223d446d80bf166d026e6f7806909c6137413d80090a0215641ee84850242147c68f8463006606c414f814100ce336401a81a1017d01a627180ef027e37bc004845d0a02156426e846d00ce05140a385150c3a0ee404d806911ca25245658879031208e44f48f5b10be184c3148d4f04e603346aa8a8680d31374033815107d640bc280855909d61fac3f488f512b6062411c81611eea11341bd837f02c618f4121861303ca07ac439838f072601a47ad8143020a041c0df4163831214042ac82731ada27e47ad8d550c2d05860c485010ab21a6c34e8d4f048635b430989f91eb621ca0a8d02f1df22a9446d8ab9127e13ac24d853f09d239ec8114147827e137403380ef1bde00241c2845d028e3be45528ab919be13ac14f89070211051e22e8009027e03bc26e8067028a051c24d830911ca252443c84cd13d20d044d1414789ba09ec004813f00ce140453988f512b60d4c0c4883518e1051651d8a2907862882077cdef01fe140407783e90b46152442e40ef81fe03bc28f8146827f37bc09f814501fe03ba0a2c033004204fc6f785590ae20c5c6cc8de5049904fe0a2803309ba00846f785010ab211b42cc812105e215c424985b7188605442cf813f0a5505466cc8317181e3b3c07a82cb0aa6098c32c87a2828b13740108def0a02156473b81d308d611b407f814507ba368c0a3c4930b3e03f418641458c3a352404c8eeb046103be2808597090a0c2c052c59f0a5500266f78145001204fc2718501028e1374033838504f611ac236865502a2124c05284c9006a134c06f821f09ae03ba052c5070a0215646698c2f19a20e94052805d02c23d6c7ac8ca5042a139c28787e9159623d44fc895b0cae062472685d7020a1b520b0c0ab02c1054626e827b00ce) (ReplayFast.packedGroup 6 0x1ec0968581008d01ee2fc8243014a015401b873d008e015c02d807a806f015401b87230176015401b80b30e8a12742fb8687008e030c39c85810e7e3c9c3a040c380aa00dc05d80b30e8a12742fb8d4f008e33d42718748816700dc02a804700121d2460f873909c21c8c2f1808199ea06340d081b50c7900de05d805700b60204059815f0e5e00dc2fc824300122cfc39940378176016402b80370be61caa01bc0bb006e016402b8128816702ec02c8057024e17dc6a7808101861c940238fcf09c61cca040c1890472030c05d803700b2015c02d81e30c5218b46a785fb093a17cc05982730ec202043ad40e58486197c6fb40c3808e138c061819103121cca061c055018606640238055006e015c14d8dd316e9030e27180468167096402b805b0472062407240a988be33e41f5856506a610c41e94055806e030c02a87150e2e1c4c22f83eb1a2e1c6a02ac0470152030c05280550f821e0c24e815f0bee17d42fd8d4f1b92198437e877301221d7470e82fd018e0b342218f0f1f82194c0e14055814a030c02380a900ba02cc3c2878119f21a6c6a785810ea61c9c67a80548167030c02380a900b2017405987b507d6114434d8d4f0b021d843978cf509c61f52059c05900ba12740af85f50bf6357433083e7089d02a605480c3014a04bc0488175019a02cc1838772825f02a406180a5025e05d63d3804f0efe0c4434b849c825f016402b85f3016617dc3ae8d4f1fe102ce02c805d00ae02ca054c0c3006e016402e87150e2e1c442c283570d361a8434f8d4f0ca21b8c37e870d012202a2061c0470aae00dc02c805d033a030c22a843f0c46123422e812f0d42113c3b98081060d04be0ce80c3008e155c22a8623006e17f432886fd00b2015c094870c8187016402e80c30bee17d46a78d5d025e011c01b87150f4e033470e8c1f0eb9030e01b805900ae030c38a85f30f4d04b601b80a500b2015c38785f30efd030e023803700b2017460f812d0e221c2c38483570d36353c67a80c2825b016402e812d025f0d5c22883eb0f4904b60238c1f0d36353c5b5872b0eb633d40c541298252020606380808187002438c40bb806e011c270805d00b6178c7a2871a81531c2c7e6871303021a1c1f1842b0da634fc24a84af065a02ec38c408188aa355422081c51db62d241c1848d16e62d7201bc037008f016402e805b0fd613dc5b387ce806f02940e480370026011a03dcb3f00ab138c3c34047806e155c2b5807b20a602040618f0f045e067c02a8047071101561798055013202a45a540c3810201ec01b856b0aae016402d80c3025a0a6c602412d808e34aa061c56b033d02062b58037033e01ec04081751e1e08bc0a981ab05e901ee01b856b00b2017402d807b033e301a03dc03700f602062ab812d025e06742cc407b8ad6017402b805b033e2e1a01bc05d00ae016c03d80370102030c5c38b5d1e1e08bc783802303a9030e829808100f6155c0618b4b0ad63c3c0de832e8187020401b8e0f1fd5020601b807b00b2015c02d808102aa056c5ae8b551c1e358a040c03700f60cec2b5855716ba365460580c300461554237805700ba016c5c38097079a0f2425480810bc500de03d805700ba07fc02d8b8703962d7401b810d1f8106ae02b805b05362e12040c1c703562e0203dc07b056e016402e805b010207bc03f81f320aa301a0f7c05900b607bc10082ab0ee5080602c805d0b0a28741ab41ef80b2016c155876e810301ec02c805d01021dd43e286fd033a193c03f869f06ae1eaa040c07b056e3894100856b00b2017402d9055137e301a03dc2b7054215ac03782c903ae01ec040805500b2017402d85031bea085482a8c0717ee07bc604834f05de0b5c60942db8dfa1daa15bc12f174d072622b8ba7088a07240ce8d148393015c02d82c312220b6c0e4876f0eda1dc421682b709be1dd419e87c285b7016402e873f0e761bf4327869f06ae1d0a15bc2c30eda1dc402c80570bc624941a98ba1025a30620e4c05900b616f40c8818900121cca052c1c9014a0876222826c831700243d540a583920adc0ce87eb039216b4367818b0e9a029400387b0831716b4368862f09ea1cdc02b805b031502ce1ab86970be50296052871f00b2015c30340a58fd6087405981c908ae0b1c18487e10b5a1b4432886fd0ef60b7416d84630a06093c2a38469014a39aa184c009039108763a687eb0392087415bc0090fc1087602b805b0b5a2c2459f40b39c120c243bd81c9001e08cc163805500b2017402b805b0e9a1cdc0c481e301ca189429f82571aba0adc6c4810d043a1f3c059837d08a50c2637e864d1a9e38243a68d6d0e6d072618481c90f9e01741898cf90f790c4e18481c90d361a846a786510dfa1dec16f81d10ece1cdc7068e090e990c1e3f286fc839309b414e844303921ecc3c787a71fb21dcc37e864d0d0e16c20e4c29d04da110c18886a10ca21bf47ec83110d361a4c343876f0ee21db41f2845f202a072418387748623016402e835719f21e92184c7db0f821ed41f5805900ba114435086510dfa3a0409f430789be178a17cc873101e2e3441342d385ce093c28184d0850f0a1c034884110ce0f5466d42d19bfe0812158c29f17250a8e2c9825d0b261f1c7bd42998b26066c6c5429391661ffc0af88ea851b32c466182f9185d)) (q (ReplayFast.packedGroup 6 0x40c65480c7120e110476d899b07c20b3c5f4848c84032a940048ab3127e046c53f8109019a0cfc23084b913c2349c4cd82eb1de615c40828647191907960f2818d11b5079665184f51571076e46d8e870a0e2ae40ed8ab3031a13d45a189a10cde095c0dc8ddf13c1076e0048571154a02444f081a5032a01fc53f41c7954a236c70482cd05c60b7c4cd89e102062c146568ebc82c70624780411582362a9426388db05c60b9c16f822b1336045448d89e080ff140c03f8855155a0f5455c815f0b0a13dc7d886df08fe0b34366845d1c92058a0a0ccb30b55023e2528e7c80d313f41e54049828201a4024808f106e369479c856b0a4e02bc110414183b601247578141025e071c27e8bdb0d7a1904256819909c201a42328fcf12de22340f1899083b7199c0ed41e384720d4c62b41db825e13840248eaf0282071c23284ad033201a45d681e303b631ba0f1c049095a06647578bad025e13840a081c708ca01a42bf8c5f03b70d4c46882391431071e0a08049025e15ac0e38d7d0afe403c49581cd1269071e024887f0282020447e414189c201a40248a25128a0504470415b8aca0792055c4fd03223fa2034c26d00d20b9c6b1852103b501a6024821d0402056c1ce855700d20a74293830309c215ac757820920a6071c1df84ad033209b40558a4b03c502ae09782b50156116c105840916a501a614e8069061d080614e82530116021469c80699d2a15ac16382b509c208743bc8823025e012475784ad033209b46c7806904021aec345814d01f23c945a9884284032fd456389471dce238a0ffc26d03b715fc186415b9a9237bc13f415385ce3822094c15302aa3c3a024c1ef0092056c0e2856b1fde140c2568557025240841608d830caa07da0e2c46d0afe1242094caed009207bc281812f0ad6111460f84e1043614ac28a8129025e234439688e3027a150422a88c6809304bc02481c503fe056c14d818d0252076c17782c10d7a3c3c320902716f904a60c6812883ff234446e873511c101260ff80490ebe1cb448987ca83ff0a6c0ad4049825e140c27084651f8207bc2b584ad0aae07fc04b808b0a260b4c23a815b20420b042bf8201160e082c07b814d042a01241e342158fea32dc208420b909a216c39a885684030b04281845b029a03dc41a8a07040507fe256865503fe15fc0ad41ff8a06155c136822720420b040fbc14d04d107be0f78d7508da07ca0f7c1ef1a8a07ce28f8fea83df140c2b58fef07ba14a428f8d63183a20d40f6c14d03f504a60ed86bd0c8204a20adcd2503da147c6b18feb02b62bc20f6d055201e078e25681e1868e00a20edc4fb067230c45ed8ac683a33fc40668f50839715fc01a41b5867a14d42c484b4825f04bc0da41c9958a2b2c82488e509ea10720e3cf411a923c3a0e2c20b1ce9070e55f8b65145106d641f8a5e835713e412d82a6833b01f4472829f00ee268a0bdc07d10be2a944f48a870212159406685bb0d0623ba097c575025e00bc26e8a5b0abe06740bd8fd70dce190c0ab897904b2068457d827c833b00bc26e8a5b0abe15d448e857902f61ba40c48d85154e37544bc81d11385062e026817582ae0662097c12f005e270c0108181194613dc52e416184b6085c7a6412f825e182c017891d001213fc52b8f710329051e4cf8ac100ee237a097c02f00120244019412d991a0412094cfcd06b5049e41180768187076c0f08c4a81770b446e640b3831a2b6a04dc07d03ee05a422f807a811b3ffc139407b933601dc46d40699542264403b88d080bb168c290830c80b740d43ca82bf16f90166004898480af13ec04d405594be29cc0468a66808f01a477c8c59126d00de023805501661ba433a803702521eb201bc04709f6017402b8675006e0cb41cf40378d3201645e1803680b3015402c805d07c211443e4403780aa00dc3eb805b0afa1ba434c87b880ab011c01b80550b59016e070803680ab1b2c37580a4808f00dc02382f70066017402d80b30dd2192c364807b0bc602ec1758055093613dc27740bb80f6178c05986e90d92192c01b804705ee00cc05d80551072030a05dc0bb006e011c17b80330ae2002440240c380ba016c06140bb80f6178c05986e90d92192c01b804705ee00cc02e805b0fba02ec24d82eb107213c203dc0b30dd2192c01b804705ee00cc32382eb09ba02ea023c12d006e011c097803700f6049c023412d80f604b401b412f82de01ec3b18563025d049e5818126825f15e401b412d89ba049e7eb85e280f7011c03d81268253017402b84fb1715049e37486990d9200dc0b7805900b61f143ee8d090a76058205dc6fd0ee901ee03d80bb0dd200dc01081810d32361402c805d1f9a1d747b38450817700dc01082d917c20afc0f68f9c80f71ba403d80bb02ae00dc010873b0c4e015c02d8181211d030e24d84f081771ba432586fc80f7192c37e8d85006e051c3a840558dfa1dda023c04700f601543c3407b8302008401b40478f1201ec3c380b30dd2192c34c82db008e1c3c02c805d058632ac3bf83570f0502ce01b80a581c215f203dcbf5175616b202ac18d0e4d011e01b811b008e1e1400482a50f0d011e01b80470dd20154219878080ab15f401b40479f1a1e2201bc037014a1c9c01b80a5008e1d4c02a873d00ae016c70681890c7a090c8474047806e) (ReplayFast.packedGroup 6 0x5ac0b283c71b2e0b040d8852b1092214401a81a1116602fc146411f829a141400484a5023a047c29484e301be0e1c158411f83f60814160852b0a16075208ec52109b1045600c8db305a1037e70482df0a0a002404982c501be130c1e340df849e156423184a503aa053478140d18aea06fc2bc86e70c861ba46c28dd501a2350c042889d1aca257a068c961113e35944f240c38ae20282044cb07008d0216042807d014a1ba47c68ab4810b02142718aae810b022446b80c3010a0a6c21d89dd0b0e2faa061c4fb1542265c6f58d4f19ea235a042c8d71276021455780c3033213f4034899719ea02ac3208eec80d3064414d8b1500d1030e0428aaf127601f427e8208810b24ec271808500f9027627f80a6813703340e0409782ae00f2044c07d014a1ba435a88d7031a2fd455a40879c1a2f8c6fb4085804213fc0c0820080d3064403440799156022450884e300f200cc50b4079915602245088087010a284c01e8079142e22ac0448a11014a1ba46c281e5137623dc6ea4089831a3e0c50a408791560024508818d010e285c05286e90d6a002450880851426125c70a4087801228444558085183e284c03d896c810b13743238a11010e0bac4dd84e1142e02943748d85010a3752043c4dd14221da42708a16810b0634455407b892e159c09086450d8235944ba86a280f3013c2718a1113f61cd4505407584b2126c4d981ab07ca27a2033c29f03b5018e56b894f04be04fa01ec4e300ce37bc01e814d010e15c403c819f001213740238a410a02022405880af0a56141c03184c103ba0084240811c80c7140401e80630ae2011c2ac8555075e131201ec0630ae2011c2ac803d00e9018e2b885590aa6154442e865d00f6144c042806281130bc42b88099069e1a9c79c40878ae2137402382f10ab2021c1798f9502b21a3c14a855100f737040b286ac80f3002440640678012011c2234063810e0224023800909c629042238f870042073c8178db11602077449f895b1266249c2c187ba80b7068c46788db1b9e02fc1b8405586860342023c05509c6010c0008501001213744088f5d00b609a40318317035214ac0b685070a2a3ca402380671b62370404386530b4a0b34158807b013a03dc783817916da1f7c04b902f00f220cc804880e812f05e407080971e0901ee6d88b9280cf33146d880fd05220ac2031c50109ba00044088f5d00b609a402a84e30086002401084c50bd2018c0d4852b1a7636c407980fd1cb60ac2031c54f105a1034208859702fa1c8406a405b8002138c02a806300b636c426e850110220d14335802100fa12fc196800910ba3474283802500fa019c03c807b145e2ab40c481e280f701ec3c88a2080f70d4c218882880f3236c47580bf1b9e10c46784067a05e24fc4a7895b0b0619cc50d4063810a059202dc0430ab212fc201855509c6002421484dd0cd6008403e8343068a0004280881100aa135c13381bf053e40940cf803500f6217410e8507008e06841a989051b6232c40618b9080ab010c00080090a423ce46d2846f0b41011e0ca860b12fa172c012807c80870004280856f0a9220442b8856b053e00cc004885d0ade15ac03e85710a0e166c1bc802500f600d41a9809b19ad00960ca8a7309360152000c025068a140452580090ab2137427184bf0cd60084000854b0aa6016c04982890e4205fc0d78eeb0ef214841704001808613742718025097e19ac010807d1b361404525834500f20d0c00485590126109406f8555001a018c08f8721056a098c42e80530a0e011c329811d0002169424d811518b2019a08fc2bf05be0ae206fc043004a12fc42e816b0b3a0c3418580fd2061010e2808a4b004a138c26e866b004215642058e7700120d1403c84070cd6059439480930512094c174804301ee0be401a865301362e62012c11f0a3e0024049811f0a263ccc2808f29044e37bc11782e71a9a08ac26e855905c6009452582b50a0e037c2718243193203dc26e82690a02326410d84c50bd2153c07e88d2843706fc0c08fd5043601f408e80470fea000424d8066848708bc17184dd023e144c004850101263ca411384e3037e3ccc1158559004a09a452582b517520c04121825684d30fb43524257955206047ea821b050d090e11785590a020c0417184dd023e144c00480931e52089c6f784e3037e037c5258f330a0e1bfc07c80d50bd2060410d807d023a045401a8b63086205a2117c11f001208ac2d286531b82014c01c8aa91fe508ae08f854b0b3a1484186830b01ee104a113cd930a9a0ea210dc0e10435047e11385490b42047c2d182e71bde002404985011496194c1a7814f060a381c5c942278a0220d4356411590aa3be408a421d91ca23d446d80bf16ae23aa10dc17902c337144868f04812f00840c081611219024e049809705ca1454721421580420604486820b9baa190437980a48413418c46b41b5886e06d41cd4201917207f629685391b7d00de01b85b282e711ac0b941e5801202420edc07b00f9071e26e807c800f24fc28284dd0012001c4f08d2700fa071c048829f00f63b7c0fe400780122ab449f84dd00fa2a940e3800718a2288203fc4dd03b601f2003c0cd14fe001c49f81e51566137403e8195038e01fc5104007927e140c3df800915662a9427d8201000e16d422a8a211a4e)))) (q (q (q (ReplayFast.packedGroup 6 0x1ba401a901b1c16009201ac50300460bc40078fef014a1ba441e86550132368c28881a71886010408280348083029437482eb006b05e4012c6b1034e060405286e91b0a0092007c05f00a2003c2a183510ad615c4011856f00fa01040109049021200d47fb86371fe202da02fc56b0ae2008c2b7807d00820084824810911122914028c56b0ae2008c0078041006a1d944cd89b10a82260a020c009001d00d600780090ad615c42b7803500fa04244c78a950082233a007c00f006b15c4011c0010065008624b849b15b5007e4db8ab90c2e3c7a007c023001e15ac2b7807d0ae2263c46781a10aba001c54d89330936383431e877d1abd003e011856b0ade01f400f85710aba0084003803500b6003c4f0893f15721bd40c98163023208d411d80438a12259a007c2590dca0f8c007890f13f2269c706400f87c60684007892712b60d4c24d84010d82133a007c3e3034209640c48d6d0d7e09c431e86370c2a190c2dd81b31aca126c11982cd10e6003c51d4035912e266c4b489b7000e126c48280350c6e35b2010c0230ae215ac00380130086241444b89ab1336062401040438046001c009801f0ad601442b5856f00fa007c084804310aa026c552405190ce026c55f404384b216bc42f88410b0a117c34a849b10e5008e2b58023152a15ac55983e315a22b1422f8ac51a2e2b6a011c023008615ac46788db003e15ac2b7807d092e3a4a021c56b0ade020403e4041965e16240ef40238ad615bc03e8497003e15c44c78e93133500864c781bb0119007e2b58a408003007c06f801f0012007c01180430002137404b81790042060411683fb20fa05847da855f10150006000801e8047007c04b801f00421304021801f0042008c2ac804114960c5c02840418086007c0108317058e008c2ac85930082065c06d817080a305c41d78e528087007c727801f00460b7c2d190350ab20afc0db85ee8047007c00480930a9a014402182bf0bde364c0e7802302262df4039404380a2157407085770dd2361400f80430ae215bc0bc822d0042060401240518aba038400f801302f20854286401f803e0b9c70485c0803f007c2e0404d815a017a00fc051079e01fc0c58077009a060403282cd05be007c2ae856f01c203440b3401f80ee014403282df009a007c047859300c101961e08065001d023e1728a691b5623ec7f3406180ee01846ca804d003e0b1c70f8c2d03f2023c268830a80a3014470440a98b4a0f342d1405180ee007c028808b0c3a2832047c1f500990186770804c80bf0b1c05e8e1e803f0b1c030801f002a017c14c813680a301dc1238fe700de01dc163830f01ee01440268b39027501fe106807780fe023c054816f135a050c03b40bf91b2081a03bc0e10aee1ba46c28076815305d40d3408f8f3e170203fc64705be37bc28885190ade069c2e08dab058a140c1278a0d12d60b4a03bcdd51d4e2592032c141048d015617b829f00aa002404488e51c2623ac46d8447017e117c13240558346002447587ff007e04d4467403f800e011a01ac565100100966ea87a904e5001e271802503ca001c26e8edf01be0a7c019807d006a00fc0048169033a019c24d80550342096415981a280ab260c1c080a8807f23d403b89b6804b001c0c08009004a02943748d85040e375401f89cb13be0f546a189e6807f0094003818109ee0802012c4e3000e06040128089001200fc02a8a7313f22a6c5658dd51e320cdc5fd4055801200fc3728865139a275c80689e8807f04fc4328ad6804b001c00480df09ba138c01f86e5004a04fc4fc89cd137a209c4f084f707aa10c476a40258012138c06f80070302328c02a802509ee2b5a02ac4f71475009627180070302328c012815f1a0d009627180070302375431f86af04b615c400484dd00fa18ec16685a31f2a0154283845d08fa10c4012403f80fa060476f829f006a00fc032896910ca26da032c1a104b222cc7c988a6807f04841494007823e001c16481e50a0a0f1c0a6810e800f047c26e84e3004201f400480071d0e141c29080550aca00fc5338ad706a6042c0dc81ec807f1374271802100fa047c00380550aca07943728f9508ba3a1c28380df007e282442089cd14e6057c12d849b09ee3e347288d130d82105c265403f89c6008408f800700aa0f5401f405581be215403f8a20807f001c08f8e870a3e15c426e881d09c6008403e8353086233c407e8cd2800f045c16680df09c6008408f80090ae20bac01f86e500ca001c6908a0914ce3ecc5394007807e047c1758571022e15640328007080e260458c400789ba138c010807d03ae348400383530b2e00fc282811700aa0d8c08f808f01f6018406a40fb868a135c6e140d580be2d6a047c4dd09c6008403e81d71a42001c1a9803f023e0bcc1758505022e01541b1802302222c640f88b5a80cb0d14282855917520a8c12e840518c100fe08f82eb0ae2141408b805500121294356808f0a9e06a401f80651552171a032c0d501f6019201fc40d0822165c01f4117823e1374271802100fa00242828f871482111c70b857105d620740ac808f029a04745a281fb19ca348412880f700a62dbc00b811682b3047c17585711f0e26fc58c411f89c6037c14f811e824301f40b481a112e6057c40f411f8a0a002426e8cb5023e138c010807d01be) (ReplayFast.packedGroup 6 0xb3c30288e4806700cc0048099011a2b1446f8c1f088a026c2708259158206842b3812f0ad6208c7f78365011e0d4c3ab8ac3192e126c26786c10d8a1b6c2df8280811b0264046804911c90236046812f009202643e88033120e026442f8277150d02360248099134633d46a78099011a412436c408d8132028401984fb01190286271804909ee2b0a04cc025054a00cc004803308aa00ac05286e91b0a00cc0d38181040237541149021013102360048ac4809f00ac8104033809e00cc27180a110b22aec0af808d133e096427188df09c22b042b381a1083e0b346b1850715862ffc7c686c0811b138c55d858111be2a0c04780cd011a402c0c480ad0122250a050c0490065013e01984e3009e02760248a228067013c0198a29009e0274513403380662afc55e809d977e0292019c0a10066217c02790491596001c4a484f9013902860199049158a2b2c42f84f51f620b34323812f0ba201f204ece6f038500ce0278033006a0294374809d014205e44f38f8b13c502860278080813b02740c0820b194613dc565409d834e028404e8ca3158a13d456540a1834e041c04ec2a109ba01f4565849b007e05ea04cc00913c5013e02780010141013e024809d02ee09b421480a91b2200bc027809f011e02b480580cd013102b627189e2809f215c027813f09c6209455d40a9983e0272050c0a102ae0272050c09d074e27a44a488e50312083c651407580ea2b2a04ec0a1013a0a94259899e813b028404e8b9a814f396403e40a1800200ac04e800901be252428089a3041e028c22d8e770dca0282051c0df008d028605388e4813b09b422284e3013a012404f8a9f133e16bc42c409f9b22138c541409d9b2200bc42b899d009e074454e409b89c6267a04cc4e310b1023e2718a9e8103009401982eb1f2a3a1c2b882d50a2611bc80d890680f309d4019402b8136020407b908d005e027421480791a3a03c40a6802b01422c44573809915fe2bcc585809f08e2023c0918da08143164404d80f700f216340a6858f0276423410285590aae069c444409b805e027404d8b2d01422ca41b58d971649028604d80e91659026e017809d06da0dbc594809b1649027604080b1026601e42c785590b2216340a68053040a00e405180fd013a2c7457780a1161d028e2c680790b2208142c78559162608945758b0d014304ec848409d81fa03dc57e409b8ab2156c1a640999a5e2c72047c42d0c55020603c858d0a5614442ab855909c901fe5d2889680f314842ac855709ca15142a1852901da01e426d85590332155c057816b029a014c00d835f04223ce42e0888880f31564076821f015e2bd412a85c1052e15642ab8199014501ce4858189114500be01784e300e501de2ca829b1ff501ce03980790c1608dc052407380e601dc03f82d915c601cc03b83a700ff01fc004802e80ff01e44938a0900fe182c0d18189100501fe039801300f3001c0174077805e260c3058007124e02740d14073863a01cc003892680e7075c0398983005e1374023807d14e6003c03a8a4880e7075c01e802e80cb01740078025152a01944c9807880cb01740128a95088a01740078025152a00bc54184e1152229e440e835300ca0d1c82a8a93070233b4673836f03de33aa032c8cb125e22d460f898880bb013c0178f1514f201744c488cb004a2a54007804b09c22a4440e81a106a6017e0e58c9680bb2a4c0278025152a138414d800f103a2a4441f8a7906a62cac78a84f707aa1bb4669845d03e501160188045095a00bc02e826d08520cf4007805f10a613840e6886e80bf039c78b81d9114a1e7c2b6405d895a00bc19e802515ae21cc78c88f501663c5a022c031004a2a6c14e8045131a13844668127152d01160128a9b053a003c171805c80630094018804f153620fc2708a7d0e6a2a5a018c0310b120094007804515ae28ec439815f1116196c35582fd059a169422e806d1fa10116256800f008a0334270886f07ae214c29b802e808b12b4017833d03a61ff44748135116100c6022805f006201860c69065083900c601887fd046214e412d82bd024a22943d78886808b011402fc63d1a9e1ae419f8278808b011406680c8808b3874139818d112900c6298826e804b02943748d850d0a00c40128045019a07a42074045804e00c402285830a5e07f2022c0450061009601880a50dd2009c0128151109500c60188051804600d6003803c806302943748027006200940708fb4804b0004012800f009e01e407080a080633e3443540278046009c0038034804f00d405286f10d5e1ba434c80250002024410b802705e63e5422e817900be11ec02286b1071a13dc54980311585009e01a82c91b06000401280910a060bc405286e9001e009c0d6808b01520d3c166823300a2017e09f824d195d014605286e90de6198c0bc8051042e3b2c5a7807880a31ac417d84f71465011607780a4804f00d41648d83004a0244178800f1b56010407686551dc2009c0b880a907e2066c32c87968083140c1648919069d00d601280a50dd2004c01e8759117e41cc1fe4025804a008c05286e9006a0bc441e800f1fde002422b82c9035a0d446c180ed0132011403783b6806b00d40048001042e36d435883b5067e1d5a01ac0090d6a27fc35885850a6a2a0c733812e804b069c1248023014a)) (q (ReplayFast.packedGroup 6 0x44ad8047000209640089049013100ce0008455005a00240268001136e002400890490b1619045a8402d800200b4019800915ad00ce00089f9004200cc54d861720162ae2019c03f005b00040168ad70002009c55c83eb00b200040108873004e27e4081825b0dca1be45268dc908ba2f441548611136d00b60168001004221cc0af89f9136e261418f402d8002008443986e500660b34016403380022ae44fc802110e63e5422e898507fe009a010c00100761b944fc825b00a22b5c0208a3b010200d40198011059a0264323895b00fa2c1c0108a9b157201b411140818002010451d803b13f2096c04a8089000e0202044c001008228ec01d89f904b61b94008809912b62614001408192b6181447a404181022c1c000808100a200ec3f6800f0a06093c7048153012613440208dab1679020600080811536256c0288ad7007627e447a8d6d0c7e1a2c0178f190dc2009a040c001205e256c01d89f9011203d400840518012000401d89f900f2256c00881911baa190437283f4807700ec22b804f000200ec3f6805105de0bb40048011031e10a474c82ed05de115c16181e70a9a11a4245405180760024000802700762ae41f5895b08ae41243f68011031e191c214807d00420a144db857105e204f201dc001004e004c82480070f3600444c28a9b067e0f940368c9a806700040198051160e2ae40138a9b08be00ea028c001007a16a2019c0010006328c4ad803d03220042012c36918bd008e0a686f70175000601280a50dd23614019805100022c1c0118013017d008e012883b000301440118025000209040d340018002020401980a50dd236140a1820680670144012808d01c202943748b071f1a00cc000802310d6030c519408d814a1bac01280271bd6011c6da4033814a1bac019405f8ad60d4c218881d00bd01962718acc802300445688027011a2aca016c9851f6100762188ae517110046008886d00ca009c04d89f5152a0f94066800f0b0a2b6c4c2802d1e360072032cadb00ca27d40138ab307d6115422085850fc6241c2f8891f136215742b780c700fa126c7aa4065802221b40138ab307d62082008c11b002201940c340118fc62a5400889a90586003c22b80270be23fbc2148755068e371c79f85df1995004600889f481372a5400781a4811b117c56d8e2915650216081802680cb2c1c436404d809e16a201dc7a1005d004654a800f0b0e0a8401d8a35013613cc36c86e30d0e1a7c03c809b09e6009c026845d0021013622b8e6b0b4a29a40268d4880230b1c22b80110cfe04042148e1f051e1c0201dc2f700ca01e401d406580f225546c68ada807716a451a82cf136215c416682a10b46141c3238adb0e9e17ac03e402d8c8e16942d1807d08ba141c275401d85d626c2002c445000a187c002845510c5005619c802e800b00ec69280850ad611c400a802f029a03dc6ed8849103a34dc6b1835d09be08fc002801b037a2f9c68e884700161fbc1228d230fde02f462a8b7717fa30841aa802d20990056692826d010a15ac00e8d1d01ee02c40a68015002e0234098851f0a4a358c7f5814f00ca183c165408d8ad604a47dc8cef14da044a00ec4930b2e115c24880b701a2007423580851b6234cc69281c50ad6088407b80af0192368c2cf808c81a3021406884e30fdd034601d80d0817b202405e8b7a81a3028441f40c98fbe20fa05ec7ef100d02de2498d25038a3ee422b80851b6200ec01780f70fbe138c3f780a184f60284634836b18d902861b6836f18cd0216042803b888a15ac01d8133092611540508e90815b15ec0568c9106d63252056c36d06de323a042c08504a202142b584451a4a14a40e28fef1bce1952042c56b029a07ec04280ad1c6211b40b940ad829a021422288608153006400b801b009209ac1f8804a810b164c569407b89c201ec042402b8056146a050c02b02e1027e015881a801b00ac006409d80561a3a04dc02b116d023e0158282811b00ac0db407980560d4203bc02b06050016015800480eb00ac71a40658056347a025c02b0aa9012600c801b095500ce7178027804e138c019804b00ca288a019c0270066012404f4033805e0cdc1f9802700660b1c03a829d061e01e41a3824f09c2066410981471d5e317203ac03300ea08f401340758096009c03c809c8097012c032c049004d012e0138065013600cc025883b009600cc03c88df0f3600cc02580db004e110c15d89e30896250a025c075004e00cc09784e31506012c55d8bd309c2023c22e8ac10ad2052a025c02709c6237c097807504b2012c4a188b50c0a3964560404b804e138c54188df04ea07bc1a3804b09c20cdc1ea8d5b192101d6032809b004d01960328c1f004d019603a8027006601dc03c8943025e023c58384e100ca0cd4560407989c6009a03bc02709c62aea03ac02b004e138c46f81d700662b0c43c80ad00ee38ca013c03300ea009c0448b0700f2029437582290eae1b6203cc12f00ea01e42af85790dd21ad45744079806601d4013828b00f200cc03a8027160e02240468a23133e250c56080a50c8e1ba437982cd05d63614325866305f6327c4f1407980ea01e4046c00100eb0724003802b0066140471981c70066023451483f7150e252401e800f00ea268a046c03d0119026627e8138811b27a412d89491346) (ReplayFast.packedGroup 6 0xda007c001005e0014271800d004206d40cc8009005e328c4f8829b08ca1e4c4ed4001801e000c018803d001201f404480110002161c29c8041012e4002008c00f000600c401e800900fa000424b80931f01003e018800d800e0014009400b800e00140098002800f0024002800700160034008802f003a003c2718823003e06645188329145620bc4b8891507aa01ac0d08c451dba2dc2007c02f0016000c00680070012001403e84e5053e011c007860f035e019c40e844714823eea00fc01d005e0044003800b001200142718823004a007c4a8806510d2057c0434025817220644d2890102be01ac27f823901ca07aa00fc1a1116a252c02f8938803b00bc0a2801080331af432080608023004400c800d000e001400e84e3115e21dc3f9803b1159007600680328023002c004801100aa001c0058011001a0224049829f03322c5403f40118032002c0038009000a138c017846500221fc443a8891005a223a008c02f122e004444187fb11ce057c03583d5003e23541a9801d08623b74678401f885215fc2218ed5068e0c845934011892e02ac00840198016001c004807d09c6221444988ed005e0ce406e400d8016000c00382df0bde003474a85210b46169c2a68155018a092a006c00b1fb2000a005c007001200f400f852100160b8c0ff84e48017002c00f802b000e00f400482cb09ca3e6413082eb000e00f41788571001200642bf860d016a2dcc006401f805e001c01e8009000a3a1c1758029003e00140048007007a3a1c175800b1dd60b2c01780291b6a01d41668583006a066401785710b020a6c1a38c63103a009462e403591b20ca47d887ee805b0ce40358056805301f4000808d0ba1002e0048007007a002c27240198ae235c4272401585e200242bf8148801700142c0845a800f001c2b58030800f00a4001804f000a116c0148003000a001c0a98794800f00140148003006206a4017800908ca009c2c2860f035e001c01682330a4209442d182cd05de00540b2870700a6110c01c80ad001600643fc8431007e00d427d803e806b00d468c8830807f20643fd81a110d100d624c8376805b140c01480030582013c00381f6805300c400380050b020a6c1a381a9010600a200fc01f0b02011200fc01f13e62b3c4358581152639fc5584021827e23646514019909e1fdc03d8814802b044c65b80c10059000e001856b000a008400484e3002a02a44158052802b000c80780030886000c2b58005002a3f040948f0f0ca6002423284e302ca006200ac003002a0084428803507de3c1c0b2856b0012119427180199e7600bc00281a90e0e03dc6e080530fea105405080190b26165c7bd87ee806b005401a80f7082100d6010885102c90086001826d0886000c2b5808309c6008413680050afe1e2c6b0851f03c100860018005049e094c29385211ac60b9c03b802108b500b66a5804a80430534029803901fd00562218002802321f444088850e6a220a001c009000a000c2808cb50006001c01780050012011c0108337002201f400f849b011a0054036804d027e340c02880630ace1c742668163047608d402186f4802b00140048003000e011c010802f002a007a010c00f00fa008404081a1103a023c2238a41192d00460018007005e0014023801f002206240288059002b0ccc01340118012000c0038047000a016a001c00109f60044049818d00f2001401a802d00660c7c16780030129004600084fb001201f48088001002a33d40084015800213ec004807d092e12dc35c8ef5006900466ea803e8013009c73a84dd005e117400284e10002007c0048c3f0d661aec6ae867900220f540ae4009802a0002002c005003e0024000802f06723d7a018c01f0b0600bc0038001006212642e740858a062c8a03cce0901be140c1278099010a01e41628cbf049e140c1ed83dd113204542334085849e037c281808501330bfc295408581be351473a84e480232fc404240018002004203fc00100fd025e0008d7680c7000403140678002019a02dc00100b501560008054812b0004149407d800201f2049c0011111023e000877c811b00043724089800216a2042c00115590206000898e80db00044754059800224ca028c001129d013600089aa80830004487403f800225a201ac001114d00ce00088b2805b000444b40218002233a00fc001006600b451d80a3000200fc010803515ae007c54d403f800200cc0168097147500d60048033800223d40598011005a28ec0108873006200cc4fc8dd50c7a18dc35c8dc91f4201f45818647136e0b34042903a806700040168a3b00420b7c323807d1c12077c04789b6806300044c2402d80020084439803315ae057c016803105d6191c03e803512b600f40088ae111e900ee035802f0672015a01ac57105d63e5416a864704c208640038b73013e044a019c02d00620bac13085710042191c019812d1bbd00ce000802d00620bac323807d0012004474385071572256c0ad802e806300040108873136e00cc54d86171fe218fc345803115ae009c7d2800100120cfc00840318002008443989b700662a6c7f8863f0bf6057c018812b12b500c6000802100660bdc2388031000e0042019c001136e09640198ad7006a2ae42b4800115720084439802720920fac0038011130a3ec472a80a6806b))) (q (q (ReplayFast.packedGroup 3 0x2c1c14d8d25013a03cc00a80eb029a03e4796400f801e000427180050026160402e4013801a161c20e800109c6066400780130b0221ea009c06900010036007800109c60024009800d0b0227444e98909113600647734013800200bc271800700122c1c00889d113a614cc013400f805e003c21b907b004d003e002800109c6003c013801107e600bc06b813f189a328c21685e480230014048400f801a0014000802f09c6002401081b5086e003c03982750b0e32bc65486d90d22033c06586870026220c4a887471272060c00840138196033c0c2818911da1cc446a80118aca0f8c1a98d7f084e350407183311a62) (ReplayFast.packedGroup 2 0x1c5d382c9000a13cc2718023029a07dc101852104a2358c45d8fea800b00340028007001601c40378052800b001c002800d00061e6c00084e30ad60024069800f003603640248131021a0fc47e082af0095003e003800d00060b0c00084e3001602141288052801b0bc4000856b000e002400682a1001e)) (q (ReplayFast.packedGroup 1 0x1c02980d9000600443cb40038002001427980070592002c0458053002e2c1c00d83f1029a138c0118203073a15ac0048003055a0124025400b8002) (ReplayFast.packedGroup 0 0x3000a00042718db480070004005839d0116))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26263 : (runProg 6 (evenMask 217) (s26263,get4 s26263 0) p26263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h64 h68 h76 h80 h84 h90 h100 h102 h107 h109 h116 h117 h120 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4922,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1126,(R Z5591 u100 100),Z1126,Z1126⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7322 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3470⟩,⟨⟨(R u7 Z308 7),(R Z5066 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1365 u28 28),(R Z5761 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7590 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3696⟩,⟨⟨Z599,Z5216,Z599,Z599⟩,⟨Z1633,Z6182,Z1633,Z1633⟩,(R u126 (R u120 Z2809 120) 126),Z3877⟩,⟨⟨Z864,(R (R Z5450 u100 100) u117 117),Z864,Z864⟩,⟨(R u38 Z1879 38),Z6965,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R Z3120 u128 128),(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4967 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1163 71),(R Z5623 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2204,(R Z7403 u80 80),Z2204,Z2204⟩,Z3524⟩,⟨⟨(R u7 Z338 7),(R Z5108 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1447,(R (R Z5791 u107 107) u109 109),Z1447,Z1447⟩,⟨(R u57 Z2525 57),Z7637,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3741⟩,⟨⟨Z657,(R Z5252 u100 100),Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z6411 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 (R u116 Z2911 116) 120),Z4116⟩,⟨⟨Z926,(R (R Z5484 u109 109) u117 117),Z926,Z926⟩,⟨(R (R u38 Z1950 38) u46 46),Z7018,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4507 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5000 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1205 u56 56),(R Z5665 u100 100),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u76 Z2281 76),(R Z7491 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3570⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1535 126),(R Z5823 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u116 Z2590 116),Z7722,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3786⟩,⟨⟨(R u7 Z710 7),(R Z5285 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u38 Z1730 38),Z6892,(R u38 Z1730 38),(R u38 Z1730 38)⟩,(R (R u57 Z2948 57) u58 58),(R Z4219 u107 107)⟩,⟨⟨Z1032,(R (R Z5523 u100 100) u107 107),Z1032,Z1032⟩,⟨(R u71 Z2013 71),(R Z7075 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3341,(R Z4623 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5036,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1274 121),(R Z5687 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2403,(R Z7525 u28 28),Z2403,Z2403⟩,Z3618⟩,⟨⟨Z512,(R (R Z5167 u84 84) u109 109),Z512,Z512⟩,⟨Z1585,Z6030,Z1585,Z1585⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7759 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3840⟩,⟨⟨(R Z779 u12 12),(R Z5423 u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1814 u67 67) u100 100),Z6928,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u57 Z3021 57),Z4343⟩,⟨⟨Z1088,(R Z5557 u107 107),Z1088,Z1088⟩,⟨Z2083,Z7182,Z2083,Z2083⟩,Z3424,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4931,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u7 Z1132 7),(R Z5596 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2175,Z7347,Z2175,Z2175⟩,Z3475⟩,⟨⟨(R u71 Z321 71),(R Z5071 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1384,Z5768,Z1384,Z1384⟩,⟨Z2491,(R Z7594 u28 28),Z2491,Z2491⟩,Z3712⟩,⟨⟨Z620,Z5225,Z620,Z620⟩,⟨(R (R Z1655 u80 80) u128 128),Z6271,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2837,(R Z4051 u84 84)⟩,⟨⟨(R u26 Z875 26),Z5467,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6978,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u62 Z3181 62),(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4982 u107 107),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u71 Z1171 71),(R Z5630 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,(R Z7419 u80 80),Z2242,Z2242⟩,Z3530⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z5115 u84 84) u100 100),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1470 u30 30),(R Z5797 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2548 121),Z7654,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3758⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5268 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z6542 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4144 u84 84) u100 100)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5490 u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1986 7),Z7026,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 (R Z3263 u125 125) 127),Z4565⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5016,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 Z1212 120),(R Z5670 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2310,Z7504,Z2310,Z2310⟩,Z3589⟩,⟨⟨(R u26 Z446 26),(R Z5150 u84 84),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u126 Z1546 126),(R Z5830 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2632,(R Z7741 u28 28),Z2632,Z2632⟩,Z3803⟩,⟨⟨(R u7 Z719 7),(R Z5290 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6896,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u121 Z2955 121),Z4231⟩,⟨⟨Z1051,(R Z5527 u100 100),Z1051,Z1051⟩,⟨(R u71 Z2021 71),Z7087,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3376,(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u38 Z266 38),Z5042,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R u121 Z1280 121),(R Z5693 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2427 u63 63),Z7541,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3645⟩,⟨⟨Z519,(R (R Z5174 u84 84) u117 117),Z519,Z519⟩,⟨Z1591,Z6050,Z1591,Z1591⟩,⟨Z2740,Z7808,Z2740,Z2740⟩,Z3859⟩,⟨⟨(R u1 Z817 1),Z5429,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,(R Z6939 u80 80),Z1819,Z1819⟩,(R u57 Z3034 57),Z4364⟩,⟨⟨(R Z1101 u30 30),(R Z5564 u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2093 57),Z7232,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3430,(R Z4713 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4954 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1141 7),Z5611,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,Z7363,Z2186,Z2186⟩,Z3505⟩,⟨⟨(R u71 Z326 71),(R Z5096 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1391,Z5774,Z1391,Z1391⟩,⟨(R (R Z2505 u80 80) u128 128),Z7607,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3718⟩,⟨⟨Z646,(R Z5235 u100 100),Z646,Z646⟩,⟨Z1659,Z6358,Z1659,Z1659⟩,(R u127 (R u120 Z2856 120) 127),Z4083⟩,⟨⟨(R u26 Z882 26),(R (R Z5473 u107 107) u109 109),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u38 Z1930 38),(R Z6994 u28 28),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u126 Z3206 126),(R Z4485 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4987 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1177,Z5638,Z1177,Z1177⟩,⟨Z2247,(R (R Z7447 u28 28) u80 80),Z2247,Z2247⟩,Z3545⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z5123 u84 84) u117 117),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1487,(R (R Z5803 u107 107) u117 117),Z1487,Z1487⟩,⟨Z2570,(R Z7690 u28 28),Z2570,Z2570⟩,Z3763⟩,⟨⟨(R Z699 u80 80),(R Z5273 u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1714,Z6884,Z1714,Z1714⟩,(R u57 Z2940 57),(R Z4165 u84 84)⟩,⟨⟨Z971,Z5497,Z971,Z971⟩,⟨(R u7 Z1993 7),Z7060,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3321,Z4583⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),(R Z5024 u107 107),(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨(R u120 Z1224 120),(R (R Z5675 u100 100) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2320 u46 46),Z7508,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3596⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5157 u84 84) u107 107) u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1558,Z5841,Z1558,Z1558⟩,⟨(R Z2638 u52 52),(R Z7748 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3809⟩,⟨⟨(R u71 Z742 71),Z5298,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1764 u100 100) u102 102),Z6911,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,(R u121 Z2962 121),Z4315⟩,⟨⟨(R Z1073 u117 117),Z5545,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u38 Z2031 38),Z7101,(R u38 Z2031 38),(R u38 Z2031 38)⟩,Z3385,(R Z4644 u109 109)⟩⟩,⟨⟨⟨Z290,Z5049,Z290,Z290⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5700 u100 100),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2454,Z7551,Z2454,Z2454⟩,Z3656⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z5181 u84 84),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R u127 Z1597 127),Z6102,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2745,Z7823,Z2745,Z2745⟩,Z3863⟩,⟨⟨(R u65 Z845 65),Z5437,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1839 u52 52),Z6946,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u127 (R u121 Z3057 121) 127),(R Z4387 u107 107)⟩,⟨⟨Z1110,Z5572,Z1110,Z1110⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z7297 u28 28) u80 80),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3446,(R Z4906 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4960,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1148 7),(R (R Z5617 u107 107) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2193,Z7379,Z2193,Z2193⟩,Z3517⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5103 u84 84) u100 100),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1427,Z5781,Z1427,Z1427⟩,⟨(R u57 Z2512 57),Z7619,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3735⟩,⟨⟨(R Z651 u109 109),(R Z5248 u100 100),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1689 65),Z6371,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u127 Z2869 127),Z4099⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5477 u107 107) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1937 38),(R Z6998 u28 28),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4994 u100 100) u109 109),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1193,Z5645,Z1193,Z1193⟩,⟨Z2254,(R Z7462 u80 80),Z2254,Z2254⟩,Z3564⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5130 u84 84) u100 100) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1497 u125 125),(R (R Z5812 u107 107) u117 117),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7712,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3780⟩,⟨⟨Z703,(R Z5279 u107 107),Z703,Z703⟩,⟨(R u38 Z1724 38),Z6888,(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R u57 Z2944 57),Z4195⟩,⟨⟨Z1023,(R Z5509 u100 100),Z1023,Z1023⟩,⟨Z1998,Z7064,Z1998,Z1998⟩,Z3326,(R (R Z4607 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5030 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5681 u100 100) u109 109),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u126 Z2393 126),Z7517,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3614⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1580,Z5855,Z1580,Z1580⟩,⟨(R u116 Z2649 116),(R Z7753 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3833⟩,⟨⟨(R u71 Z749 71),Z5305,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1787,Z6924,Z1787,Z1787⟩,(R u126 (R u121 Z2996 121) 126),(R Z4324 u100 100)⟩,⟨⟨Z1077,(R Z5552 u107 107),Z1077,Z1077⟩,⟨(R Z2055 u56 56),Z7139,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3413,(R Z4660 u117 117)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R Z5061 u84 84) u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1358,(R Z5755 u107 107),Z1358,Z1358⟩,⟨Z2472,(R Z7578 u28 28),Z2472,Z2472⟩,Z3677⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z5212,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1614,Z6138,Z1614,Z1614⟩,(R u62 Z2781 62),Z3873⟩,⟨⟨(R u65 Z853 65),(R (R Z5446 u100 100) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z6953,Z1871,Z1871⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4408 u117 117)⟩,⟨⟨Z1121,(R Z5582 u117 117),Z1121,Z1121⟩,⟨Z2151,(R Z7302 u80 80),Z2151,Z2151⟩,Z3455,(R Z4914 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4925 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1127,(R Z5592 u100 100),Z1127,Z1127⟩,⟨Z2164,Z7326,Z2164,Z2164⟩,Z3471⟩,⟨⟨(R u7 Z317 7),(R Z5067 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1372,(R Z5762 u109 109),Z1372,Z1372⟩,⟨Z2481,(R Z7591 u28 28),Z2481,Z2481⟩,Z3707⟩,⟨⟨Z609,(R Z5218 u117 117),Z609,Z609⟩,⟨Z1634,(R Z6194 u28 28),Z1634,Z1634⟩,(R u126 (R u120 Z2813 120) 126),Z3878⟩,⟨⟨(R u26 Z866 26),(R Z5452 u100 100),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6966,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4439 u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4970 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1165 71),(R Z5626 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,(R Z7407 u80 80),Z2207,Z2207⟩,Z3525⟩,⟨⟨(R u7 Z342 7),(R Z5109 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1461,Z1461⟩,⟨(R u121 Z2541 121),Z7639,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3753⟩,⟨⟨Z663,(R Z5253 u100 100),Z663,Z663⟩,⟨(R u65 Z1700 65),(R Z6454 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 Z2914 120),(R Z4123 u84 84)⟩,⟨⟨Z938,(R Z5486 u109 109),Z938,Z938⟩,⟨Z1977,Z7022,Z1977,Z1977⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5013 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1206 u56 56),(R Z5666 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u76 Z2284 76),Z7495,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3572⟩,⟨⟨(R u65 Z431 65),(R (R Z5136 u84 84) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1536 126),(R (R Z5824 u109 109) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u116 Z2602 116),(R Z7734 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3789⟩,⟨⟨(R u7 Z713 7),(R Z5286 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,Z6893,Z1746,Z1746⟩,(R u121 Z2949 121),(R Z4223 u109 109)⟩,⟨⟨Z1046,(R (R Z5524 u100 100) u109 109),Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R Z7076 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3372,(R Z4625 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5037,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5688 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2405,(R Z7526 u28 28),Z2405,Z2405⟩,Z3619⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u127 Z1586 127),Z6034,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7763 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3841⟩,⟨⟨(R Z780 u12 12),Z5424,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z6932 u80 80),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,(R u57 Z3022 57),Z4347⟩,⟨⟨(R Z1097 u30 30),(R Z5560 u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2086 57),(R Z7196 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3425,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4932,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1135 7),(R Z5608 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,(R Z7356 u28 28),Z2180,Z2180⟩,Z3498⟩,⟨⟨(R u71 Z322 71),(R (R Z5090 u84 84) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1388,Z5769,Z1388,Z1388⟩,⟨(R Z2501 u128 128),(R Z7596 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3713⟩,⟨⟨Z621,Z5229,Z621,Z621⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6294 u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R (R Z2847 u56 56) u63 63),Z4063⟩,⟨⟨Z877,Z5468,Z877,Z877⟩,⟨(R u38 Z1925 38),Z6986,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z4456 u117 117)⟩⟩,⟨⟨⟨Z35,(R Z4983 u109 109),Z35,Z35⟩,⟨(R u71 Z1172 71),Z5632,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2243,(R Z7428 u80 80),Z2243,Z2243⟩,Z3531⟩,⟨⟨(R u71 Z363 71),(R Z5117 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1472 u30 30),(R (R Z5798 u107 107) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2556 u117 117),Z7673,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3759⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5269 u109 109),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1706,(R Z6543 u28 28),Z1706,Z1706⟩,(R (R u120 Z2928 120) u128 128),(R Z4151 u84 84)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5492,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1987 7),Z7047,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3317,Z4567⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5017 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1217 120),(R (R (R Z5672 u100 100) u107 107) u109 109),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2316 u46 46),Z7505,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3591⟩,⟨⟨(R u26 Z450 26),(R Z5151 u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1547 u90 90),(R (R Z5833 u109 109) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2634 u52 52),(R Z7742 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3805⟩,⟨⟨(R u7 Z720 7),Z5292,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6897,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u121 Z2956 121),(R Z4240 u117 117)⟩,⟨⟨Z1054,(R (R Z5528 u100 100) u117 117),Z1054,Z1054⟩,⟨(R u71 Z2022 71),Z7090,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3378,(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5043 u117 117),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1282 u90 90),(R (R Z5694 u100 100) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u127 Z2435 127),Z7542,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3647⟩,⟨⟨(R u76 Z522 76),(R Z5176 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u127 Z1592 127),(R Z6062 u28 28),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2741,Z7818,Z2741,Z2741⟩,Z3860⟩,⟨⟨(R u1 Z823 1),(R Z5431 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,(R Z6940 u80 80),Z1820,Z1820⟩,(R u127 (R u121 Z3045 121) 127),Z4371⟩,⟨⟨(R Z1102 u30 30),Z5566,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2095 57),Z7242,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3441,(R Z4715 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4956,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1143 7),Z5612,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,Z7364,Z2187,Z2187⟩,Z3509⟩,⟨⟨(R u71 Z330 71),(R Z5097 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1392,(R Z5775 u117 117),Z1392,Z1392⟩,⟨(R (R Z2506 u80 80) u128 128),Z7608,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3719⟩,⟨⟨(R Z647 u109 109),(R Z5238 u107 107),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1663 1),(R Z6362 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u127 (R u120 Z2859 120) 127),(R Z4087 u107 107)⟩,⟨⟨Z897,(R Z5474 u107 107),Z897,Z897⟩,⟨(R u38 Z1931 38),(R Z6995 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u126 Z3207 126),(R Z4487 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4989,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1182,(R Z5639 u117 117),Z1182,Z1182⟩,⟨Z2248,(R (R Z7449 u28 28) u80 80),Z2248,Z2248⟩,Z3546⟩,⟨⟨(R u71 Z370 71),(R Z5125 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1490,(R Z5805 u107 107),Z1490,Z1490⟩,⟨Z2579,(R Z7691 u28 28),Z2579,Z2579⟩,Z3775⟩,⟨⟨(R Z700 u80 80),Z5275,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u38 Z1717 38),Z6885,(R u38 Z1717 38),(R u38 Z1717 38)⟩,(R u57 Z2941 57),(R Z4167 u84 84)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5499 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z7061,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3323,(R (R Z4591 u107 107) u109 109)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R Z5025 u107 107) u117 117),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100)⟩,⟨(R u120 Z1228 120),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2321,(R Z7512 u28 28),Z2321,Z2321⟩,Z3606⟩,⟨⟨(R u76 Z467 76),(R (R Z5158 u84 84) u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1559,(R Z5843 u117 117),Z1559,Z1559⟩,⟨(R u116 Z2643 116),(R Z7749 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3823⟩,⟨⟨(R u71 Z745 71),(R Z5299 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,Z6918,Z1773,Z1773⟩,(R u121 Z2963 121),Z4319⟩,⟨⟨(R Z1074 u117 117),Z5546,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u38 Z2032 38),Z7112,(R u38 Z2032 38),(R u38 Z2032 38)⟩,Z3386,Z4649⟩⟩,⟨⟨⟨Z294,(R Z5052 u117 117),Z294,Z294⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5703 u100 100) u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2459,Z7557,Z2459,Z2459⟩,Z3658⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z5185 u84 84),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R u127 Z1598 127),Z6114,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2772,Z3864⟩,⟨⟨(R u65 Z847 65),Z5441,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1842 u4 4) u52 52),Z6947,(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,(R u121 Z3059 121),(R Z4391 u109 109)⟩,⟨⟨Z1112,(R Z5573 u117 117),Z1112,Z1112⟩,⟨Z2136,(R Z7299 u80 80),Z2136,Z2136⟩,Z3447,(R Z4908 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4961,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1149 7),(R Z5618 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z7383,Z2194,Z2194⟩,Z3519⟩,⟨⟨Z334,(R Z5105 u84 84),Z334,Z334⟩,⟨(R u76 Z1430 76),(R Z5784 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2518 57),Z7620,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737⟩,⟨⟨Z652,(R (R Z5249 u100 100) u107 107),Z652,Z652⟩,⟨(R u65 Z1692 65),Z6382,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 (R u116 Z2905 116) 120),(R Z4107 u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5479 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R u38 Z1945 38) u46 46),Z7003,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,(R u127 Z3254 127),(R Z4496 u100 100)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4996 u100 100),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1194,(R Z5648 u117 117),Z1194,Z1194⟩,⟨Z2256,(R Z7463 u80 80),Z2256,Z2256⟩,Z3566⟩,⟨⟨(R u1 Z398 1),(R (R Z5131 u84 84) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1498 u125 125),(R Z5817 u109 109),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2585 u58 58),Z7714,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3782⟩,⟨⟨(R Z704 u80 80),(R Z5280 u107 107),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u38 Z1725 38),Z6889,(R u38 Z1725 38),(R u38 Z1725 38)⟩,(R u57 Z2945 57),Z4199⟩,⟨⟨Z1024,Z5511,Z1024,Z1024⟩,⟨(R u71 Z2007 71),(R Z7068 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3327,(R (R Z4608 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5031 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5682 u100 100) u109 109),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2396 u102 102) u109 109),Z7518,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,Z3615⟩,⟨⟨(R u76 Z479 76),(R (R Z5163 u84 84) u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1581,(R Z5858 u117 117),Z1581,Z1581⟩,⟨Z2665,(R Z7754 u28 28),Z2665,Z2665⟩,Z3835⟩,⟨⟨(R u71 Z751 71),(R Z5308 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,Z6925,Z1788,Z1788⟩,(R u126 (R u121 Z2997 121) 126),Z4331⟩,⟨⟨Z1079,(R Z5553 u107 107),Z1079,Z1079⟩,⟨(R u120 Z2064 120),Z7146,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3415,Z4667⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5063 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1361,(R Z5756 u107 107),Z1361,Z1361⟩,⟨(R (R Z2475 u46 46) u64 64),Z7582,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3684⟩,⟨⟨(R u76 Z588 76),(R Z5213 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6150,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u62 (R u38 Z2789 38) 62),Z3874⟩,⟨⟨(R u65 Z854 65),(R Z5447 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1873 38),Z6954,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4415⟩,⟨⟨Z1123,(R Z5588 u100 100),Z1123,Z1123⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7303 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3456,(R Z4915 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4927,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1128,(R Z5593 u100 100),Z1128,Z1128⟩,⟨Z2167,(R Z7333 u28 28),Z2167,Z2167⟩,Z3472⟩,⟨⟨(R u71 Z318 71),(R Z5068 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1373,(R (R Z5764 u109 109) u117 117),Z1373,Z1373⟩,⟨Z2482,(R Z7592 u28 28),Z2482,Z2482⟩,Z3708⟩,⟨⟨Z615,Z5220,Z615,Z615⟩,⟨Z1637,Z6214,Z1637,Z1637⟩,(R u126 Z2816 126),Z3879⟩,⟨⟨(R u26 Z869 26),(R Z5464 u107 107),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z6972 u28 28),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,(R u62 (R u57 Z3130 57) 62),Z4443⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4975 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1167 71),(R Z5627 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,(R (R Z7413 u28 28) u80 80),Z2210,Z2210⟩,Z3527⟩,⟨⟨(R u7 Z343 7),(R (R Z5111 u84 84) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1464,(R (R Z5794 u107 107) u109 109),Z1464,Z1464⟩,⟨(R u121 Z2542 121),(R Z7645 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5254 u100 100) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z6538 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u120 (R u116 Z2916 116) 120),(R Z4131 u84 84)⟩,⟨⟨Z940,Z5488,Z940,Z940⟩,⟨(R u7 Z1981 7),Z7023,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5014,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1207 u56 56),(R Z5667 u100 100),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u76 Z2287 76),Z7496,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3574⟩,⟨⟨Z436,(R (R Z5148 u84 84) u107 107),Z436,Z436⟩,⟨(R u126 Z1541 126),(R Z5826 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2611,(R Z7735 u28 28),Z2611,Z2611⟩,Z3792⟩,⟨⟨(R u7 Z714 7),(R Z5287 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,Z6894,Z1758,Z1758⟩,(R u121 Z2951 121),Z4227⟩,⟨⟨Z1047,(R Z5525 u100 100),Z1047,Z1047⟩,⟨(R u71 Z2018 71),(R Z7077 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3373,(R Z4627 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5038 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5689 u100 100) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2406,Z7533,Z2406,Z2406⟩,Z3620⟩,⟨⟨(R Z515 u12 12),(R (R Z5170 u84 84) u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u127 Z1588 127),(R Z6043 u80 80),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z7765 u28 28),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3854⟩,⟨⟨Z811,Z5425,Z811,Z811⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R Z6936 u28 28) u80 80),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,(R u57 Z3032 57),(R Z4356 u117 117)⟩,⟨⟨(R Z1098 u30 30),(R Z5561 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2089 57),(R Z7217 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3427,(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4933 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1137 7),(R Z5609 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,(R Z7357 u28 28),Z2183,Z2183⟩,Z3501⟩,⟨⟨(R u71 Z324 71),(R (R Z5094 u84 84) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1389,(R Z5770 u117 117),Z1389,Z1389⟩,⟨(R (R Z2503 u80 80) u128 128),Z7599,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3715⟩,⟨⟨Z628,(R Z5231 u117 117),Z628,Z628⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z6310 u28 28) u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R Z2848 u56 56),Z4067⟩,⟨⟨(R u26 Z879 26),(R Z5469 u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u38 Z1927 38),Z6988,(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u126 Z3204 126),(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4984,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1174 71),(R Z5634 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2244,(R Z7438 u80 80),Z2244,Z2244⟩,Z3533⟩,⟨⟨(R u71 Z364 71),(R Z5120 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1484,(R Z5800 u107 107),Z1484,Z1484⟩,⟨Z2560,Z7674,Z2560,Z2560⟩,Z3760⟩,⟨⟨Z686,Z5270,Z686,Z686⟩,⟨Z1712,(R Z6550 u28 28),Z1712,Z1712⟩,(R u57 Z2938 57),(R (R Z4160 u84 84) u109 109)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5494,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1990 7),Z7054,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3318,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5021 u107 107) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1222,(R (R Z5673 u100 100) u107 107),Z1222,Z1222⟩,⟨(R Z2318 u46 46),Z7506,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3593⟩,⟨⟨(R u26 Z459 26),(R (R Z5153 u84 84) u117 117),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1553,Z5838,Z1553,Z1553⟩,⟨(R Z2635 u52 52),(R Z7743 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3806⟩,⟨⟨(R u7 Z722 7),(R Z5294 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1762 u100 100),Z6898,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2957 121),Z4247⟩,⟨⟨Z1070,(R Z5530 u100 100),Z1070,Z1070⟩,⟨(R u71 Z2023 71),Z7091,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3382,(R Z4641 u109 109)⟩⟩,⟨⟨⟨Z268,Z5045,Z268,Z268⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5696 u100 100),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2437 127),Z7547,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3649⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z5178 u84 84),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u127 Z1594 127),Z6082,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2743,Z7819,Z2743,Z2743⟩,Z3861⟩,⟨⟨(R u65 Z840 65),Z5433,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1823,(R Z6941 u80 80),Z1823,Z1823⟩,(R u121 Z3048 121),(R Z4375 u100 100)⟩,⟨⟨Z1103,Z5567,Z1103,Z1103⟩,⟨(R u121 Z2117 121),(R Z7251 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3443,(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4957 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1145 7),(R Z5613 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2188,Z7366,Z2188,Z2188⟩,Z3512⟩,⟨⟨(R u71 Z331 71),(R (R Z5098 u84 84) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1393,Z5777,Z1393,Z1393⟩,⟨Z2507,Z7613,Z2507,Z2507⟩,Z3722⟩,⟨⟨(R Z649 u109 109),Z5241,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u1 Z1672 1),(R Z6363 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u127 (R u120 Z2860 120) 127),(R Z4091 u109 109)⟩,⟨⟨Z909,(R Z5475 u107 107),Z909,Z909⟩,⟨(R u38 Z1934 38),(R Z6996 u28 28),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u126 Z3208 126),(R Z4489 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4992 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1183,Z5641,Z1183,Z1183⟩,⟨Z2250,(R (R Z7450 u28 28) u80 80),Z2250,Z2250⟩,Z3550⟩,⟨⟨Z387,(R (R Z5128 u84 84) u100 100),Z387,Z387⟩,⟨(R Z1495 u125 125),(R (R Z5807 u107 107) u117 117),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z7693 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3776⟩,⟨⟨(R Z701 u80 80),(R (R Z5277 u107 107) u109 109),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u38 Z1718 38),(R Z6886 u80 80),(R u38 Z1718 38),(R u38 Z1718 38)⟩,(R u57 Z2942 57),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),Z5501,(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z7062,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3324,(R Z4595 u107 107)⟩⟩,⟨⟨⟨Z194,(R Z5027 u107 107),Z194,Z194⟩,⟨(R Z1229 u84 84),(R (R Z5678 u100 100) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2386 126),Z7514,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3608⟩,⟨⟨(R u76 Z470 76),(R (R Z5159 u84 84) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1574,Z5845,Z1574,Z1574⟩,⟨(R u116 Z2645 116),(R Z7750 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3825⟩,⟨⟨(R u71 Z746 71),Z5301,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1776,Z6920,Z1776,Z1776⟩,(R (R u121 Z2964 121) u125 125),(R Z4321 u100 100)⟩,⟨⟨(R Z1075 u117 117),(R Z5547 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u38 Z2041 38),Z7122,(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3388,Z4651⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z5058 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1341,(R (R Z5753 u107 107) u109 109),Z1341,Z1341⟩,⟨Z2461,(R Z7568 u28 28),Z2461,Z2461⟩,Z3672⟩,⟨⟨(R u76 Z582 76),(R (R Z5188 u84 84) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1600,Z6118,Z1600,Z1600⟩,(R u62 Z2777 62),Z3866⟩,⟨⟨(R u65 Z849 65),(R Z5444 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1843 u4 4) u52 52),(R Z6949 u28 28),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,Z3071,Z4399⟩,⟨⟨Z1114,Z5575,Z1114,Z1114⟩,⟨Z2140,(R Z7300 u80 80),Z2140,Z2140⟩,Z3451,(R (R Z4909 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4962 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1158 71),(R Z5619 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,Z7385,Z2196,Z2196⟩,Z3521⟩,⟨⟨(R u7 Z336 7),(R (R Z5106 u84 84) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u76 Z1439 76),(R (R Z5789 u107 107) u109 109),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2521 57),Z7623,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3738⟩,⟨⟨Z653,(R (R Z5250 u100 100) u109 109),Z653,Z653⟩,⟨(R u65 Z1694 65),Z6386,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u120 Z2907 120),(R Z4108 u117 117)⟩,⟨⟨(R Z915 u90 90),(R Z5481 u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R u38 Z1948 38) u46 46),Z7010,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,(R u127 Z3255 127),(R (R Z4500 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4997 u100 100),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1196,(R (R Z5663 u100 100) u107 107),Z1196,Z1196⟩,⟨Z2259,(R Z7474 u80 80),Z2259,Z2259⟩,Z3568⟩,⟨⟨(R u65 Z418 65),(R (R Z5132 u84 84) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1499 u125 125),(R (R Z5819 u109 109) u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2586 u52 52) u58 58),Z7718,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3783⟩,⟨⟨Z705,(R (R Z5281 u107 107) u117 117),Z705,Z705⟩,⟨Z1726,Z6890,Z1726,Z1726⟩,(R u57 Z2946 57),Z4203⟩,⟨⟨Z1025,Z5519,Z1025,Z1025⟩,⟨(R u71 Z2010 71),(R (R Z7072 u28 28) u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3333,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5032 u109 109) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5683 u100 100) u109 109) u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2401,(R Z7523 u28 28),Z2401,Z2401⟩,Z3616⟩,⟨⟨(R u76 Z481 76),(R (R Z5165 u84 84) u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1582,(R Z5864 u117 117),Z1582,Z1582⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7755 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3837⟩,⟨⟨Z768,(R Z5419 u100 100),Z768,Z768⟩,⟨Z1791,Z6926,Z1791,Z1791⟩,Z3018,(R Z4339 u109 109)⟩,⟨⟨Z1082,(R Z5554 u107 107),Z1082,Z1082⟩,⟨(R u120 Z2076 120),Z7147,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3417,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5064 u84 84) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1363 u28 28),(R (R Z5757 u107 107) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7588 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3689⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R Z5214 u109 109),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6154,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u62 Z2790 62),Z3875⟩,⟨⟨(R u65 Z856 65),(R Z5448 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1874 38),Z6955,(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4416⟩,⟨⟨Z1124,(R (R Z5589 u100 100) u107 107),Z1124,Z1124⟩,⟨(R (R Z2159 u46 46) u58 58),Z7312,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3458,(R (R Z4917 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4928 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1129,(R (R Z5594 u100 100) u117 117),Z1129,Z1129⟩,⟨Z2171,Z7337,Z2171,Z2171⟩,Z3473⟩,⟨⟨(R u71 Z320 71),(R (R Z5069 u84 84) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1375,(R Z5766 u109 109),Z1375,Z1375⟩,⟨Z2485,(R Z7593 u28 28),Z2485,Z2485⟩,Z3710⟩,⟨⟨Z618,(R Z5223 u100 100),Z618,Z618⟩,⟨(R Z1654 u128 128),Z6218,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2825,Z3881⟩,⟨⟨(R u26 Z873 26),Z5466,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6976,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,(R u62 (R u57 Z3131 57) 62),Z4447⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4977,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1169 71),(R (R Z5628 u109 109) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2213,(R Z7417 u80 80),Z2213,Z2213⟩,Z3528⟩,⟨⟨(R u7 Z344 7),(R Z5113 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1469 u30 30),(R Z5796 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2547 121),(R Z7646 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3757⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5256 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z6539 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 (R u116 Z2917 116) 120),(R Z4139 u84 84)⟩,⟨⟨Z943,Z5489,Z943,Z943⟩,⟨(R u7 Z1984 7),Z7024,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4559 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5015,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1210,(R (R Z5668 u100 100) u117 117),Z1210,Z1210⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7502 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3579⟩,⟨⟨Z440,(R (R Z5149 u84 84) u109 109),Z440,Z440⟩,⟨(R u126 Z1542 126),(R (R Z5828 u109 109) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2613,(R Z7737 u28 28),Z2613,Z2613⟩,Z3801⟩,⟨⟨(R u7 Z716 7),(R (R Z5288 u109 109) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6895,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u121 Z2953 121),Z4229⟩,⟨⟨Z1049,(R Z5526 u100 100),Z1049,Z1049⟩,⟨(R u71 Z2019 71),(R Z7078 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3375,(R Z4631 u109 109)⟩⟩,⟨⟨⟨Z247,Z5040,Z247,Z247⟩,⟨(R u121 Z1279 121),(R Z5691 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2412,Z7539,Z2412,Z2412⟩,Z3627⟩,⟨⟨(R Z518 u12 12),(R Z5172 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u127 Z1589 127),Z6046,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2735,Z7797,Z2735,Z2735⟩,Z3858⟩,⟨⟨(R u1 Z814 1),(R Z5427 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z6938 u80 80),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u57 Z3033 57),Z4363⟩,⟨⟨(R Z1100 u30 30),(R (R Z5562 u109 109) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2091 57),Z7221,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3428,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4935,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1139 7),Z5610,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2185,(R Z7359 u28 28),Z2185,Z2185⟩,Z3503⟩,⟨⟨(R u71 Z325 71),(R Z5095 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1390,Z5772,Z1390,Z1390⟩,⟨(R (R Z2504 u80 80) u128 128),Z7605,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3716⟩,⟨⟨Z631,Z5233,Z631,Z631⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6334 u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R (R Z2849 u56 56) u63 63),Z4071⟩,⟨⟨(R u26 Z881 26),Z5471,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u38 Z1928 38),(R Z6993 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u126 Z3205 126),(R (R Z4483 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4985,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1175 71),Z5636,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2245,(R (R Z7446 u28 28) u80 80),Z2245,Z2245⟩,Z3534⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z5121 u84 84),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1485,(R Z5802 u107 107),Z1485,Z1485⟩,⟨Z2567,Z7675,Z2567,Z2567⟩,Z3762⟩,⟨⟨Z687,Z5271,Z687,Z687⟩,⟨(R u38 Z1713 38),(R Z6554 u28 28),(R u38 Z1713 38),(R u38 Z1713 38)⟩,(R u57 Z2939 57),(R Z4163 u84 84)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5495 u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1992 7),(R Z7058 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3319,Z4581⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5023 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1223 120),(R (R Z5674 u100 100) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2319 u46 46),Z7507,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3595⟩,⟨⟨(R u26 Z460 26),(R Z5155 u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1554,(R Z5839 u117 117),Z1554,Z1554⟩,⟨(R Z2637 u52 52),(R Z7744 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3808⟩,⟨⟨(R u7 Z723 7),Z5296,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1763 u102 102),Z6900,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2961 121),Z4248⟩,⟨⟨(R Z1072 u117 117),Z5544,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2030,(R Z7097 u28 28),Z2030,Z2030⟩,Z3384,(R Z4643 u109 109)⟩⟩,⟨⟨⟨Z287,(R Z5047 u117 117),Z287,Z287⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5698 u100 100) u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2449 u107 107) u109 109),Z7548,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3653⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R (R Z5179 u84 84) u117 117),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R u127 Z1595 127),Z6086,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2744,Z7822,Z2744,Z2744⟩,Z3862⟩,⟨⟨(R u65 Z843 65),(R Z5435 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1829,(R Z6942 u80 80),Z1829,Z1829⟩,(R u127 (R u121 Z3055 121) 127),Z4383⟩,⟨⟨Z1105,Z5570,Z1105,Z1105⟩,⟨(R u121 Z2119 121),(R Z7293 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3445,(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4959,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1146 7),Z5615,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2191,Z7372,Z2191,Z2191⟩,Z3515⟩,⟨⟨(R u71 Z332 71),(R Z5100 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u76 Z1426 76),(R Z5779 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u57 Z2509 57),Z7614,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3733⟩,⟨⟨(R Z650 u109 109),(R Z5243 u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1680,Z6370,Z1680,Z1680⟩,(R u127 Z2868 127),Z4095⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5476 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1936 38),(R Z6997 u28 28),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u126 Z3209 126),(R Z4491 u100 100)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4993 u100 100) u107 107),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1184,(R Z5643 u117 117),Z1184,Z1184⟩,⟨Z2253,(R Z7455 u80 80),Z2253,Z2253⟩,Z3563⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1496 u125 125),(R Z5809 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2582 u52 52) u58 58),Z7699,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3778⟩,⟨⟨(R Z702 u80 80),(R Z5278 u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u38 Z1723 38),Z6887,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u57 Z2943 57),(R Z4183 u84 84)⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R Z5504 u117 117),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R u7 Z1997 7),Z7063,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3325,(R Z4604 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5029 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R (R Z5680 u100 100) u109 109),Z1235,Z1235⟩,⟨(R u126 Z2390 126),Z7515,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3613⟩,⟨⟨Z473,(R (R Z5160 u84 84) u107 107),Z473,Z473⟩,⟨(R Z1577 u63 63),(R Z5848 u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u116 Z2646 116),(R Z7751 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3830⟩,⟨⟨(R u71 Z748 71),(R Z5303 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1777,(R Z6922 u28 28),Z1777,Z1777⟩,(R u126 (R u121 Z2992 121) 126),(R Z4323 u100 100)⟩,⟨⟨Z1076,Z5549,Z1076,Z1076⟩,⟨(R u38 Z2045 38),(R Z7131 u28 28),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3390,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z5060 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1355,(R Z5754 u107 107),Z1355,Z1355⟩,⟨Z2463,Z7572,Z2463,Z2463⟩,Z3675⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z5210 u100 100),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1606,(R Z6130 u28 28),Z1606,Z1606⟩,(R u62 (R u38 Z2780 38) 62),Z3868⟩,⟨⟨(R u65 Z851 65),(R (R Z5445 u100 100) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1844 u4 4) u52 52),Z6951,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4407 u117 117)⟩,⟨⟨Z1119,Z5579,Z1119,Z1119⟩,⟨Z2145,(R Z7301 u80 80),Z2145,Z2145⟩,Z3454,(R (R Z4912 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4964,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1161 71),(R (R Z5621 u107 107) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,Z7387,Z2198,Z2198⟩,Z3522⟩,⟨⟨(R u7 Z337 7),(R (R Z5107 u84 84) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5790 u107 107) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2524 57),(R Z7633 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3739⟩,⟨⟨Z654,(R Z5251 u100 100),Z654,Z654⟩,⟨(R u65 Z1695 65),(R Z6410 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 (R u116 Z2910 116) 120),Z4115⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5482 u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R u38 Z1949 38) u46 46),Z7016,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,(R u127 Z3257 127),(R Z4505 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4998 u100 100) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1199,(R (R Z5664 u100 100) u109 109),Z1199,Z1199⟩,⟨Z2280,(R Z7479 u80 80),Z2280,Z2280⟩,Z3569⟩,⟨⟨(R u65 Z424 65),(R (R Z5133 u84 84) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1530 126),(R Z5821 u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u116 Z2589 116),Z7720,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3784⟩,⟨⟨(R u7 Z707 7),(R Z5283 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u38 Z1729 38),(R Z6891 u28 28),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u57 Z2947 57),Z4215⟩,⟨⟨Z1028,(R Z5522 u100 100),Z1028,Z1028⟩,⟨(R u71 Z2012 71),(R Z7074 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3339,(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5034 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5685 u100 100) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2402,(R Z7524 u28 28),Z2402,Z2402⟩,Z3617⟩,⟨⟨Z484,(R (R Z5166 u84 84) u109 109),Z484,Z484⟩,⟨(R u127 Z1583 127),(R Z5895 u80 80),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u116 Z2694 116),(R Z7758 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3839⟩,⟨⟨Z774,(R Z5422 u107 107),Z774,Z774⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),Z6927,(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,(R u57 Z3020 57),(R Z4340 u109 109)⟩,⟨⟨Z1086,(R (R Z5555 u107 107) u117 117),Z1086,Z1086⟩,⟨(R (R Z2078 u100 100) u102 102),Z7158,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3422,(R Z4680 u117 117)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5065 u84 84) u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1364 u28 28),(R Z5759 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7589 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3691⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5215,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6178,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u62 (R u38 Z2792 38) 62),Z3876⟩,⟨⟨Z859,(R Z5449 u100 100),Z859,Z859⟩,⟨(R u38 Z1876 38),(R Z6961 u28 28),(R u38 Z1876 38),(R u38 Z1876 38)⟩,(R u116 Z3117 116),Z4431⟩,⟨⟨Z1125,(R (R Z5590 u100 100) u109 109),Z1125,Z1125⟩,⟨(R (R Z2161 u46 46) u58 58),Z7314,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3469,(R Z4919 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26263 ok26263)
