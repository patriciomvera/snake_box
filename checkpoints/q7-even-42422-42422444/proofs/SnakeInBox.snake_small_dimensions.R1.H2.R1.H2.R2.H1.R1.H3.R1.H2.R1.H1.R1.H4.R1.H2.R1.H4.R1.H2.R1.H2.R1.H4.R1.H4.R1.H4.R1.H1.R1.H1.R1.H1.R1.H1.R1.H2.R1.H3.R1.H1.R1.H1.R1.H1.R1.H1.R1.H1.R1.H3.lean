import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s26322 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 774704903586414620) (lf 286725) (lf 286725)) (node (lf 11068532859376786243596) (lf 918834385313693750) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14564352149) (lf 127556636950536) (lf 14564352149) (lf 14564352149)) (node (lf 3490073) (lf 7969885243834116915238) (lf 3490073) (lf 3490073))) (node (node (lf 112711552835717) (lf 94563771711528) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957911) (lf 8486511190180933402696) (lf 101717107957911) (lf 101717107957911)) (node (lf 12986944728738600517664) (lf 6051225691885624573972) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260747) (lf 999907975236206660) (lf 3260747) (lf 3260747))) (node (node (lf 5972877321) (lf 126450951569448) (lf 5972877321) (lf 5972877321)) (node (lf 6644359235) (lf 15033253984) (lf 6644359235) (lf 6644359235)) (node (lf 61030076604459) (lf 909828289865531414) (lf 61030076604459) (lf 61030076604459)) (lf 3441021)) (node (node (lf 11208532131) (lf 864791188308672564) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 999881586956746760) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130743) (lf 130854232637472) (lf 16712130743) (lf 16712130743)) (lf 1035933476472012864))) (node (node (node (lf 1597579) (lf 819740899860201500) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486540) (lf 8486511180285328752694) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510288983) (lf 675616914483101708) (lf 6510288983) (lf 6510288983)) (node (lf 3408169) (lf 909828291610361904) (lf 3408169) (lf 3408169))) (node (node (lf 1695903) (lf 136347495333928) (lf 1695903) (lf 1695903)) (node (lf 136902151184567) (lf 112157300310092) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913024067) (lf 101165002424340) (lf 6913024067) (lf 6913024067)) (node (lf 3539291) (lf 8781623065464292442182) (lf 3539291) (lf 3539291))) (node (node (lf 711654513434574986) (lf 7527091331768779194412) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 47833655337027) (lf 118755510911008) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906676941) (lf 7969903249436533407766) (lf 15906676941) (lf 15906676941)) (lf 100064618266664)) (node (node (lf 55528894308389) (lf 918844280247222324) (lf 55528894308389) (lf 55528894308389)) (node (lf 114362968260748) (lf 114354578259976) (lf 114362968260748) (lf 114362968260748)) (node (lf 136904835801273) (lf 999917870841004064) (lf 136904835801273) (lf 136904835801273)) (lf 13690830855))) (node (node (node (lf 11074117765) (lf 900805694495195164) (lf 11074117765) (lf 11074117765)) (node (lf 4362477609) (lf 112163071557696) (lf 4362477609) (lf 4362477609)) (node (lf 52232909840411) (lf 7674584201973245181964) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 8191327243009885143088) (lf 3391797) (lf 3391797))) (node (node (lf 1812111379) (lf 1026926274868150312) (lf 1812111379) (lf 1812111379)) (node (lf 1581245) (lf 7114276950) (lf 1581245) (lf 1581245)) (node (lf 127558718603428) (lf 792716001010778134) (lf 127558718603428) (lf 127558718603428)) (node (lf 3457383) (lf 1071984269159415896) (lf 3457383) (lf 3457383))) (node (node (lf 103364630364308) (lf 900814489514475564) (lf 103364630364308) (lf 103364630364308)) (node (lf 44535120453701) (lf 76967961526280) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449747505) (lf 891813891624452122) (lf 7449747505) (lf 7449747505)) (lf 1105960)) (node (node (lf 88858040197222780681601030) (lf 6040502324) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966989007) (lf 999890383049900040) (lf 14966989007) (lf 14966989007)) (node (lf 17249018081) (lf 101166076166180) (lf 17249018081) (lf 17249018081)) (lf 1106010))) (node (node (node (lf 106507) (lf 1116978477548650524) (lf 106507) (lf 106507)) (node (lf 12282388643) (lf 918844280918343752) (lf 12282388643) (lf 12282388643)) (node (lf 15034212558) (lf 127555697999884) (lf 15034212558) (lf 15034212558)) (node (lf 3547567) (lf 127556637884486) (lf 3547567) (lf 3547567))) (node (node (lf 10537312403) (lf 136347495612456) (lf 10537312403) (lf 10537312403)) (node (lf 175926223028256) (lf 1026943867054456922) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805189808295) (lf 828753600967917590) (lf 135805189808295) (lf 135805189808295)) (lf 3391859)) (node (node (lf 14966579351) (lf 1008900880974168108) (lf 14966579351) (lf 14966579351)) (node (lf 127557309112518) (lf 891794094777597960) (lf 127557309112518) (lf 127557309112518)) (node (lf 2023603) (lf 972868784883023904) (lf 2023603) (lf 2023603)) (lf 9060401204)) (node (node (lf 1333091880732491784) (lf 125351439925300) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 123709085573321) (lf 111063023042568) (lf 123709085573321) (lf 123709085573321)) (node (lf 3326217) (lf 7305703377987562766374) (lf 3326217) (lf 3326217)) (lf 16643981323)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94568469331996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 9150503894947532996662) (lf 95119232770189) (lf 95119232770189)) (node (lf 1720468) (lf 972891874627551240) (lf 1720468) (lf 1720468)) (node (lf 3277083) (lf 1044953871946547238) (lf 3277083) (lf 3277083))) (node (node (lf 7527046280383705464964) (lf 1035922479140667432) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802102669463) (lf 125357748158536) (lf 135802102669463) (lf 135802102669463)) (node (lf 141302345441489) (lf 101165002129428) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211601) (lf 999913472794427460) (lf 3211601) (lf 3211601))) (node (node (lf 5972959241) (lf 819749693805723692) (lf 5972959241) (lf 5972959241)) (node (lf 15235342531) (lf 1117018059967381604) (lf 15235342531) (lf 15235342531)) (node (lf 109412288167125515646877738) (lf 127555698081814) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3383707)) (node (node (lf 11476983971) (lf 1026920777309929524) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140421) (lf 101165404733448) (lf 51132727140421) (lf 51132727140421)) (node (lf 1693419988264583256) (lf 122052099473440) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 109957203165195))) (node (node (node (lf 7158066364012550996100) (lf 100066027552796) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719399) (lf 1026920777712959542) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769417) (lf 6051225687487578062860) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195179) (lf 127555698294832) (lf 3195179) (lf 3195179))) (node (node (lf 3288473613) (lf 918834384642424872) (lf 3288473613) (lf 3288473613)) (node (lf 16644513974) (lf 1008918473831350348) (lf 16644513974) (lf 16644513974)) (node (lf 15369789603) (lf 936830091722784788) (lf 15369789603) (lf 15369789603)) (node (lf 3440993) (lf 1044949476315889738) (lf 3440993) (lf 3440993))) (node (node (lf 15944730714125) (lf 819749697295401004) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687948871) (lf 101166881923120) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 8191327228716233981974) (lf 1957999) (lf 1957999)) (lf 112159246352424)) (node (node (lf 125905692565667) (lf 1026930672914726964) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 130849265942536) (lf 1695823) (lf 1695823)) (node (lf 1121531562716496056) (lf 7305658340891777351716) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 6040502283))) (node (node (node (lf 73735) (lf 8265060165114212745244) (lf 73735) (lf 73735)) (node (lf 105564995944592) (lf 1008911876090445888) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584825608357357895706) (lf 8191102043237306908684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3359031) (lf 127556101013566) (lf 3359031) (lf 3359031))) (node (node (lf 10403094675) (lf 13422362664) (lf 10403094675) (lf 10403094675)) (node (lf 12953559197) (lf 1035951066443415638) (lf 12953559197) (lf 12953559197)) (node (lf 61029808136231) (lf 936831191234117654) (lf 61029808136231) (lf 61029808136231)) (lf 3457387)) (node (node (lf 2214846491) (lf 918828888023990316) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453641) (lf 909804095508938760) (lf 44535120453641) (lf 44535120453641)) (node (lf 202317387923504) (lf 1044949473094664218) (lf 202317387923504) (lf 202317387923504)) (lf 900814492534374444)) (node (node (lf 100066766635142) (lf 7114244148) (lf 100066766635142) (lf 100066766635142)) (node (lf 16040714443) (lf 909820588183601160) (lf 16040714443) (lf 16040714443)) (node (lf 3162371) (lf 127555698196516) (lf 3162371) (lf 3162371)) (lf 123152416636939))) (node (node (node (lf 1155211) (lf 1008892085552283676) (lf 1155211) (lf 1155211)) (node (lf 1387172460461703204) (lf 8486421118188385828936) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123160269275294) (lf 8191246158425383026700) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227973) (lf 127556906319946) (lf 3227973) (lf 3227973))) (node (node (lf 5838921751) (lf 126450683035688) (lf 5838921751) (lf 5838921751)) (node (lf 141300197744825) (lf 15301640282) (lf 141300197744825) (lf 141300197744825)) (node (lf 9076843046387410583718) (lf 8191102048734865047574) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375481)) (node (node (lf 4362346525) (lf 8412724198492798189612) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 127553281097736) (lf 1663051) (lf 1663051)) (node (lf 135255098540210) (lf 999892582073188384) (lf 135255098540210) (lf 135255098540210)) (lf 425995)) (node (node (lf 90068884478223274941366282) (lf 868404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085524113) (lf 15570763784) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260685) (lf 101166210383910) (lf 3260685) (lf 3260685)) (lf 864776894657396764)))) (node (node (node (node (lf 1335429) (lf 85767678754844) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 1026920777310191670) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106488855) (lf 127557845057544) (lf 48934106488855) (lf 48934106488855)) (node (lf 3440925) (lf 972878685991010346) (lf 3440925) (lf 3440925))) (node (node (lf 1187979) (lf 105557411659816) (lf 1187979) (lf 1187979)) (node (lf 135802505322663) (lf 136352864600136) (lf 135802505322663) (lf 135802505322663)) (node (lf 140752589668560) (lf 972858889278324756) (lf 140752589668560) (lf 140752589668560)) (node (lf 3424599) (lf 130857453862980) (lf 3424599) (lf 3424599))) (node (node (lf 1261056276323008520) (lf 94563771777068) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 55530236715075) (lf 136354877866086) (lf 55530236715075) (lf 55530236715075)) (node (lf 7315742797) (lf 936831191234412566) (lf 7315742797) (lf 7315742797)) (lf 819740897712504843)) (node (node (lf 8338730055520019054755) (lf 12214255668) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132458639373) (lf 90162369658888) (lf 51132458639373) (lf 51132458639373)) (node (lf 141303956300009) (lf 999907975236206624) (lf 141303956300009) (lf 141303956300009)) (lf 109960223342664))) (node (node (node (lf 2483101701) (lf 8412580074508629049372) (lf 2483101701) (lf 2483101701)) (node (lf 7449468971) (lf 12214681654) (lf 7449468971) (lf 7449468971)) (node (lf 15101272265) (lf 747674506507845644) (lf 15101272265) (lf 15101272265)) (node (lf 3391789) (lf 972874282441408560) (lf 3391789) (lf 3391789))) (node (node (lf 5435957257) (lf 1035927976698888232) (lf 5435957257) (lf 5435957257)) (node (lf 12819259547) (lf 9150611993433217990732) (lf 12819259547) (lf 12819259547)) (node (lf 55531981545509) (lf 8191246162823429537812) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375461) (lf 1071984268219891786) (lf 3375461) (lf 3375461))) (node (node (lf 51129237020685) (lf 7527136367765052981292) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007083520195) (lf 122058139721822) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076833871) (lf 8781650060673777647638) (lf 61030076833871) (lf 61030076833871)) (lf 123154362794024)) (node (node (lf 1026915284114751620) (lf 112155958018100) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 936838887815544840) (lf 7449747535) (lf 7449747535)) (node (lf 1007725) (lf 828755800930730020) (lf 1007725) (lf 1007725)) (lf 126453166162006))) (node (node (node (lf 1237127) (lf 85767947468828) (lf 1237127) (lf 1237127)) (node (lf 12886352016) (lf 8412724209487914467392) (lf 12886352016) (lf 12886352016)) (node (lf 6241869853) (lf 1044928581433901068) (lf 6241869853) (lf 6241869853)) (node (lf 3277119) (lf 118759604551748) (lf 3277119) (lf 3277119))) (node (node (lf 12013723795) (lf 1026932871938015272) (lf 12013723795) (lf 12013723795)) (node (lf 12953575607) (lf 1035953265466703958) (lf 12953575607) (lf 12953575607)) (node (lf 128108608643271) (lf 1071939182068498454) (lf 128108608643271) (lf 128108608643271)) (lf 3342703)) (node (node (lf 2080595991) (lf 9150503889449974857772) (lf 2080595991) (lf 2080595991)) (node (lf 48933166948361) (lf 675621309442588680) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007715) (lf 101166075904032) (lf 1007715) (lf 1007715)) (lf 94564040146955)) (node (node (lf 1035927981061849222) (lf 7114276916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712209) (lf 891809487940616200) (lf 1712209) (lf 1712209)) (node (lf 3318163) (lf 7969930278730879074340) (lf 3318163) (lf 3318163)) (lf 15033524320))) (node (node (node (lf 1155085) (lf 126454307012636) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 109957203279944) (lf 1499191) (lf 1499191)) (node (lf 53332690018385) (lf 1071984264059142156) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211591) (lf 999917876880851032) (lf 3211591) (lf 3211591))) (node (node (lf 100065692762246) (lf 1035951066443415592) (lf 100065692762246) (lf 100065692762246)) (node (lf 9445602264933595545776) (lf 16643981402) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108608659657) (lf 828759098526138390) (lf 128108608659657) (lf 128108608659657)) (lf 3473785)) (node (node (lf 6510092321) (lf 8486529189186280128556) (lf 6510092321) (lf 6510092321)) (node (lf 99739700883462732043010058) (lf 747680004065902600) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 127555160375328) (lf 2023543) (lf 2023543)) (lf 100061598367755)) (node (node (lf 26941055131685) (lf 8412580088802280210486) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322158224) (lf 114354578554888) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3211535) (lf 972878685722574886) (lf 3211535) (lf 3211535)) (lf 1008892084880736284)))) (node (node (node (node (lf 1335431) (lf 1116978477548339228) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 12214517814) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511405016791359471638) (lf 6051198665889813790732) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162407) (lf 1044957170749915178) (lf 3162407) (lf 3162407))) (node (node (lf 1302667) (lf 6040223784) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925142) (lf 1035940071327055948) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181475939) (lf 6494001592850987663380) (lf 7181475939) (lf 7181475939)) (node (lf 3391835) (lf 8191291226307494019142) (lf 3391835) (lf 3391835))) (node (node (lf 10404368998033136959498) (lf 1116987273641361452) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 97926681079912863791333380) (lf 15570214920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 892973) (lf 7674737329858134196246) (lf 892973) (lf 892973)) (lf 10469212171)) (node (node (lf 55528357404707) (lf 1008911876090232884) (lf 55528357404707) (lf 55528357404707)) (node (lf 114912724082829) (lf 104457765650440) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905775325369) (lf 999910174259494944) (lf 136905775325369) (lf 136905775325369)) (lf 112156226453515))) (node (node (node (lf 4630618117) (lf 900805693153017884) (lf 4630618117) (lf 4630618117)) (node (lf 3288719401) (lf 109964048269376) (lf 3288719401) (lf 3288719401)) (node (lf 136354476007624) (lf 972854491231813644) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178801) (lf 8191246178216592326704) (lf 3178801) (lf 3178801))) (node (node (lf 14026940557) (lf 900825483422728232) (lf 14026940557) (lf 14026940557)) (node (lf 104466222563482) (lf 13691076684) (lf 104466222563482) (lf 104466222563482)) (node (lf 128108474425509) (lf 1044953870738587668) (lf 128108474425509) (lf 128108474425509)) (node (lf 3539301) (lf 8781650092559614853200) (lf 3539301) (lf 3539301))) (node (node (lf 86322065875085) (lf 9150449846254446313516) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035937878814244998) (lf 130857453920366) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040902862) (lf 936833390257373210) (lf 16040902862) (lf 16040902862)) (lf 9060565032)) (node (node (lf 1368103) (lf 1035940071326974004) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 91264028819464) (lf 6375989319) (lf 6375989319)) (node (lf 2105581) (lf 7674638258362913259556) (lf 2105581) (lf 2105581)) (lf 704523))) (node (node (node (lf 4899086345) (lf 10469687324) (lf 4899086345) (lf 4899086345)) (node (lf 3557187603) (lf 125357211287616) (lf 3557187603) (lf 3557187603)) (node (lf 1826911) (lf 1044931879968833548) (lf 1826911) (lf 1826911)) (node (lf 3440961) (lf 909835988728627270) (lf 3440961) (lf 3440961))) (node (node (lf 3556941843) (lf 13690830888) (lf 3556941843) (lf 3556941843)) (node (lf 105565935550622) (lf 15435874390) (lf 105565935550622) (lf 105565935550622)) (node (lf 135805324288199) (lf 7969732112650693017622) (lf 135805324288199) (lf 135805324288199)) (lf 3457393)) (node (node (lf 10671579287) (lf 1035922479141011500) (lf 10671579287) (lf 10671579287)) (node (lf 128107132035271) (lf 747678904554258440) (lf 128107132035271) (lf 128107132035271)) (node (lf 679987) (lf 792724797103849504) (lf 679987) (lf 679987)) (lf 11543085067)) (node (node (lf 26940786647049) (lf 1035951066443415604) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510223433) (lf 127555160375304) (lf 6510223433) (lf 6510223433)) (node (lf 3514795) (lf 8781623046772594769956) (lf 3514795) (lf 3514795)) (lf 15435874315))) (node (node (node (lf 81000834017446539126980612) (lf 819749693805658152) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503578646) (lf 13422477384) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332555800609) (lf 7305586274501646270484) (lf 53332555800609) (lf 53332555800609)) (node (lf 3490121) (lf 1071978769453793374) (lf 3490121) (lf 3490121))) (node (node (lf 1543675913) (lf 1035953265466703912) (lf 1543675913) (lf 1543675913)) (node (lf 1153027620096901296) (lf 1035951066711900256) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 136355080093924) (lf 7969786155846221561878) (lf 136355080093924) (lf 136355080093924)) (lf 3219847)) (node (node (lf 2885984291) (lf 126455380754476) (lf 2885984291) (lf 2885984291)) (node (lf 113263389532298) (lf 891795194289242120) (lf 113263389532298) (lf 113263389532298)) (node (lf 7986798679) (lf 114361557975072) (lf 7986798679) (lf 7986798679)) (lf 900825487650652224)) (node (node (lf 59926672416805) (lf 900819986804178998) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839151171) (lf 909835981346619400) (lf 5839151171) (lf 5839151171)) (node (lf 3326223) (lf 936839987327434790) (lf 3326223) (lf 3326223)) (lf 774704901304713244))))) (node (node (node (node (node (lf 548869) (lf 774704903854850076) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 918834385582129206) (lf 97318390292645) (lf 97318390292645)) (node (lf 1769682) (lf 936859778536783880) (lf 1769682) (lf 1769682)) (node (lf 3522841) (lf 7969930279830390702118) (lf 3522841) (lf 3522841))) (node (node (lf 112711552966797) (lf 94564040146984) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015777091751) (lf 1008916274808094792) (lf 105015777091751) (lf 105015777091751)) (node (lf 12986944728738600452128) (lf 6125012668180596998164) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391821) (lf 127556636950596) (lf 3391821) (lf 3391821))) (node (node (lf 2214764553) (lf 15435874344) (lf 2214764553) (lf 2214764553)) (node (lf 97322144410151951708749891) (lf 136354475212896) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 109412288176133265261609034) (lf 936849887629803542) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3473789)) (node (node (lf 11476967587) (lf 918834384642424884) (lf 11476967587) (lf 11476967587)) (node (lf 51132727140427) (lf 127553415331848) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577781943) (lf 108856349327392) (lf 16577781943) (lf 16577781943)) (lf 12886007872))) (node (node (node (lf 1335443) (lf 819740900128636956) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 1008906379203444790) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526426882121) (lf 7969669056758351577100) (lf 66526426882121) (lf 66526426882121)) (node (lf 3424553) (lf 936849889374634032) (lf 3424553) (lf 3424553))) (node (node (lf 927828394321723526) (lf 426024) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12886417590) (lf 13690945612) (lf 12886417590) (lf 12886417590)) (node (lf 7181459523) (lf 891813891221798932) (lf 7181459523) (lf 7181459523)) (node (lf 3318163) (lf 1044957172628963398) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 819749695953223724) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 792723702625468452) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676909) (lf 7969930271034297679894) (lf 15906676909) (lf 15906676909)) (lf 105562176487464)) (node (node (lf 55528894341157) (lf 109956934729780) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062963875027697804) (lf 118753161641992) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1153058410315186392) (lf 1071975465952673824) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 13690830859))) (node (node (node (lf 11074183301) (lf 109961632350236) (lf 11074183301) (lf 11074183301)) (node (lf 4362477585) (lf 1008911876090413120) (lf 4362477585) (lf 4362477585)) (node (lf 50033349713947) (lf 1044925282898968588) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424565) (lf 1044953872617635888) (lf 3424565) (lf 3424565))) (node (node (lf 1812127763) (lf 105560230330408) (lf 1812127763) (lf 1812127763)) (node (lf 1548461) (lf 136347495645270) (lf 1548461) (lf 1548461)) (node (lf 129757741858980) (lf 101165136347158) (lf 129757741858980) (lf 129757741858980)) (node (lf 3359083) (lf 1071984269562069086) (lf 3359083) (lf 3359083))) (node (node (lf 103364630364300) (lf 8265042159511796252716) (lf 103364630364300) (lf 103364630364300)) (node (lf 48933166964805) (lf 765688905285599240) (lf 48933166964805) (lf 48933166964805)) (node (lf 202317522370640) (lf 936849887898239002) (lf 202317522370640) (lf 202317522370640)) (lf 327691)) (node (node (lf 88859811084653856798556166) (lf 123151745466420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040730831) (lf 127554489204744) (lf 16040730831) (lf 16040730831)) (node (lf 17249018049) (lf 891813892295540772) (lf 17249018049) (lf 17249018049)) (lf 737291))) (node (node (node (lf 221195) (lf 10469720092) (lf 221195) (lf 221195)) (node (lf 12282388627) (lf 918844281186779208) (lf 12282388627) (lf 12282388627)) (node (lf 123160269275294) (lf 7453340366678639755276) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359043) (lf 1071965575314260038) (lf 3359043) (lf 3359043))) (node (node (lf 10537312389) (lf 704552) (lf 10537312389) (lf 10537312389)) (node (lf 175926222913568) (lf 1117015860944044122) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870068535266394310) (lf 747680006079299606) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424627)) (node (node (lf 14966841503) (lf 94565114265644) (lf 14966841503) (lf 14966841503)) (node (lf 127557845983430) (lf 936830091722391560) (lf 127557845983430) (lf 127557845983430)) (node (lf 1859795) (lf 999890383049900064) (lf 1859795) (lf 1859795)) (lf 5771788299)) (node (node (lf 1400875) (lf 1117018059967332404) (lf 1400875) (lf 1400875)) (node (lf 123709085556937) (lf 114361557975048) (lf 123709085556937) (lf 123709085556937)) (node (lf 3178765) (lf 7674638259462424887334) (lf 3178765) (lf 3178765)) (lf 774704900767809564)))) (node (node (node (node (lf 1106053) (lf 819740897712701468) (lf 1106053) (lf 1106053)) (node (lf 130303739125925) (lf 112162400469046) (lf 130303739125925) (lf 130303739125925)) (node (lf 1769620) (lf 999913472794427400) (lf 1769620) (lf 1769620)) (node (lf 3293467) (lf 1044957170481479718) (lf 3293467) (lf 3293467))) (node (node (lf 7527046286980976582794) (lf 1116987273641295912) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015642841255) (lf 1035937872572366920) (lf 105015642841255) (lf 105015642841255)) (node (lf 1153045214564909264) (lf 81368424120340) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3342673) (lf 127557308121156) (lf 3342673) (lf 3342673))) (node (node (lf 1261056276323024916) (lf 864785690750517292) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 14161633475) (lf 15301689444) (lf 14161633475) (lf 14161633475)) (node (lf 1941613) (lf 1071957876451164182) (lf 1941613) (lf 1941613)) (lf 1105931)) (node (node (lf 12013854883) (lf 1035927976698888244) (lf 12013854883) (lf 12013854883)) (node (lf 59928820162629) (lf 909811792090447880) (lf 59928820162629) (lf 59928820162629)) (node (lf 206716307161204) (lf 15569813536) (lf 206716307161204) (lf 206716307161204)) (lf 1008916276754251848))) (node (node (node (lf 1089541) (lf 7527136358968959959068) (lf 1089541) (lf 1089541)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (node (lf 6510288969) (lf 6125012663782550487052) (lf 6510288969) (lf 6510288969)) (node (lf 3244331) (lf 1071957878195994672) (lf 3244331) (lf 3244331))) (node (node (lf 5435957261) (lf 100061598367784) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261814) (lf 9150593979034708475980) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007363) (lf 999880487445495828) (lf 15504007363) (lf 15504007363)) (node (lf 3490145) (lf 8191327257303536304202) (lf 3490145) (lf 3490145))) (node (node (lf 18143888187405) (lf 9150404810258172526636) (lf 18143888187405) (lf 18143888187405)) (node (lf 98530627489893313900199942) (lf 936845487771353136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960551) (lf 1044953870872805398) (lf 7449960551) (lf 7449960551)) (lf 112155286634507)) (node (node (lf 125905692565637) (lf 109958276907060) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465227) (lf 101166075904008) (lf 5436465227) (lf 5436465227)) (node (lf 1153058409375531192) (lf 7674593222366639472676) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 123154362794070))) (node (node (node (lf 188423) (lf 8486421093999130017820) (lf 188423) (lf 188423)) (node (lf 12886352044) (lf 1026926274868363328) (lf 12886352044) (lf 12886352044)) (node (lf 104576584816600607743361050) (lf 828755799320117260) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3522871) (lf 108863999754308) (lf 3522871) (lf 3522871))) (node (node (lf 12013707411) (lf 112155958018088) (lf 12013707411) (lf 12013707411)) (node (lf 12684992669) (lf 123152416637014) (lf 12684992669) (lf 12684992669)) (node (lf 13208400242012121219142) (lf 972859988789952534) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506539)) (node (node (lf 2214846487) (lf 8265060173910305767468) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964745) (lf 972854491231649800) (lf 48933166964745) (lf 48933166964745)) (node (lf 1007735) (lf 8781650062872800903194) (lf 1007735) (lf 1007735)) (lf 918828891043889196)) (node (node (lf 126455045701766) (lf 136347495612468) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966972615) (lf 999892582073188360) (lf 14966972615) (lf 14966972615)) (node (lf 3187075) (lf 1071957877390688292) (lf 3187075) (lf 3187075)) (lf 1117015861950873696))) (node (node (node (lf 1269899) (lf 9150593952646429409308) (lf 1269899) (lf 1269899)) (node (lf 1387172460461703188) (lf 918844282260521032) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14966964382) (lf 8781541968785162420236) (lf 14966964382) (lf 14966964382)) (node (lf 3293509) (lf 972891881070067792) (lf 3293509) (lf 3293509))) (node (node (lf 84023517546408279781031942) (lf 7114276904) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115557171377) (lf 15435874394) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870068535266164902) (lf 1044926383081701398) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408249)) (node (node (lf 6509830173) (lf 1008900881645305900) (lf 6509830173) (lf 6509830173)) (node (lf 50033081294923) (lf 693636807732150280) (lf 50033081294923) (lf 50033081294923)) (node (lf 991349) (lf 101166881308704) (lf 991349) (lf 991349)) (lf 864791193073483830)) (node (node (lf 11611234467) (lf 16643981364) (lf 11611234467) (lf 11611234467)) (node (lf 1008921229322191048) (lf 130854232637448) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3293453) (lf 891813892429758502) (lf 3293453) (lf 3293453)) (lf 918820090991149084)))) (node (node (node (node (lf 1597573) (lf 85767947190300) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 1035927976699150390) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232641372183) (lf 1071975465952673800) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522845) (lf 127555698245674) (lf 3522845) (lf 3522845))) (node (node (lf 1187975) (lf 109955995041832) (lf 1187975) (lf 1187975)) (node (lf 135802505322647) (lf 112156226535500) (lf 135802505322647) (lf 135802505322647)) (node (lf 140752589619408) (lf 127553281196052) (lf 140752589619408) (lf 140752589619408)) (node (lf 3490135) (lf 7674755370644922777670) (lf 3490135) (lf 3490135))) (node (node (lf 1269787) (lf 94564040212524) (lf 1269787) (lf 1269787)) (node (lf 55530505150531) (lf 16643981418) (lf 55530505150531) (lf 55530505150531)) (node (lf 7315742765) (lf 972859988790247446) (lf 7315742765) (lf 7315742765)) (lf 85767678558219)) (node (node (lf 1351717) (lf 900825483422728244) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947140) (lf 91262015504392) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 141303956299961) (lf 127556636950560) (lf 141303956299961) (lf 141303956299961)) (lf 109960491778120))) (node (node (node (lf 4630585349) (lf 8486367050803601473564) (lf 4630585349) (lf 4630585349)) (node (lf 4228243495) (lf 136351656640566) (lf 4228243495) (lf 4228243495)) (node (lf 16711950553) (lf 765688905285763084) (lf 16711950553) (lf 16711950553)) (node (lf 3440941) (lf 999895880608284720) (lf 3440941) (lf 3440941))) (node (node (lf 3288604689) (lf 100062672109608) (lf 3288604689) (lf 3288604689)) (node (lf 12819194011) (lf 125358016593996) (lf 12819194011) (lf 12819194011)) (node (lf 13134604257418382426180) (lf 1044943975133790228) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391845) (lf 8191327260602071187536) (lf 3391845) (lf 3391845))) (node (node (lf 10478164982626875818004) (lf 864785692227010604) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 127007486189767) (lf 972891876573773904) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076833839) (lf 1071984264730230806) (lf 61030076833839) (lf 61030076833839)) (lf 125353386082344)) (node (node (lf 125355399856260) (lf 112156226453556) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 972867685371379720) (lf 5302214727) (lf 5302214727)) (node (lf 1007709) (lf 1044928583044513828) (lf 1007709) (lf 1007709)) (lf 136348502523990))) (node (node (node (lf 1368199) (lf 1008892084881113116) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 8486511185782886891584) (lf 1466419) (lf 1466419)) (node (lf 6510321741) (lf 828759097855049740) (lf 6510321741) (lf 6510321741)) (node (lf 3309887) (lf 122058139484228) (lf 3309887) (lf 3309887))) (node (node (lf 14161207443) (lf 1035940071326973992) (lf 14161207443) (lf 14161207443)) (node (lf 12953575583) (lf 125351439925334) (lf 12953575583) (lf 12953575583)) (node (lf 128108608643239) (lf 6125057705276382412822) (lf 128108608643239) (lf 128108608643239)) (lf 3375473)) (node (node (lf 4228112411) (lf 112161729380396) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852041) (lf 693635708220506120) (lf 48933703852041) (lf 48933703852041)) (node (lf 1007667) (lf 936838887815544864) (lf 1007667) (lf 1007667)) (lf 1026915279751708683)) (node (node (lf 26940786663461) (lf 136347495645236) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750395977) (lf 936845484885409800) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326211) (lf 1044949473765752868) (lf 3326211) (lf 3326211)) (lf 125351439925259))) (node (node (node (lf 42334217805837) (lf 10469851164) (lf 42334217805837) (lf 42334217805837)) (node (lf 30239992635415) (lf 1008916274136924232) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690018337) (lf 675621310113693716) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227975) (lf 127557845844056) (lf 3227975) (lf 3227975))) (node (node (lf 100066162565254) (lf 123152416636968) (lf 100066162565254) (lf 100066162565254)) (node (lf 1153027620231151800) (lf 8486529217773582450784) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835915977) (lf 792716002353086486) (lf 136904835915977) (lf 136904835915977)) (lf 3506553)) (node (node (lf 87046201075363972919820304) (lf 1026915280154820652) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99740291179273090748661770) (lf 792716001010696200) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147495) (lf 104465953177632) (lf 8121147495) (lf 8121147495)) (lf 1008906381149601846)) (node (node (lf 26941055131661) (lf 8486367065097252634678) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229187940496) (lf 118753161936904) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3244303) (lf 999900283486847014) (lf 3244303) (lf 3244303)) (lf 1026906483658653724)))) (node (node (node (node (lf 1597575) (lf 10469408796) (lf 1597575) (lf 1597575)) (node (lf 6936768500368374268044) (lf 100062672404534) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1777753) (lf 6124985642184786214924) (lf 1777753) (lf 1777753)) (node (lf 3211559) (lf 1071984266072408106) (lf 3211559) (lf 3211559))) (node (node (lf 1695883) (lf 123151745187880) (lf 1695883) (lf 1695883)) (node (lf 9076626847213796245654) (lf 112157300277324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6778806339) (lf 828753600833699860) (lf 6778806339) (lf 6778806339)) (node (lf 3440987) (lf 1044949476047454278) (lf 3440987) (lf 3440987))) (node (node (lf 10671595675) (lf 11543150636) (lf 10671595675) (lf 10671595675)) (node (lf 11953940559313576148996) (lf 15570264072) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693645) (lf 7969885235038023893014) (lf 7315693645) (lf 7315693645)) (lf 94567060045864)) (node (node (lf 55528894275619) (lf 1026926274868150324) (lf 55528894275619) (lf 55528894275619)) (node (lf 130305886871693) (lf 4563664904) (lf 130305886871693) (lf 130305886871693)) (node (lf 141303956185305) (lf 972891874627551264) (lf 141303956185305) (lf 141303956185305)) (lf 112159514902604))) (node (node (node (lf 2483200005) (lf 900805693421453340) (lf 2483200005) (lf 2483200005)) (node (lf 35737416605737) (lf 918839883140268096) (lf 35737416605737) (lf 35737416605737)) (node (lf 52233044189259) (lf 999876089398689804) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211569) (lf 1044943977012838448) (lf 3211569) (lf 3211569))) (node (node (lf 14027202705) (lf 918839882200645672) (lf 14027202705) (lf 14027202705)) (node (lf 104466222497946) (lf 136353133035596) (lf 104466222497946) (lf 104466222497946)) (node (lf 130307766132901) (lf 693636810550755350) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359079) (lf 1071984268622544976) (lf 3359079) (lf 3359079))) (node (node (lf 103914386186389) (lf 105564659515436) (lf 103914386186389) (lf 103914386186389)) (node (lf 1035941177416278150) (lf 666609712007053320) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1958094) (lf 828753601236353050) (lf 1958094) (lf 1958094)) (lf 7113867275)) (node (node (lf 56628540153895) (lf 112157300195380) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449862223) (lf 891803990382395400) (lf 7449862223) (lf 7449862223)) (node (lf 2105533) (lf 7969786163542802956324) (lf 2105533) (lf 2105533)) (lf 1138774))) (node (node (node (lf 4899282953) (lf 1008892084881145884) (lf 4899282953) (lf 4899282953)) (node (lf 3691405347) (lf 126456722931776) (lf 3691405347) (lf 3691405347)) (node (lf 53332690034775) (lf 8781442889593360089100) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473729) (lf 936857586492899398) (lf 3473729) (lf 3473729))) (node (node (lf 29139004465171) (lf 6040502312) (lf 29139004465171) (lf 29139004465171)) (node (lf 1581121) (lf 136347495776342) (lf 1581121) (lf 1581121)) (node (lf 128108608413863) (lf 1044925283570057238) (lf 128108608413863) (lf 128108608413863)) (lf 3482023)) (node (node (lf 12819095707) (lf 94565114232876) (lf 12819095707) (lf 12819095707)) (node (lf 128107668906183) (lf 792714901499052040) (lf 128107668906183) (lf 128107668906183)) (node (lf 111830139851395718072385586) (lf 101166210138144) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 109960223064116)) (node (node (lf 1333091880732508196) (lf 123152416636980) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 101553310987325458780586000) (lf 104465953177608) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3547567) (lf 8781650068370359042084) (lf 3547567) (lf 3547567)) (lf 868359))) (node (node (node (lf 112710479126669) (lf 864785690750451752) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512780695877238806) (lf 1035937872303833160) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332555735073) (lf 7674521155976508391444) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162443) (lf 130857454469230) (lf 3162443) (lf 3162443))) (node (node (lf 5972877333) (lf 125351439925288) (lf 5972877333) (lf 5972877333)) (node (lf 4765294659) (lf 9150621011627589025888) (lf 4765294659) (lf 4765294659)) (node (lf 128108541542600) (lf 8191147084731138834454) (lf 128108541542600) (lf 128108541542600)) (lf 3375485)) (node (node (lf 2886000675) (lf 1116987273641803820) (lf 2886000675) (lf 2886000675)) (node (lf 112163810721930) (lf 909809593067159560) (lf 112163810721930) (lf 112163810721930)) (node (lf 7986798647) (lf 118759604551712) (lf 7986798647) (lf 7986798647)) (lf 918839886160166976)) (node (node (lf 11068532859376786292772) (lf 900819987072614454) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839151123) (lf 936857579513495560) (lf 5839151123) (lf 5839151123)) (node (lf 3227927) (lf 972868784883269670) (lf 3227927) (lf 3227927)) (lf 6715389547731715719196))))) (node (node (node (node (node (lf 548883) (lf 8264916049926136627228) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 8265060179407863906358) (lf 97318390292621) (lf 97318390292621)) (node (lf 14497235092) (lf 999910174259494920) (lf 14497235092) (lf 14497235092)) (node (lf 3195163) (lf 8191291208715307974694) (lf 3195163) (lf 3195163))) (node (node (lf 6346382602072256233604) (lf 1008900880973791272) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091735) (lf 9150593976835685220424) (lf 105015777091735) (lf 105015777091735)) (node (lf 12986944727638820388896) (lf 738671705165398036) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3457357) (lf 127556905418820) (lf 3457357) (lf 3457357))) (node (node (lf 5972959253) (lf 868392) (lf 5972959253) (lf 5972959253)) (node (lf 13624729795) (lf 1035953265735155812) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133265261609002) (lf 972878684648833046) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506557)) (node (node (lf 12013838499) (lf 100061329932340) (lf 12013838499) (lf 12013838499)) (node (lf 51132458688581) (lf 1071939182068416520) (lf 51132458688581) (lf 51132458688581)) (node (lf 136356019617974) (lf 114354578554912) (lf 136356019617974) (lf 136356019617974)) (lf 12885426187))) (node (node (node (lf 1597587) (lf 8264961085922410414108) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488437388) (lf 9150593966940080570422) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973401673) (lf 8191029985643268849676) (lf 5973401673) (lf 5973401673)) (node (lf 3457321) (lf 972878686393663536) (lf 3457321) (lf 3457321))) (node (node (lf 1140957193) (lf 864791188308672552) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261814) (lf 8412724216084984234060) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504023779) (lf 936849887495585812) (lf 15504023779) (lf 15504023779)) (node (lf 3375457) (lf 1071984267951456326) (lf 3375457) (lf 3375457))) (node (node (lf 18143888236565) (lf 8264961094718503436332) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687899719) (lf 127554355683364) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906480301) (lf 8191291199919214952470) (lf 15906480301) (lf 15906480301)) (lf 105557411561483)) (node (node (lf 55528894275589) (lf 109957203165236) (lf 55528894275589) (lf 55528894275589)) (node (lf 129756131049612) (lf 122052099178504) (lf 129756131049612) (lf 129756131049612)) (node (lf 1153058410315186360) (lf 127558247759904) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 6040502279))) (node (node (node (lf 90169886736517) (lf 918820091662532636) (lf 90169886736517) (lf 90169886736517)) (node (lf 91880723694654925561987088) (lf 1026926274868330560) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 104576584825608357357961290) (lf 8781388846397831544844) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3473717) (lf 1071984266475061296) (lf 3473717) (lf 3473717))) (node (node (lf 3422773267) (lf 1116998268757737512) (lf 3422773267) (lf 3422773267)) (node (lf 1548445) (lf 737366) (lf 1548445) (lf 1548445)) (node (lf 129757943210148) (lf 82467935748118) (lf 129757943210148) (lf 129757943210148)) (lf 3391851)) (node (node (lf 846763051944411276) (lf 900814490588217388) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 40136939708425) (lf 101164465094664) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317522370608) (lf 127553684144154) (lf 202317522370608) (lf 202317522370608)) (lf 94561490010123)) (node (node (lf 88859811120685952352403462) (lf 125351037157428) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198023) (lf 101166478606344) (lf 13893198023) (lf 13893198023)) (node (lf 17248821441) (lf 909828290805055524) (lf 17248821441) (lf 17248821441)) (lf 1138778))) (node (node (node (lf 352267) (lf 8412724189696705167388) (lf 352267) (lf 352267)) (node (lf 1466531) (lf 8265060189303468556360) (lf 1466531) (lf 1466531)) (node (lf 15034212510) (lf 1071933684510654476) (lf 15034212510) (lf 15034212510)) (node (lf 3178821) (lf 936859785516154954) (lf 3178821) (lf 3178821))) (node (node (lf 85771907383428) (lf 123151745499176) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691421881) (lf 15033172058) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870068535266394278) (lf 7305658333195195957270) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506547)) (node (node (lf 2214846493) (lf 1116987273641672748) (lf 2214846493) (lf 2214846493)) (node (lf 1044953874766045382) (lf 972858889278226440) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1859763) (lf 127554489204768) (lf 1859763) (lf 1859763)) (lf 6040223755)) (node (node (lf 58826892337187) (lf 15301640244) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912724066449) (lf 118759604551688) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195149) (lf 7969786164642314584102) (lf 3195149) (lf 3195149)) (lf 85765396955164)))) (node (node (node (node (lf 1138821) (lf 864776894657495068) (lf 1138821) (lf 1138821)) (node (lf 130303739125901) (lf 100061598629942) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232775721031) (lf 127557308121096) (lf 52232775721031) (lf 52232775721031)) (node (lf 3375389) (lf 1044931881982099498) (lf 3375389) (lf 3375389))) (node (node (lf 7527046286980775231620) (lf 11543085096) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015642841239) (lf 126457259802696) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709958062288) (lf 891794094777696276) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359063) (lf 127557845057604) (lf 3359063) (lf 3359063))) (node (node (lf 1261056275651919880) (lf 900814488306352172) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 15235375299) (lf 136354743648356) (lf 15235375299) (lf 15235375299)) (node (lf 893035) (lf 7969849206241004863510) (lf 893035) (lf 893035)) (lf 85770966990876)) (node (node (lf 15235080355) (lf 100062672109620) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 936833390257324040) (lf 44535388872717) (lf 44535388872717)) (node (lf 1693419988264583256) (lf 936857579513495584) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1026930675263766600))) (node (node (node (lf 872488965) (lf 864776896133988380) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 126456051843126) (lf 3154468903) (lf 3154468903)) (node (lf 8120967257) (lf 7453178237092054122508) (lf 8120967257) (lf 8120967257)) (node (lf 3309867) (lf 891809487940780080) (lf 3309867) (lf 3309867))) (node (node (lf 2214731785) (lf 1008906378532012072) (lf 2214731785) (lf 2214731785)) (node (lf 16644571321) (lf 123158993305676) (lf 16644571321) (lf 16644571321)) (node (lf 15504007331) (lf 7674737328758622568468) (lf 15504007331) (lf 15504007331)) (node (lf 3514795) (lf 1044957172897398858) (lf 3514795) (lf 3514795))) (node (node (lf 51129505521685) (lf 100067101294636) (lf 51129505521685) (lf 51129505521685)) (node (lf 98531217785703672605851654) (lf 114361558327376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960527) (lf 8781623039076013375510) (lf 7449960527) (lf 7449960527)) (lf 9060401192)) (node (node (lf 94569074278532) (lf 1117002666804314164) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465223) (lf 90164517175304) (lf 5436465223) (lf 5436465223)) (node (lf 1007723) (lf 7969741127546529169444) (lf 1007723) (lf 1007723)) (lf 125353386082390))) (node (node (node (lf 319495) (lf 918820093004709916) (lf 319495) (lf 319495)) (node (lf 11879678096) (lf 105560230543424) (lf 11879678096) (lf 11879678096)) (node (lf 6510321755) (lf 7453250294686092181516) (lf 6510321755) (lf 6510321755)) (node (lf 3211583) (lf 111063023042628) (lf 3211583) (lf 3211583))) (node (node (lf 14161191059) (lf 112156226453544) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 1117015860944044118) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219110) (lf 999881586956828694) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539307)) (node (node (lf 4228128799) (lf 8412634126500250615852) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852101) (lf 999876089398525960) (lf 48933703852101) (lf 48933703852101)) (node (lf 974947) (lf 747687700647411744) (lf 974947) (lf 974947)) (lf 918828887084204043)) (node (node (lf 1035927981061849222) (lf 704564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 101166881308680) (lf 16040714439) (lf 16040714439)) (node (lf 3195139) (lf 1071946878650187812) (lf 3195139) (lf 3195139)) (lf 15033491552))) (node (node (node (lf 1400971) (lf 123155772080156) (lf 1400971) (lf 1400971)) (node (lf 11363716796102272647188) (lf 9150503904843137646664) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1843297) (lf 1044957168736649228) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 999913478834339920) (lf 3342661) (lf 3342661))) (node (node (lf 819742003734659206) (lf 737320) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 141300197695665) (lf 136347495776346) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870067985174806694) (lf 7969759134248457289750) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424633)) (node (node (lf 53330676293661) (lf 9150593961442522431532) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829174317131) (lf 82465519747080) (lf 58829174317131) (lf 58829174317131)) (node (lf 958565) (lf 96761587040288) (lf 958565) (lf 958565)) (lf 900819990092513334)) (node (node (lf 94569476931722) (lf 7379562420672666271798) (lf 94569476931722) (lf 94569476931722)) (node (lf 941365585509941392) (lf 127556100014088) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326221) (lf 909828290939273254) (lf 3326221) (lf 3326221)) (lf 85767678656540)))) (node (node (node (node (lf 1138823) (lf 1008892084880834588) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 100062672371766) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511432038939215151174) (lf 127558247759880) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277089) (lf 8781505956480817807402) (lf 3277089) (lf 3277089))) (node (node (lf 1302673) (lf 112155286732840) (lf 1302673) (lf 1302673)) (node (lf 7010591510958326464662) (lf 1008918473160179788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859683) (lf 6125057704176870785044) (lf 1859683) (lf 1859683)) (node (lf 3539287) (lf 8191264204709729747014) (lf 3539287) (lf 3539287))) (node (node (lf 10404098780955983101962) (lf 1008900880973856812) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 55530505183301) (lf 82471626653704) (lf 55530505183301) (lf 55530505183301)) (node (lf 893029) (lf 999881586957123606) (lf 893029) (lf 893029)) (lf 85767946993675)) (node (node (lf 55528088969251) (lf 918839882200645684) (lf 55528088969251) (lf 55528088969251)) (node (lf 100344827939109294114947084) (lf 96760244731912) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905775456473) (lf 936859778536783904) (lf 136905775456473) (lf 136905775456473)) (lf 1117002667811340360))) (node (node (node (lf 1409392645) (lf 105563585773596) (lf 1409392645) (lf 1409392645)) (node (lf 7449468967) (lf 900825484362317888) (lf 7449468967) (lf 7449468967)) (node (lf 16711885001) (lf 891789696731185164) (lf 16711885001) (lf 16711885001)) (node (lf 3457325) (lf 7674737344151785357360) (lf 3457325) (lf 3457325))) (node (node (lf 5436088337) (lf 1116992771199516712) (lf 5436088337) (lf 5436088337)) (node (lf 12013887643) (lf 126457528238156) (lf 12013887643) (lf 12013887643)) (node (lf 13134604257418382426148) (lf 7969930269934786052116) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3424613) (lf 1044953874765119568) (lf 3424613) (lf 3424613))) (node (node (lf 10478164982626875817996) (lf 8412580083304722071596) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 927851487757353094) (lf 972891876976427088) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13503516619794991923246) (lf 738675003700281370) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 125351036780555)) (node (node (lf 1026915284114751620) (lf 1008918473160097844) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 127554354970632) (lf 6375989323) (lf 6375989323)) (node (lf 893021) (lf 828759099465662500) (lf 893021) (lf 893021)) (lf 704519))) (node (node (node (lf 1630343) (lf 1026906483659030556) (lf 1630343) (lf 1630343)) (node (lf 3691421747) (lf 123158187999296) (lf 3691421747) (lf 3691421747)) (node (lf 6510321693) (lf 7453277316283856453644) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 15570763844) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 112157300195368) (lf 14161240211) (lf 14161240211)) (node (lf 106115691372703) (lf 15301640278) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407277777095) (lf 6493992586751244533782) (lf 131407277777095) (lf 131407277777095)) (lf 3408241)) (node (node (lf 4228112407) (lf 1008900880974135340) (lf 4228112407) (lf 4228112407)) (node (lf 12101460473106039095364) (lf 81366008102920) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 811091) (lf 972867685371379744) (lf 811091) (lf 811091)) (lf 94565113888779)) (node (node (lf 22542605918217) (lf 737332) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448841) (lf 972874282441244680) (lf 5436448841) (lf 5436448841)) (node (lf 3449251) (lf 8781587017975575740452) (lf 3449251) (lf 3449251)) (lf 15301640203))) (node (node (node (lf 80999653353768227677749252) (lf 136349911810076) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307581975) (lf 109958277021768) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332689952801) (lf 828744804740546580) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293511) (lf 1071975470918910040) (lf 3293511) (lf 3293511))) (node (node (lf 819742003734659206) (lf 1117015860944044072) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1153027620231151792) (lf 1026943867457142880) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 136904835899593) (lf 7305703369191469744150) (lf 136904835899593) (lf 136904835899593)) (lf 3539321)) (node (node (lf 1335331) (lf 9150611975841031946284) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 101165136265224) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147479) (lf 12348588064) (lf 8121147479) (lf 8121147479)) (lf 100062672109579)) (node (node (lf 24741897609229) (lf 105565330604086) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 122052099473416) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 127555698212902) (lf 3260687) (lf 3260687)) (lf 85769020833820)))) (node (node (node (node (lf 1204363) (lf 7084369465202851627036) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486564) (lf 12214550582) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332287348809) (lf 675616912067182604) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227943) (lf 101166881472560) (lf 3227943) (lf 3227943))) (node (node (lf 1302663) (lf 125351036878888) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651826838) (lf 13690912844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6778806307) (lf 828759098391920660) (lf 6778806307) (lf 6778806307)) (node (lf 3473755) (lf 8191327255104513048646) (lf 3473755) (lf 3473755))) (node (node (lf 10537361555) (lf 7084369473998944649260) (lf 10537361555) (lf 10537361555)) (node (lf 11953940561512599404548) (lf 82471626735638) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693613) (lf 8191246163922941165590) (lf 7315693613) (lf 7315693613)) (lf 94560953106443)) (node (node (lf 29140078370853) (lf 105560230330420) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323533) (lf 108856349032456) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303956185273) (lf 999913472794427424) (lf 141303956185273) (lf 141303956185273)) (lf 1008918476045942860))) (node (node (node (lf 4630814725) (lf 8265042150715703230492) (lf 4630814725) (lf 4630814725)) (node (lf 3288703017) (lf 8265060184905422045248) (lf 3288703017) (lf 3288703017)) (node (lf 52233044189211) (lf 828752500785184780) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260721) (lf 7969930285327948841008) (lf 3260721) (lf 3260721))) (node (node (lf 1204243) (lf 105558888153128) (lf 1204243) (lf 1204243)) (node (lf 103366039781530) (lf 123151745499222) (lf 103366039781530) (lf 103366039781530)) (node (lf 129757943210210) (lf 738672804677025814) (lf 129757943210210) (lf 129757943210210)) (node (lf 3408231) (lf 1044957173836922968) (lf 3408231) (lf 3408231))) (node (node (lf 103914386186381) (lf 7527172396562072010796) (lf 103914386186381) (lf 103914386186381)) (node (lf 1035941177349128326) (lf 675616911396012040) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040902862) (lf 828759098794573850) (lf 16040902862) (lf 16040902862)) (lf 136348502523944)) (node (node (lf 56628540137507) (lf 1117004865827602484) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027448523) (lf 936839987327189000) (lf 14027448523) (lf 14027448523)) (node (lf 1941693) (lf 1044931881579446308) (lf 1941693) (lf 1941693)) (lf 123154631229530))) (node (node (node (lf 79791760605864921497911300) (lf 1026906483659063324) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3691405331) (lf 12885770304) (lf 3691405331) (lf 3691405331)) (node (lf 53332690001999) (lf 101164465553420) (lf 53332690001999) (lf 53332690001999)) (node (lf 3506497) (lf 972886383511928902) (lf 3506497) (lf 3506497))) (node (node (lf 3557007381) (lf 123151745466408) (lf 3557007381) (lf 3557007381)) (node (lf 35738356162593) (lf 868438) (lf 35738356162593) (lf 35738356162593)) (node (lf 127008828350631) (lf 8781388851895389683734) (lf 127008828350631) (lf 127008828350631)) (lf 3539313)) (node (node (lf 14966579355) (lf 1116987273641639980) (lf 14966579355) (lf 14966579355)) (node (lf 128107668971721) (lf 101165002031112) (lf 128107668971721) (lf 128107668971721)) (node (lf 2023651) (lf 891803990382395424) (lf 2023651) (lf 2023651)) (lf 109955995041803)) (node (node (lf 1333088032240467976) (lf 1117015860944044084) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114912858317001) (lf 12348588040) (lf 114912858317001) (lf 114912858317001)) (node (lf 3178761) (lf 1071984265669754916) (lf 3178761) (lf 3178761)) (lf 868363))) (node (node (node (lf 95118293049477) (lf 900814488306286632) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091763) (lf 13422510152) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287299617) (lf 7969669061156398088212) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195211) (lf 936857579513495620) (lf 3195211) (lf 3195211))) (node (node (lf 2214780937) (lf 1117018059967332392) (lf 2214780937) (lf 2214780937)) (node (lf 5033730115) (lf 126458870415456) (lf 5033730115) (lf 5033730115)) (node (lf 136355080093896) (lf 101165136642070) (lf 136355080093896) (lf 136355080093896)) (lf 3391869)) (node (node (lf 3422871587) (lf 11543593004) (lf 3422871587) (lf 3422871587)) (node (lf 113263322349706) (lf 936831191234035720) (lf 113263322349706) (lf 113263322349706)) (node (lf 7986667575) (lf 122058139484192) (lf 7986667575) (lf 7986667575)) (lf 918839882200645643)) (node (node (lf 11068532859376786292748) (lf 8265042165009354391606) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728707) (lf 972886377069330440) (lf 1728707) (lf 1728707)) (node (lf 3408153) (lf 999890383050145830) (lf 3408153) (lf 3408153)) (lf 7379472334386467536924))))) (node (node (node (node (node (lf 548899) (lf 8412490002516081475612) (lf 548899) (lf 548899)) (node (lf 130304007577771) (lf 918834386655871030) (lf 130304007577771) (lf 130304007577771)) (node (lf 14497235092) (lf 127556905418760) (lf 14497235092) (lf 14497235092)) (node (lf 3244315) (lf 8191327237512327004198) (lf 3244315) (lf 3244315))) (node (node (lf 7526974222789667537028) (lf 1026915279751708712) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101717107859607) (lf 123158724870216) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025179345) (lf 747678904554356756) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490125) (lf 972891874627551300) (lf 3490125) (lf 3490125))) (node (node (lf 5972860937) (lf 16643981352) (lf 5972860937) (lf 5972860937)) (node (lf 14161600707) (lf 126459138850916) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133265261412394) (lf 999900282413105174) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3539325)) (node (node (lf 15235063971) (lf 1008906378532012084) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 84664543035400) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 118753161936928) (lf 2039929) (lf 2039929)) (lf 109960223178824))) (node (node (node (lf 1597603) (lf 8412535038512355262492) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 123157516910646) (lf 3288719403) (lf 3288719403)) (node (lf 8120901719) (lf 8781325796003048243212) (lf 8120901719) (lf 8120901719)) (node (lf 3522857) (lf 999900284157935664) (lf 3522857) (lf 3522857))) (node (node (lf 2214731789) (lf 900819985864507432) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261814) (lf 8486511192379956658252) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789635) (lf 891794094777991188) (lf 15369789635) (lf 15369789635)) (node (lf 3408225) (lf 8191291228506517274698) (lf 3408225) (lf 3408225))) (node (node (lf 18143888236557) (lf 8412535047308448284716) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687883331) (lf 1071946879120293924) (lf 56630687883331) (lf 56630687883331)) (node (lf 130307430383788) (lf 1044949472826228758) (lf 130307430383788) (lf 130307430383788)) (lf 109960223064104)) (node (node (lf 88255274378863047984037892) (lf 1008916274136809524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129756332400780) (lf 15569518600) (lf 129756332400780) (lf 129756332400780)) (node (lf 1153058410315055288) (lf 828753601907441700) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 9060434006))) (node (node (node (lf 1105927) (lf 918820091930968092) (lf 1105927) (lf 1105927)) (node (lf 106114751766673) (lf 12885606464) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584825608357357961242) (lf 828753600296828940) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522869) (lf 972881985465417790) (lf 3522869) (lf 3522869))) (node (node (lf 10134659219) (lf 12885426216) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 1026943867054456918) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 891795194289324054) (lf 1892455) (lf 1892455)) (lf 3441003)) (node (node (lf 103364630315148) (lf 109962706092076) (lf 103364630315148) (lf 103364630315148)) (node (lf 48933703852103) (lf 891789696731021320) (lf 48933703852103) (lf 48933703852103)) (node (lf 202317522141232) (lf 8781559990880253329434) (lf 202317522141232) (lf 202317522141232)) (lf 819749693805658123)) (node (node (lf 127005875298467) (lf 126450683002932) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966972619) (lf 891806189405683720) (lf 14966972619) (lf 14966972619)) (node (lf 141303889002688) (lf 972878685588357156) (lf 141303889002688) (lf 141303889002688)) (lf 1035951068658057312))) (node (node (node (lf 614411) (lf 8486511165991677591580) (lf 614411) (lf 614411)) (node (lf 1466515) (lf 8412634141893413404744) (lf 1466515) (lf 1466515)) (node (lf 123160269275294) (lf 7969885229540465754124) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195205) (lf 972888582535184458) (lf 3195205) (lf 3195205))) (node (node (lf 5838659603) (lf 125351037190184) (lf 5838659603) (lf 5838659603)) (node (lf 106115691389105) (lf 125351439925338) (lf 106115691389105) (lf 106115691389105)) (node (lf 8781695141208057757862) (lf 7969741119849947774998) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3252619)) (node (node (lf 4362346527) (lf 11543461932) (lf 4362346527) (lf 4362346527)) (node (lf 127557846040777) (lf 999880487445102600) (lf 127557846040777) (lf 127557846040777)) (node (lf 1728691) (lf 909820588183601184) (lf 1728691) (lf 1728691)) (lf 1105972)) (node (node (lf 10994466657705893576714) (lf 15435874356) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123709085556881) (lf 122058139484168) (lf 123709085556881) (lf 123709085556881)) (node (lf 3244301) (lf 1044931881713664038) (lf 3244301) (lf 3244301)) (lf 819740897712603164)))) (node (node (node (node (lf 1204357) (lf 918820090991247388) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 1008906378532274230) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 999917870841004040) (lf 52232775720983) (lf 52232775720983)) (node (lf 3391773) (lf 891813892698193962) (lf 3391773) (lf 3391773))) (node (node (lf 81605370723245044590002182) (lf 100059182432296) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 100617327796375) (lf 13422641224) (lf 100617327796375) (lf 100617327796375)) (node (lf 140752589668568) (lf 936830091722489876) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408215) (lf 127558247759940) (lf 3408215) (lf 3408215))) (node (node (lf 1261056276323024904) (lf 918828887084269612) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1017928978064261315) (lf 15435907174) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 7315742821) (lf 891795194289618966) (lf 7315742821) (lf 7315742821)) (lf 85764591550475)) (node (node (lf 15235113123) (lf 1116992771199516724) (lf 15235113123) (lf 15235113123)) (node (lf 51132727140365) (lf 127553683800072) (lf 51132727140365) (lf 51132727140365)) (node (lf 206716307144792) (lf 972886377069330464) (lf 206716307144792) (lf 206716307144792)) (lf 1035937874518523976))) (node (node (node (lf 1409359877) (lf 864776896402423836) (lf 1409359877) (lf 1409359877)) (node (lf 4228243499) (lf 1116992771199942710) (lf 4228243499) (lf 4228243499)) (node (lf 8120901705) (lf 738667307118886924) (lf 8120901705) (lf 8120901705)) (node (lf 3375405) (lf 936845484885573680) (lf 3375405) (lf 3375405))) (node (node (lf 3288473609) (lf 1026920777309929512) (lf 3288473609) (lf 3288473609)) (node (lf 12684976283) (lf 1026932872340865100) (lf 12684976283) (lf 12684976283)) (node (lf 1876069) (lf 7969885233938512265236) (lf 1876069) (lf 1876069)) (node (lf 3539297) (lf 8781650089261079969866) (lf 3539297) (lf 3539297))) (node (node (lf 51129505521677) (lf 7379562415175108132908) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217821735768159698950) (lf 118759604838488) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960495) (lf 1044957169407737878) (lf 7449960495) (lf 7449960495)) (lf 6040125451)) (node (node (lf 125355869642914) (lf 13422362676) (lf 125355869642914) (lf 125355869642914)) (node (lf 6376005711) (lf 891802890870751240) (lf 6376005711) (lf 6376005711)) (node (lf 1007707) (lf 1044926384021225508) (lf 1007707) (lf 1007707)) (lf 126452897726550))) (node (node (node (lf 581639) (lf 112160655638556) (lf 581639) (lf 581639)) (node (lf 105564995944592) (lf 12885639232) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241869901) (lf 7969759128750899150860) (lf 6241869901) (lf 6241869901)) (node (lf 3244351) (lf 114361557975108) (lf 3244351) (lf 3244351))) (node (node (lf 10403111059) (lf 1008918473160097832) (lf 10403111059) (lf 10403111059)) (node (lf 1432179319744348190) (lf 15033172054) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 131407277777123) (lf 127553415413782) (lf 131407277777123) (lf 131407277777123)) (lf 3285391)) (node (node (lf 6375612447) (lf 918828889097732140) (lf 6375612447) (lf 6375612447)) (node (lf 44535120437257) (lf 127552744161288) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 792723697592205344) (lf 974899) (lf 974899)) (lf 94567060389932)) (node (node (lf 126456052375686) (lf 123151745499188) (lf 126456052375686) (lf 126456052375686)) (node (lf 16040845519) (lf 96761587040264) (lf 16040845519) (lf 16040845519)) (node (lf 3227907) (lf 8781541981979301953572) (lf 3227907) (lf 3227907)) (lf 15033171979))) (node (node (node (lf 1663115) (lf 125354795368476) (lf 1663115) (lf 1663115)) (node (lf 1387172460461588500) (lf 112163608428616) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332690051153) (lf 8781650055176219508748) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162439) (lf 127557308973136) (lf 3162439) (lf 3162439))) (node (node (lf 86871553228934) (lf 1026943867054456872) (lf 86871553228934) (lf 86871553228934)) (node (lf 869299194305118384) (lf 868442) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 136904835916005) (lf 8781415873493153955862) (lf 136904835916005) (lf 136904835916005)) (lf 3449251)) (node (node (lf 6509830161) (lf 123156845821996) (lf 6509830161) (lf 6509830161)) (node (lf 58829979623499) (lf 738672804676943880) (lf 58829979623499) (lf 58829979623499)) (node (lf 958517) (lf 972874282441244704) (lf 958517) (lf 958517)) (lf 100064618528822)) (node (node (lf 1417261) (lf 7527136373262611120182) (lf 1417261) (lf 1417261)) (node (lf 1008921229322190992) (lf 108856349327368) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162383) (lf 936849888703545382) (lf 3162383) (lf 3162383)) (lf 85767947091996)))) (node (node (node (node (lf 1204359) (lf 1026906483658752028) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 1116992771199778870) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038939215151126) (lf 130857453862920) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227941) (lf 7969903260431649685546) (lf 3227941) (lf 3227941))) (node (node (lf 1695889) (lf 5771788328) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925158) (lf 1026932871938097228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913040483) (lf 6493992585651732906004) (lf 6913040483) (lf 6913040483)) (node (lf 3359067) (lf 7969930297422576746566) (lf 3359067) (lf 3359067))) (node (node (lf 85232590831888008332066826) (lf 94565113954348) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11953832472922519257092) (lf 12349038600) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 893005) (lf 127553415708694) (lf 893005) (lf 893005)) (lf 85769020735499)) (node (node (lf 29140078338083) (lf 105558888153140) (lf 29140078338083) (lf 29140078338083)) (node (lf 130306155323595) (lf 12348293128) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905775456441) (lf 972888576092618784) (lf 136905775456441) (lf 136905775456441)) (lf 13422878792))) (node (node (node (lf 2483134469) (lf 7527172387765978988572) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 900825485704495168) (lf 1450033) (lf 1450033)) (node (lf 136904298930377) (lf 909804095509102604) (lf 136904298930377) (lf 136904298930377)) (node (lf 3522861) (lf 7969885249331675054128) (lf 3522861) (lf 3522861))) (node (node (lf 11879456909) (lf 12214255656) (lf 11879456909) (lf 11879456909)) (node (lf 104466222563498) (lf 1117004865827848268) (lf 104466222563498) (lf 104466222563498)) (node (lf 13134604257418382180388) (lf 1044949472692011028) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3457381) (lf 1044957173300052048) (lf 3457381) (lf 3457381))) (node (node (lf 10478164982626875768844) (lf 864785693569187884) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8486430125394151096454) (lf 999917872384557144) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958118) (lf 747682203089240090) (lf 1958118) (lf 1958118)) (lf 126452897726504)) (node (node (lf 125355869642884) (lf 1026932871938015284) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 101166210138120) (lf 7449731147) (lf 7449731147)) (node (lf 1711434936395595868) (lf 7305703376888051138596) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 1106006))) (node (node (node (lf 4899020805) (lf 1035913683047989276) (lf 4899020805) (lf 4899020805)) (node (lf 3557187619) (lf 1026926275271098432) (lf 3557187619) (lf 3557187619)) (node (lf 6241755165) (lf 8191147079233580695564) (lf 6241755165) (lf 6241755165)) (node (lf 3408193) (lf 130854232637508) (lf 3408193) (lf 3408193))) (node (node (lf 1220629) (lf 1117004865827602472) (lf 1220629) (lf 1220629)) (node (lf 12819292319) (lf 126450951569494) (lf 12819292319) (lf 12819292319)) (node (lf 131407277777063) (lf 828752501456273430) (lf 131407277777063) (lf 131407277777063)) (lf 3441009)) (node (node (lf 6375596055) (lf 1026915279752052780) (lf 6375596055) (lf 6375596055)) (node (lf 119311039013063) (lf 738671705165299720) (lf 119311039013063) (lf 119311039013063)) (node (lf 811059) (lf 127554354970656) (lf 811059) (lf 811059)) (lf 1116987274916986924)) (node (node (lf 26940786663433) (lf 1026943867054456884) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510223437) (lf 999895880608120840) (lf 6510223437) (lf 6510223437)) (node (lf 3482023) (lf 8191327236412815376420) (lf 3482023) (lf 3482023)) (lf 15436144742))) (node (node (node (lf 81000833945388945089052676) (lf 94561490010152) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 65424633159703) (lf 1117002666804428872) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332555800657) (lf 675621312529612820) (lf 53332555800657) (lf 53332555800657)) (node (lf 3342663) (lf 127558248497246) (lf 3342663) (lf 3342663))) (node (node (lf 2214780949) (lf 15033172008) (lf 2214780949) (lf 2214780949)) (node (lf 1153027620231119024) (lf 125359358771296) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1117020816129425608) (lf 7674638250666331865110) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3187075)) (node (node (lf 2617548835) (lf 125355869110316) (lf 2617548835) (lf 2617548835)) (node (lf 927853687049044106) (lf 82467935666184) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147447) (lf 108863999754272) (lf 8121147447) (lf 8121147447)) (lf 12214919222)) (node (node (lf 26941055082509) (lf 7527172402059630149686) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 15569813512) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 891803990382641190) (lf 3293455) (lf 3293455)) (lf 10469310492)))) (node (node (node (node (lf 1335435) (lf 7527091322972686172188) (lf 1335435) (lf 1335435)) (node (lf 8707655931444491223180) (lf 8412724203990356328502) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526963769431) (lf 6272568601973985820684) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309863) (lf 891813893100847152) (lf 3309863) (lf 3309863))) (node (node (lf 1695879) (lf 126450682724392) (lf 1695879) (lf 1695879)) (node (lf 9076653868811560468630) (lf 1008918473160212556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181492323) (lf 7969786154746709934100) (lf 7181492323) (lf 7181492323)) (node (lf 3490139) (lf 1044953874094030918) (lf 3490139) (lf 3490139))) (node (node (lf 10671579283) (lf 7379517379178834346028) (lf 10671579283) (lf 10671579283)) (node (lf 1630279) (lf 972859991139221526) (lf 1630279) (lf 1630279)) (node (lf 7315497005) (lf 1044943975268007958) (lf 7315497005) (lf 7315497005)) (lf 3489988619)) (node (node (lf 55528357437477) (lf 12885426228) (lf 55528357437477) (lf 55528357437477)) (node (lf 129756332400842) (lf 111055640723464) (lf 129756332400842) (lf 129756332400842)) (node (lf 141303956054201) (lf 127557308121120) (lf 141303956054201) (lf 141303956054201)) (lf 112157300195339))) (node (node (node (lf 10000375941) (lf 8486403079600620503068) (lf 10000375941) (lf 10000375941)) (node (lf 4362477613) (lf 918839884214009920) (lf 4362477613) (lf 4362477613)) (node (lf 51133398212635) (lf 7453223273088327909388) (lf 51133398212635) (lf 51133398212635)) (node (lf 3375413) (lf 8191291214212866113584) (lf 3375413) (lf 3375413))) (node (node (lf 1543675923) (lf 1008911876090232872) (lf 1543675923) (lf 1543675923)) (node (lf 104465551409306) (lf 125351037190230) (lf 104465551409306) (lf 104465551409306)) (node (lf 1062977070778040484) (lf 747680004065984534) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3424615) (lf 8781650096957661364312) (lf 3424615) (lf 3424615))) (node (node (lf 103914386137229) (lf 900814489246040108) (lf 103914386137229) (lf 103914386137229)) (node (lf 1646665) (lf 693631310173929480) (lf 1646665) (lf 1646665)) (node (lf 7449976881) (lf 101165405077530) (lf 7449976881) (lf 7449976881)) (lf 327687)) (node (node (lf 56628540203047) (lf 13690830900) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027448519) (lf 972868784883023880) (lf 14027448519) (lf 14027448519)) (node (lf 17181802684) (lf 8781442902787499622436) (lf 17181802684) (lf 17181802684)) (lf 7114276875))) (node (node (node (lf 1138699) (lf 85769021243420) (lf 1138699) (lf 1138699)) (node (lf 1499315) (lf 136352327729216) (lf 1499315) (lf 1499315)) (node (lf 53332690001951) (lf 891813890684928012) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522881) (lf 999907981276201030) (lf 3522881) (lf 3522881))) (node (node (lf 3556941829) (lf 125351037157416) (lf 3556941829) (lf 3556941829)) (node (lf 175926223028272) (lf 16643981398) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143297191) (lf 6494001593950499291158) (lf 131407143297191) (lf 131407143297191)) (lf 3359091)) (node (node (lf 12819095703) (lf 11543429164) (lf 12819095703) (lf 12819095703)) (node (lf 118761216090310) (lf 81368424022024) (lf 118761216090310) (lf 118761216090310)) (node (lf 2023635) (lf 936839987327189024) (lf 2023635) (lf 2023635)) (lf 5771788295)) (node (node (lf 1333091880732508168) (lf 15033172020) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 123709085573325) (lf 108863999754248) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227913) (lf 828759099599880230) (lf 3227913) (lf 3227913)) (lf 16644104312))) (node (node (node (lf 112710479093893) (lf 918828887084204072) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107957927) (lf 8412724213885960978504) (lf 101717107957927) (lf 101717107957927)) (node (lf 12986944728738600517712) (lf 1044917586854330388) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244363) (lf 972886377069330500) (lf 3244363) (lf 3244363))) (node (node (lf 5972959255) (lf 15301640232) (lf 5972959255) (lf 5972959255)) (node (lf 5570617411) (lf 1117015860944126048) (lf 5570617411) (lf 5570617411)) (node (lf 136355080077512) (lf 891813891356016662) (lf 136355080077512) (lf 136355080077512)) (lf 3416479)) (node (node (lf 6644097059) (lf 136350985551916) (lf 6644097059) (lf 6644097059)) (node (lf 1679437) (lf 972859988789870600) (lf 1679437) (lf 1679437)) (node (lf 16712130791) (lf 15570763808) (lf 16712130791) (lf 16712130791)) (lf 105562176667712)) (node (node (lf 11068532857727317475340) (lf 109963377180726) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728659) (lf 999907975236206600) (lf 1728659) (lf 1728659)) (node (lf 3424537) (lf 7674737338654227218470) (lf 3424537) (lf 3424537)) (lf 7527046286976412385308))))))
set_option maxRecDepth 524288 in
private def p26322 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6030807486e7019c1b9432b809e0caa197c04f065d071602681c4838701340e140eb809603aa1b8c06706e101de030807687270f5c1c9426d8ade09b2135c56f04d509be2b7826e84d315bc134458b8ad6162a225c5af0895111e2d784468b1f15ac2c744b78ada12da259c56d096512d62b684b48d2f1bbc34b46b58dde1afa348c6ef0d21188e37786228bff1bbc2ff46ad8dde1ad2341c6ff0dc919ee37f86828c631bfc318460f8dfe183a2e7c6e70b9d185e37386168bdf1bdc2f745c98dee1722330c6f70cf5197e330865e8c8f198432346378cc218da313c6610c4d184e33086128c07198430146ab8d5a1aaa34fc6ad0d3d1a4e35686928d0f1ab434346798d5a19e2364c6db0d911b0636d86c08d0b1b6c34246b78db61ada2e9c7090ba50c0e38483028d871c2436146bb8e121aea32ac6550da119b632a866c8c2b1b3c30a45cd8df21732333c6f90ccd16de38385b68dfb1c142db46e58dfa16da36fc7030b6d198e38085b68ab71b942ad45d38dbe156a181c663060500262e980088b9f173c00445cd8b9a00222e4c5c900113d862d78f609e6315fc7984f0980863c22046c0690119022603480888393014c0e4437780de0dda1bdc06f06f5073602981cc8397014c0e541cf80a6073a0f6c06d03d90cde02a833681eb014407a408780d2021a042c0690109022e034808a81df01440774ecf80d63b3a090c06b02410ce602a83388677015419d4ef5860a3bd20e8c05303a13e5629085be9f27129c18740ed80a203b27c8c1ff0c8a18d636d86348c7708ac05982dd048918a631d86289f1f17141638ed69f1b14941cf433d80aa0cf230ec5a108710bde30e86e70c9d0bbe17b85bb05dd3e2e0d08ede9f1302542fac09708d5023e2fa808e9f0f14ac5184f8581760efc0514f8381760f0405145cb8b9601e27c0c66f0bb93dfe36e86610cbe0b8a33ec6f90cf93df603680a286f301bc1bc437d80de0df27bdc34f07b53de604b824c9eef0f042354f75812e09427b9c3c90a7517e62fc808e9ee302541264f6f847a08fc46345ef8bde023a0dbc1b703851b8637f86e10ab51a8e02180e48ca31b3c328462d8d4618b27b6c0c71ed503c602880f09ed701440b080ee8cd31b9c3344f698306088233bc0c71e71194e32a86768c17194c351860a8b97172c0474209808208247b3c183035917c62f8808e9ecb3d541714f6385060bd279fc0431e7d3d8622683f708b6111a7afc45b15ed079e03281e69ebb08ec1714f5b843a088c05b82509eb302541284f578b420ab2345c68b0caa17b22f5c62d0d4617aa7aac6ed0cb13d4e2c58f518b6e1bac37f86fc9e9f1914312c6db0c493d3602880c701e11a6637f86989e9713bc25f4f4984820b7a376c6ef0dd917de2fb808e9e8f15bc07b826a9e8b0f0c29d4f3f830206b279cc05102be3ce279ec0a10a753b8e0b1846a8bbf1b9c2ef40f380a203ca33ac04b011e3cfc075461f8ade09a4793858a8bcb1be42f246198ab616dc77186de8ba3156c79e86b082930524093808f00ee172e2f786f70bc5000e30c861f0b9617442ee8675000517ce2f9808e8007000c02e46738dce19ca7a1c075048a179431dc6f90c753d0603783bd014517ee37385fa9e7f17ec37385f28007000c19646058df21812340c3c708d519be37b866e8c131824367868081db031c0764f3d8e121b7a779c06f1de53cee2e8861e8d8b1bfc3624f39850a03b279bc0b7049906de30f808f0ba217da0d7c1af002206da31cc245011e18e437b85ee9e6b014c0c081c89e67014c0c081ca8db315142ebc5d70db11bee261864b8026009c0d645db8df616da0c6c5db0c95062e0c5818d0ad13cc621a8f2f89e6168a796c45502d61202795c07b074d3ca62b985889e4f1bac320c6ff0c81175637685d51e3f196416f44158af20c9420a44838b6e120c78f86fc9e4b16042e182a10b4d176635585d90cba0b82791c17105c1192638486489e4311341208eec9e3f1bfc3534ef784d6190e2db8ef70c851b8e07482788d2f1b8c2ad460d8d2e1c2430646018bb2180278ec05b084a2dfa78dc7090d2d1a36384868c9e330ae415d826503d93c5e37786429e2b15f421080e9082d3c4e290839e9e2310cc2e085a29e1f0c5c00486650dee17221f9c58908fe1bb437786a887d70fac04b83f2830b06140c182bc9e1b0af4785c06d030607b2784c0cb01c90dd618283749e0f01bc1e2830506f916ae2e085aa9e0b039401181b29e070b0c15e4f01812a025c2314eff858e16fa19ac05506693bf626884d90ad13bee04d809f00513be62db86b51def1bbc3804187830a061c2b44ef580aa0f1419a4ef3878e0df2778c0550b4615fc19e44658afe16a21bac06f078a0dd2230c46501421182777c3c108cd3bb62db82df0dfa1bfc32b458d8aee10b42c64eeb859616fa774c2c90b7d3b9e22785af06de14442228ee58b6e1a5c771c7090df53b862d7851106de141a76fc56b0b1612d476ec6eb0d671bfc3594edb8b5e113c28f81fb1db316dc31a86db0e053b5e29285be9dab16bc227836f08953b4e1f083e901453b462b58575084e1632767c0d502413b362b585770b193b2e1fe83ff00513b2628c823f0a9107460c481d09d8f11342d7845b07ee11121c9c51708a60e4a762c23f0a3207ea2c4c56b0b112aae1ea83d91555) (ReplayFast.packedGroup 6 0x433c150872d0ede016c0dd87870f5e15fc27990b8a19f1eac3bf90cf00a205c466650cf9a5e1dfc3d5817102023682674c05100a6381c5e0810119d14336120877ea18b34bc86190c4a197014402a809f01260fc47598d251d320d2c864c4110f0d4316028805500a639c47368e5f1a0e37cc20890c50afe1604863c7af0ede06ec39650c59ce2015472f80511a0e10442d385c30efe3e9c39682411c4d430e04f809d08d143065f280ff16e934be04f809d08d234ba84ccc8921322d7402890bf81ee2dd284cc051172e322664480fd020631d2644cc8901f2330a6d2cb7d01ee2d8a697c435213216846979097181534be6d28d2ea13310d484c50bd81fa35f26d2c0fd1b4942ee0288b8121762e92697c0511a5d42ee07b8b66a17314ec27550b780aa397a85ac1d317b13fc61658ff0a1671dcc0b8876aa163190413550af8f1605c43bc4c7b81fa040c63d50ad8f5605c43bf50a585424292855c0e90f0d42a60498250a14f01540288cff17be03f46bb50a58e5a03a439050a383ae07546da50a18eda06ec3c7509f8a46131284ec05500a61294274509b83ae387a84cce6d212f027c04983f0a12b08a40db40038006070a849c5630ace0642848c25f211f0b0c15c508d82b203ba845c2fb06860caa33fc855083e2192334c6690cfd35c66b88d6583ae3592844c0970a79421e0c581c8a10b0b142df4115844e04520aac30d0ad103ae0aa80eaa1070f9c24850818dbe1b24281469d8d921a727f9c0ef053d18361608ff2826b183409a50798a3641e277fc5c51dfd41fe2c084fb0b4541f621a8402a0f712642595079862a12ca83bd0770d6e12d42a685570b163c9c13650778c8a1bc413690758a9e162a839c5b905e941c636a8548a0df16f40a18141007e022282fc4a520bd1a1e2dc83a70912100a1c9c4530d0e0e4a836c52b093e140a110c2cb0a4a020c110506b8a3a067c11d82009cc708dc2a24e579cae2fac1a28e62a0d32edc6f483451bd5419e2e185a4a0cb198c831cf1704d131867098c6103e638a282dc45b20b5418621985a6a0bf13c425e46198af6127c30c505d833e12da82dc0e91a0d41661648142a0af4004240505587c6124a829c36f1d8d414611b81fca09f09ac826c6470dea1622825c50b0b7d412629185bea08f14347a95045896a410e35b8644a083095406e826aa07f09541354c19990a049c60c503d8aee3d4e2b58f52a0770b24818503986de140a81bc499096940d61b784448dc715f4371503386de1422818c06900d6050a817c6df0bae150a36cc6d90dbd40b636f86b7096540ae3648504a053003400f81b2a04f3f1c28250258a2e1bf280fc647203d0e8e1f883a2a047024412650218d661a0c2a884b4a03f1bd42c5501d8312072a80dc5bb04ca40662b4818f0579405e34c86a7090117de03282270bed021e7ef82cb010d405623483ef812a0fba6ccc04d02ee172223ec0a901662d02239c47308fa302a6cbcd991d5611d46cb4d9988e211f46cc50139ca20d3c7355011879a0cea760c5151fdd38267608e0909923a7a807cedd0b1540367a88ecc9ddb08fc776500b9f7a1412804c545200f175c37850058b82400e15185a68bd711041b8411583e604520a8c353069e344a08ac0750bd6079a061c15101860452800c6ab0df93ffe25586298b0615a2122c227048a18a40f34ffd82b2033c07a4fe5878a3f927fdc2cd1ff3078c15b4ff7816e02227facf170cb13fce168825f056d3fc604181469f070be47c184929fdf125c25a4fed8d761ac27f5c5c30b7d3fa630786a69fcf158c25e4fe5860a0cda7f1c56f0dbd3f8636f85d70a913f7e05c80889fbb095432382689fb7143c7df45078a26176c36185069fb317142454fd78d8618ba7eac6a708fd3f4e1eb851707293f4607184089f9f12a425380289f9b08fc0fe4fcb858616fa7e4c43108053f1e36486de9f8b16dc2a585889f870b042df4fc18d0a1a727dfc06700ca3eda7dec6ed0d8d3eee7a885889f733d8434d86ed0b113ede24c85089f6b003c0d64fb3808606ca7d8c32d1f02017229cc3c30a713ebe29283a49f5b025c29d4fab815600e41c680788bbb177402e4e9582be03ba749c0bb04990ebe74a83af07723a4a74acea7075a3a527d4c309060e15a27d3c0bb04a13e9601180e49f470bac2df4f9d85b20b147ce4fa1842a16fa7cfc15302293e7612f82bc9f07058c7c14f9b85f60caa149c3cf0a790a36149828d0ad13e661e5833c9f2f0f2c19d4f8587960cd237cc1f50df107a601680a503d13dee1c680769e870efc19a4f0584d2190432b82de8e13135419e47078432085c2df42e985d216fa333c66706351c160c281ac8e0700640d647018ba618fa10fc2fb0659086e10f85bd04351a4e28a86828ab71a4c2ad46ff82be03ca37cc03702f207a603a85eb03d10b862db865f05c11bde324863e8ddf08a40e980a9006e07dc37246878d0e1bf2373c0c701dd0a7619f8438852b0a542b0829c8dcb01847a145cb80c2172a0dbc04d036d052605381488007013c00146db81623dea368c0431e091b3e02a8f848d7f010c0d6405d80920172283c5ad0a0d14262d685088a0b16b428245038b5a140a224c5af089111162d78444822b018c08a41c1809a070203cc06100f107a603281e8822f018c08b411980c60462196c04f0659)) (q (ReplayFast.packedGroup 6 0x1cb2239c05108e636245ba8bd717c9362602a80511b1239740808cfe9b1301441a590a497ff01545ff8d8906960d247354d899cba0d4c72d427784ee30441a38c0c88e709cc23982ed2151361e74183511d3d360e1a2834b1d1911ce22c848f08e509de1a5827688e70cfc84b84731a3a1e2c0288ba318122dfc23a84130f55347602883490696366a239c33f212e0154239878b21c23a5a239c45900aa01445ce8bfd08e62de420787aa84ef0d2475a427384e609dc68e834b068a01446c380fd1a2535ce00b800b0596039225bd043096d35961a48e869a3b09dc139805100aa437c13b8351196301546c1805500a203f46874723847e1c8a653c01700160392602cc0906822fca5f8c34706862fc25ffc05517be2f941a38be297af03fc5cb446398020d0c5fb427784e609dc2314bc18126002c6b945f383a64252231c055181e2ffc1a18bf484e7118c139833f0be6329c243848917ce2e9460a85a117822f5c7d390b91f452f060288b810296027c0498017001602cc7ab83ed17ea42b41bf8053178208a402a8bff008e00645b38525073a30140f68b4d07662f2c01c81f30b95329e2f98ca704ee302c1a08bf49957024c1264ca78be6015413b8bfe8be7118c02a80510be60d3c1a28ca71a3203f46c64ca780aa01442438d1d01fa36425b3c09f01260e5c1f645f38be6118a5afc3ed0f97148427f45f380aa01442f983491aca343a2f9c5f31a2203f46c245f3890e345407e8d8888c742bc231833f013e02742f9834908d2432a2f9c09f013a17cc2348c0e88c742bc04f809d00aa17cc2318e9c8f1b153c13545f38f1a0d942f987ca8ce71bac320903e8be7108c3d5430180aa014c70090d71bfd09ce139805506022d7c656430180aa09cc5b08cb105fe121c6578351194d0bfe19f909684e709cc1a28cab04ef027c04e846a84e72d9c19f827306ca1e2c21c8b6484e701445a88b5501fe2d942438b5f16c505fe0bf817d0ba5001626482350be619cc197800506020bfc33a827704e6439e2c490e38ba61ba23c6c46d0f1942b62df82c901c91e361b2878d2159436e322862503b942de85b85bea15b0d941ec90ad067e027c04983f108723022863c4990a1e12d285ad0b5178519e633c86f2a18713fc27e84a5098542e604984ff0a46093285bc0e521670b2415650ada15a42be19f8365087142b6856834b068a0f6419f809f01260fc47434d9b9a4603f46cd50ad86ca1e341ec833f013e024c02a83f11d2d13ae320826e89cf13ac2ae84e6a157425c7d850a799fa03f46ba50a59a0a03f46bd4fb19cb6393e1a28e4e9ae704fc0424d6581fa360a5a9c05500a2331c07c8c8c8f1b10a420e87b28f0f149404183a68f03027417282d88edf1bac3b6c64104d11c863908b551676049c5a947218e422d040948b868e4304ac0928b3e86cb1dbc1b287870b421c843b683490ee70d045ee476d8b42429a3b5d09d17bd1c861b287870b2a168402980510e421cc612f829a8e431dcc04983650f0e16843b684f304a21cc485987210ed635aa398c05300a21cc43bf87230f0203a40dd8ce08e63014c028878d215a05c4074873119c11e3602980511ab6330c07490c68edb02743b983650f0e16840298051215e1db46ad8cc304ea0b646b947878ee60d94029878721563ec407e80f9086a1de43ad87270f1a09bc32086571aca0b8a7d8c7870ee60d94852809f013a01442348ccc800f001c0008fb0a157027404f90ab08d22e92855c7870ee60d94852c435215d1e1e04e876f013e11a43c3509f864a30023c6c193034206743c6909f0e91417628e905c96bf01545af8349069e329a5afc05516c20d045af509980a242623b9c3650ee616843b7809f013a10d42348797216e0d245f3509d86920d3c72550678a2a415a3b9c3650f1e10d43b9478f8b020a8483347738ede1dcc3c7909d06920d045fb50a181ee2e9a84ec05518020154028805b214a347a3c3c0550f0e3a8a3c7c76f218642dc3c3c34918291dce3b680512156014c675875b00a2002c00c872703761e3c2bf909d0f1a06cc0d08cda86cb1dbc1e8805500a2428487190e91e4a1dcc1b2876d21861e1c0748d288ee7436c8748f2521c642843b7805300a2439c3b690b90ee642ac67350e789ea42e686d90e72142002c00c81b319d2075485c50dba1c6436c3b750e9a1ce438c850876f07a2015486d90e906ca42bc8618da0a1d3024c005801919d207540eb90b9036613d485782511add439e85090c3181d438e850876f2186438a872c24117a9438e02a8c0f06923a72870c05500a20d2486fcd1b21bb03f46c750db87a201541af8726a1b304040848cbea1431dbc3c583d100aa0d7a782c2551e09378612082e28ee713bc85083d90ee5334e2088cd29b5336a40ec8de0a1af0154029834706a62eea86ac70104d1428627784f521411dae120876aa1a7074c0ea8bd4a1a33b04867d04304d1431617d8316a1730144697ccd9176603f46aa4ce980a601445df87c799ce03f46b0478b8f161eac21587868f171084212878a8ee71dcc0dd87c68edf430c6978ce900a234a43b787af01fa3682674cd2f0ede33a43d7805102123332398c7730f8e06ec3984ce99a5e1dbc08087af80aa01446078b8108222ffa3b7cd2f0ede303c0288b8101fe2e923b7cd2f218a33a402a809f00a6) (ReplayFast.packedGroup 6 0xd0c5bb4005800a006c13b82ff017d001600d8277000a00d41a280510206331201ac157090e014400d877b04ee00145b68b8117fe0cbc3168047055e00d459e404787720144049800b010e04f45bb837f07322dac17d8b7b0182049422083710c12045a01ac0510036055c13b877b090e2e045ff83b916da001419f8035014e04ac5c1805100a62dc40238b4716e608a42f885e50e0601d45b781ef072d0cbe2de8760853b179c30b81a682af006c13b80bf80a22c6c1a283491a21006e00280f90f5a001405f877b04ee035c07b829d065e19d419f809f003612242438ba5169e104c5ca87a7174e17e42df8679170e11045cf837707322d0423e8156853b0a7433ac5a1174d055e0298b930452018431684872176055c1dc84130cea09c413a8781173117ce0bb85f28bab17542c74b3fa0021212316c4890b7d0abe031806100ca18b459f82af168518b603180670126002c09e808707322e2a2fbc1e70c5a17da5a7c33f174e2d1e2d08fa721721eaa3d6c00501f2001407d87ac96770b8c24287b38d5619723d6c00501ee2e8a3bfc55f0ace0a7a3bdc0050e9f035c84c474b9eaa163a381c1f700e9187611f82e284ef001413b861d01ae2d4a30ec2770206001209ec093001604f416180848b9707546db439780161c0a13bc055000a01445bc80f7173909ce25e80578ac61022002c33f013e024c00283f100ae01541398bdf17ba0d045f1427380ae09cc13b432f80aa2e6c5d08341173909de02a8c0117ee0d04606427384ee1874002c05704ee09cc02a8005065e2e745cd8459067e2e9c2d08397172a42a43d987aa872f01441cb8b6d08262d545d385a109120cfc2fc85bf16ce172c59d8c048bf311643d9439786822e82197c00500ae2e5a002c77f00ae09dc139833f00aa053c0028b5d17be2f741dc834105f62f8c1978397168a172c3a743978bda027c049804700c2029c01c85f9046608b41f68bdb178a0dfc03b812705662e22197c05517be01445ba84130772027c329832f098e132429e8bea800b1dfc02b827704e60cfc02a800516c230043d6805517de2d3c5a38039014e053c22c874b09120e5c2df474b80aa2d1c5f7849117f616e42e2838d16ce0e9c854877b044a2f4411f874a969f168422c85cb0e9e12442dc8b6721851d3e2448c210b7d172e6b98bc0872f027c0498055008e00641f6837f0a4a0e5c0f68bf9178e0ed411685cb03e609345e84005867e09dc02b827316be11642dc849118421d3c0a7805117ae2e0c5a780a70009308604f8093073a0fb25ebc277086609cc22c8b5f067e1eca5afc27304ee015c3a785bf0912366c58dc05116ee2c661a08b7c8f6716e45af8490800b018413b805704e6104c21983b90efe106c0238b1916362fdc1a08c0d091216fc28587b3000a1f2e2c790070a851d8619f805116ee0d045be8b83091216843e5474f80a21d3c5a88b83194e1684859474f8e9e1d845b487ad858a329a3b0c5bd001600642d081ad1dfe0ab23a7c4130b7a0cfc5eb85bd16d22ed42628d730e9e1d840d187ac980b0b0c3a74b3b858a329c5ab81f716751dfe02b8277067e0154029801700162eec5db8b5917720d045de8bc30912168461087ca80af0154029805100ae1dfc67280fd1ab91f2e5af85be8eff015c13b87cb0efe30142448c7718f2014402a80fd19fd31e62448055002e002c63c8cb30b7e039421990b298f3122402a8051191603f463c4c8b8b42005c00590b698ef015400b800b191a16fc610c2c501c9301617f877f8f961dfc1a7805704ee0cfc02a8e5b195a3a6c5b38bd78b42430a5b3c5a100320ab435f8eff08711f2e3e5877f00660d3c02b8273067e027c049805500a2011c00c8fb119fe2d9c0ab83ed1cb235dc1bf8525073a0ed405681ed18be383c11685cb03e6093470f47cb80ae015402887cb1a3e03f46c947cb84ee09cc19f85a10f962d7e04f809316bd1f2e2dc8459092210e203cc1f700f11dfe02b8cb08c3b168414e4149894a12f209dc6f10b1d015e0288345214e016c1a4834504e6014402b8bd71a21015e1a2805100ae31dc07e8c8a80af09dc30e8489180a015c1a28273002e002c09d841301fa05242df8d7301ca32ac3a782c91ada08fc3bf414984ee0d1407e8d8b0b42301419f87ca82770dfc1dc833f00a2345c66285a10f9601440298ce3008e005c00585bf1ae603945e08cab027630846798cbb00c208a40a4461d86920d1413b833f00a234746c280fd0c3a345a6c2d0971b09347619f80552155301619f83450692027c0498051180a0fb46884c0580b62f5c1394bff80a2053c0ab8b6c8f570bb47d14679813a005c162812086ab19e41aa478b8c8e09ba239c47317be0d44725447386960d0c5ee43018aea162213bc27308e636345ff83010f5630143d5827708b20cfc2068d1d0f151eae02a845900a22fec5fe8b79180211c420787ab1a3b122c2ce842f0f650c0602a80511a3a0c0474f83531a3238d42078dfe9d3f015474b834f1cfd36360288d8d1d3e0d141a58d1304e6366c74fcd8d00aa014474f8d1b06a2343a74fcd8d00aa040486e4e878b163c9c1354dff83ae1cb26c6c2ff04e601540288d8d17fa2dfc6cdc4130f6d3636139847308b201540288d9b17a22de42078d8d091d366e20687b69b1b1714866872c9b1317142474bd78826))) (q (q (ReplayFast.packedGroup 6 0x170c7e150ad8c1a0b44856514f81ba09ba8a6c45508a621328a5c51912f9452622d8adca28f190434751458d361a4478a513f8a2e14644a7513b96022bbc89d897d0a3216bc2b78369227d450e348869aa28315dc518513f8dfa1a7c7638adca27b107c56e513b889a2bba89cc57520ed3c16526896315ce286c11f81a31e09448620485210aca12a4186911f06fa032405083bd2242048289ac30b061a102420180d7083644d42858b87970e152c2a9904ea26b130c0c991308edb3b7c37585570ed92bd64b58af5034614645a080d7226944de2a790cea26b102c20d8acb197615d42ab8edea26700fc042513197b6163a099c16b026544be4be851d161518462b786110c263c5c2db855304d52dae22a8b6aa25b0fdc222511183464442895c1a303422212894c13d1fe52b8e2c184ad0ad121ae0d181a1111521864308ae308a221aa430c44d08aa21824e7c9b5089e273a893c13d056d44562b1855f222944964ea844d13bd448e03f83a6a2430e9c09c8408a23f07b415e511da23a205422889cea23b113422a8812970f15ac5c34a49949211342298aa294932ab42278ae4947b447451e844f1491447622684531475220e0d18882a23715d45625119889a1fba88bc5730aea2b6288ac1c709d9444e2b58fba8f1b15ac3318f170806102420d80d70f1a41da888c6631e2e1e04136510f81ae40fa886c96f033a23da885c45310cd2e1e83b86630a9e2e1a884c5731569441e0ce88eea20b067c44d45f3816617ca881c4570fe143fe87f8aad2203115c43650ff88a6115442750fd95ee114c55950fba1f626d422b8814a1f7114c22a880ea1f3010c2044fdd8ade3f7287bc25f0b0215a287acf1721492e7e5cf81eca01f143c807907aa1e715cc2ba8ad690f7068c0d0887aa1e33be483d4b9f89522e7a877c64721dd439e12a90e6a1df153c13450ed83c6088a875c02703d9190e5778b0b12fa425c2d78642a1d324b4074895ea0cb15bc83250e184be18341688581054204f414b50df8342223286ec6bb0dd1435e24b85731dbd433612a857b0ba5432e821826ea177097c85cc583053542de32f8f5ca16719642ff8110a15f068c3b7c76f1d99190e28e8642a15b04f438150ab8346429612a826882ab0c2c0aa478b8f1616da4a6c50f129942662898511121d3f767ee85b6a12f25f451881a31b354256160825f05a20ae2557caaf0a3a146c4a74aaf92e6147c557494d8a2614444a6500d8b5a26fc4c88511201942361de8376a10301c411250778ade3eea836c25f1ffd405677c84b48edf09543b750138b5a1264287908081ab0c2c06a8efb06f9401e1de840307fa0df2800c3bd07e13fa62cd835d08713f5607080289f8f15d47dfc577143116362c689909f6f0df41de83a69f6305ac4184a7f885a10bc53f4fa381420b627bdc2c71fd53d9636386ad20f53d5620d84029e7315ac2b689e29e3b00143cb4795800a1e523c8c0050f213a7e86184c49c2715d45a347b38f660b8a707c6991fa9357628a8b609917277c4f389af0a1a14ac3d68d5d191537fe79489e69b53035c1354d9b84aa09b26c6c3e50145361e2e085be9b0b3d942c44d838aea2b526b9c50f1f6d35b62ac82689abb1b0c3694d1d8236050a689c30d06f933fe34e844a890f15cc24387ac99e70a64671c159019e0482662c6ab090932ee3b7858e99631a0c33186eb1e2e1e342c54cad89de12946104cab82da04da653c4970a2a40b20a4c4ef029132362d08b9699170f642a14c7789de1e3c63b4c79893201e263bc1c909cd30862bf84e2980b3c5c1374bff8c7e09a25fcc0e91e391d2e3a582e297b713ac3754bd79fea0b8a5e3d01317c92f1600981b297830c942654b9f8306130a5cec589173715d44e64b9989da139427983348ce719cc7664b8b8356130a5c3cf1704d52e060c9826e8eb700143ad4b7b84823f825b5c16d090a3fa40994b678a2a2c225b0cf510b1d2d7e2bb899096a73b344c84b4f8b5a27a25a3c41f1f752d0e0b68b3e8dcb02a43724115815204525a0c51520ed2cf61e090148cf308bc16740798a2a19e201bc03700f12c6e6c18d86900f02ac7bd41578756055a05fc15d017d1fe6067908c8f5b1434836458d8ad6163201ac4d300691e6622684530f311d862dc87608f4f0f5c23f478181ae1022283c7690a0e1f723bdc1a303fd1d86218848a8a0f142c3b085070ef63efc3ac85230fa91dee28585ad0ade3f1a283c5ad0ade019c032850700ce01840328ed903fa150436f868507291d863b085210f451d863ea850b0ef61d84292879f1f7e126436386ad0cf21caa3bdc50b00ca01840d181ff0c663c5c31b856f04d2154c2db47618a161d547df84990d8e1ab433c871c8e07097c14b4679834212d233ac4030abe169a304c4030abe168a2fcc6c50daa15122f8c19f0a3a3fba2e5c023001e06ca243cfbd0b1111f62a490070b1d000e0578002800f02e40454003800e000a1cbce691cf6140470943718a1a145c28a8aae865f32245f242ff951a14ac54742af8b0612942714277895a00a20abc2fd07020dc209ec18903d9045e6d481d70b9502fe1e38466814f033c79c4087810e029c3fc81a1100d029e0ce819f102d021e3f187f303461f9201ac55d0ac6006e0c581ca800b0144002801b04ee00d41a58047868a344a01ac05116fe) (ReplayFast.packedGroup 6 0x406e89f8dff969e2d862b58b60980b0b142908dff180a12f42628565094e452a602c30b0b8e37fc8aa8403087217e40718521058a0d741cf83a7180a443409c85850986406c0d651558a420b142b1856707fa130c8a5cf0d027218626ffc521017e0b1420584090872106c1fa85630ace17e426184bd1e1a0d74089839f06d227ac8928dff0dd6275434c844aa293147c4dd513f88a611344d9513b85720aec0368fc4a26b01ac03682ba9a4303a46904ac388422b0a875c2c51f8a00a47f9c11d223d29ce213842f14e507f611f81fc9f8b099413380288f4f114c3d347998f32141a656c521094e32b403486189def15bc77b4fb787ae3eda7dfc45b1dcd3ede1b786848f7716bc2d68a1a8e0b1bd47e246199f6e0e9222fc3a508bb02e41f8443d8aea15dc50743958bb63c6c76a40bf88c202fa0c6c43509ea182205fc0bf02ff14348a540bf887a0e5405f870514921eec5518af1158a0f5c2108aef0b5a15bc4b386fd0d5616dc0c68647158a176c3e18b3f08fe117422f817102de293c8708a1d04aa15f4074827904f6351c134823302fe18640ce81b68f7715bc1628fbf0836102c0718ff30836100c2b183f50b5e176c78d8421153a2b7c3db87bb1daa3b2c2158113030a29e427a84c09fe7108456e4fbf8b5e15bc36f86fd0d921aac7df8ff321d62a741b78adf0b860f5c3d68ad909de3cc41f58ea8a1d716bc2ed8f1b0cc61a4422d8ec707ee3d841b78113212a3c545054ff38b5e15bc7f98a9d148e257c11f83d71fc13fce2d785db1e36116c763905706de05c45204fbf95720f5c89a4705872a02fc1628521074a1c147f9844d0b5e148478983d10ade0b1437e8b3f0d5643ac22d8fbf1fd62b7a7dfc171148d1c1603f8069061614841628af10f821c125cfc41f085229e21cad13b173e29241ca468588b6383c7634395885a16b41ca911b20ed0e5621685ad058a3efc54e836f0ade1b7c34283d7072a01c489f81469f7f16b489c4b9f8a4202fc1d285870616171c8a4913b0b5a15bc33186ed1da2161c18585c70a4210b45cf8fbf2225452603f80690a4210b422687c1195a2e7c2618a1d03261dba89fc0d7170d44ee577844d22c215bc33186ed1da22b7289ad14908fd448628691568e0b32b463b84c302721c12875c2c50a423c4c1d283d108fe3fce20d84030816158c2b381391e1a130a7eac50d227d3c6620d840a9a8f0fd42ac9162887b2c044b785130b5a2b9405f856f058a351c5818acf07ee10f45248aad0dbe16dc2ed836f0d92191c78d844b0f5a044c57e84a509de13040c98f0d1a97094c134443d960225bc28985ad0a420c2c78983a5029231dc1e8853715fa04e4295843c9a8f02fc6a38a4912de2c042d6856f0a26198c3768ed1159d351e2c387cd0fa2148418583a50b8e01fc5cf8cad144e130c12a857721d53496168825f1fe532b62b184a9094e3f54204443f833a09a221ed02f087e3abc21e8d46887f10ec21f8d4a98ef102c204859b1fcd2e061fa8402968f1b5c376858a88cf035c5c040ed89d213941e68334817f0b1403780ed078e02fc233862f82c63c622fcc52120bd0c2e290908481db18bc2fc8b470f1a0de41bd80a1077a0c2c186840921ee03b44b3895f21d2254c22d83d71a492d1e2fc862f058a25fc4b3844d168e3014496857712ce0da42c586eb0d323b1c4af4b4792fe171c2df8521226a0dea2fcc62f1e0e44ec2d6856f06d2144c2fc878d06f20f246568a4918ed1e361628521221a16fc25e859b200e100c20583a7027245522fcd13b0c5e17e428982c50b5a15bc1b4878d0b6e176c3238f1b22423b1c5788a1d0aee2d1a890d12106f60c2c20480d7207e2862890c2c50a4244342618193214a28623c6c44d14922bc48908a1c8bf3144c78385ad0ade0da4602878d1ee632b42fc8c778dbe176c3648f1b0f5a2bac7638ad88bf33c1c656851306d211345278aeb047e14ac2fc87ac8f1b301428982c50b5a15bc1b485c70b7e14841bd830b20da459436f86c90f1a1eb4588462f92de44ec3178c051e0e0b142d6856f06d2144c8af86df0d9245b47f5852106f20dec1e4802718ee45a28b6c56f0b5a198c3768b03144e45ae2bb858aa2c736a4204515fa27618bc162915f22c63faa8afd13b0c5e30141628b031492289c890c5770a42443412a84c321d7064c30f4c058c1a3014875837aa21b158c8904c058a422e7e5cf860c8c5f25bc52a910d180a16b42b785130b6e191c8528a270b5a15bc28986df0c6a3b140f185db1e3616dc32382c506d2097c31782bd04da044c2ac844b15c93016162916514aa443460251298b02097c78fc2c5225107f616286330cb20b7c16682b7028e078c03881fc980b3c7c8af80d7180a0da436387ad14922bf42908148a2bf144c8b38f17214a289a78fc2c504be18bc78f82b703c63b14831cc050c653c7e1668c05047e3c7a317c25f0a260b141b480d722ce457c15b81e31d8a18bc36185090aae418a8afc2c5059a457a8b4c7ad15f9457e06b823f0a26051c038915f0401459e11f82c50c6608040388146a2cb171c2df91638a4229228b0c5af15dd457e31a865b05bd45768528a1aa2b7067485251598aee41da308c6830cae0b8a09bc16d0c2204da8abc51912f544a615c82b70236047489451558ac6159c1858f0d06f6454e29084c2a2a3)) (q (ReplayFast.packedGroup 6 0x289c5678b3f13bd2e661a08418967f068c12a83f70e0315f438090a4966f233c22788e4955f01fc0a349fb834627ea0c7c18f21c202fc5578fbb15aa2ba4585897713ca28ac1fb845b089a144c2b786830d1f1a3c78a48838342220a557caaf031e43842e18fc30a162cdc2268aef12ce287424c81a304aa2cfa59bcfbb166d2cfe13486450d6e2e6259bc56d0b861a0c36f86630d1e1a9c35b8b3f166e0fdc22d84211e2a11fc49683d9034627fc7608f3114592cde4af8b3714312cfe4b38a1d166f068c87a4aaf8ada063c8708b4f139a27a428789d5224a0fdc341868f233129767fe80f10046099c88f49fba1be246a0c7c0bf031e27ec5748ab316162b544f283f708b615bc77349fb817e063c4a68fbb14ba27ec2b68b3712a625f4557895e966f08fc226856d22b927ee05f818f14ba25342b68fbb149227ea52ec56d1482291c5278aaf14b927ee5628aa302e210844a0c3d7167d063e05f912f031d190e34186570c39063e32180bf1f76063c0898ad515d23d84226869f0dfa15bc4f24643831e15b40898fbb166e190c4a089fb089a2bbc24c8171047e0b8c32b86b3173301e447649fb9f7627ea59bc95f12ce24ec210844d1ec2116c0b8901693f71a0c32b81710c3925065278a47089a3b92348c1a31f21063e05f912f017e063c4f2856f1f762cda0c7c0bf234e063c88680d704be094c2b38fbb0c8641f43484643939a108432146919f763bdc2268a4f1282259a321c56d1f6e267c892817120cd063e05f912f031e443406b82c505720b3405f86430b021a42321c18f221a0b1415e813d1e1a11847dd80bf20321004321905b13f5063e05f91a7031e100c16282b9057a063c0a18071203215fc88680d7059a078c2308fbb0b2a2e642b68f04973314dc7db89e923563b0a0c7c0bf234e02fc23082c505720b34886911f004e1004321856d0abe063c5cc80d7057a078c7dd90b720fe16e430c80711e0942de2b682c5057a078c7dd814300e2418c8d2897912fa14ac7904b998a6e31dc7db89e923563afa0c7c56d221a035c16282b9059a447c15e818f027a078c01380231e1a11847dd80ed13f62e64050917f01de0a6c0a1859d00e216fc2858f049e4312642824b998a762e624fdc24b18ee3edc6078e411bae381c0ea8891047e21da321d10d058a100406b82b9059a0af40f18fbb017e46a432183dd073e0e8428580711e4227ec82dc56f166f29644bb8ae9216e23fa4fdc461138a3edc4fd8421166d3c867dd856d13f63c16831888d12ce3c8449d49fb9f76416a321d10d058a447c013855f07ea035c15c82cd057a063c09e81e3003202fc4fd853b05ae057c5cc814300e2190c348c9e514b228ac12a919c8c87469c2b6869113d23c1422686428d23118434850638346418c0ff51a58d8e1b2478b86df04d6113412a8a1ca0b7267c48d91251dd91a4624c82a30d22141482d91aaa0870684821505ba34a24b44af905b12cd46960d181ff234a40da8d5c52b13cd1a4636386cd0d5a197c81b86911e4621ea348c6c70d2246628d4cf07200e0d7a80cd019223d44be286912ea34f143c89750f18b5a43c28d2c6370d7145760b88610a08742945ebd043206d25060d1823f12820f6476486d50d66190481b915c928325040b88bd6a34716bc2d68962a34309540d190cfa19e40da7bfcf7f0a91467e2d785ad15cd42de22690b6998b05c4662502b8dbe1264815519d9e463fd413545fd8c8217f28b3c6ad22cd3b967728f60a157127c2bd852b037613327dfc3c902aa0df26c6c3dd1b1927ee1be8f7d00f60f941d0494193f642ac4a04aaf87ee3efa4a6c94d155d45161fb845b228a3d828cdcfa9067946664e689911f6e3c527dcc5751f71465e120847ca32b034c0785193848224ba8a1d1431d8d42de0b890b70b6d46461e38378a31f08f42a4518d847a15128c5c3bd06f1462611e847c8db308fc36c44479e36111a82bc17120ad2a862d785ad1541461e1fb845b1e2946160ce88eca30704f4141c283056d46061b787aca2ff0b6415c517d847e1512369c6bb0da545ee2958afca2f316b4589517784aa3bda8bac1790b9e18ac0f35173894a13028b8cf611daa2b728b0c17105c545262d69158a13342648a489168c5312943144fbb8b5a4582382c7050c8e09a42a9854f1f7545be8b785110a26252a8b7caa90a3e25aa805d00b0b153e467c88268a2471484891516d8a42004c03f8618a2d308f40fd516584760b7a20acb9d0dd2279c4d789cd0d1a1052317c0990c5d0e8e034806f0122026c1d1401580d6005489d51639f8a0ada8afc06b003e447a645c44d1915455e2bb8573145945561eb83d91341406e20f89a29c1f274c20f89c099173d8422d8e0e980b0384204478d893e14ac282418d8872100a05fcc05017e277c3c6841b0806158c63b84f5031a16e425e4c77885610844d149bb880616e47f3478d817e30144ef8fb708c21e3421a84f51d791e3605f8c050f1a277c7db846107d6322c4dd8eb707b231da7dbc9d5195b116c4e649bb937627444e483d708b63ada645c4ef13d227544df836f191531de89f89a113463edc4d2478d8a420c2c3c68c771e260e94071915500f6100c83e83f10b36027c65684bca01b15ac8064c05817e30147ea89eb2296406c4ef514b885a109c4e1510d858a050279bcf3705e9) (ReplayFast.packedGroup 6 0x1a264fd8b408beb02fc34484310eb617d2344c0bf0c5e16e42448ad28beb02fc162915f02362b6c0c78680854b078c5eb41b59b8a2c4c344840b1b8a44bc15281b50d1202fc07185f502261a42517c55f08051a462b68691080517d612f82c50572050c16b8fdf011217d424642a5836a097c7828689058a28bc1528141023603bc1974a2f9b8a0ab2152c0bf225e37140da825f13d61a2406b82a5023604e41e389d3880610ee1fe8618878f16e44e942a5858a0af40a181e300e2418c4bf41b58d12372c1628689225e371415291790ada27ac578886b054e29746e38f0d023606d423583cf078e3c2c51741b59ce2102c6e380d701c609bc0da8647004e16dc1bd843b1ccd1a461fa8d6c854b02fc152869113b611ac04b83df079e093c708ce251cd6150473a4691817e372c152848d07be0f8c4f586911ffa384419a8e1387fa100a708cd051ce239742098ade8d230b1415e814303c61a426e5c5670805371634480bf0b8237142b0825f2005371605f82c51b0e149c2e086891b963712707c0bf058a361c29385c11b9744a416b89d393a6123a6e2c0bf0b820b146c386890a4e18bc247811b13a536c629589789adb2bc41ca8aba8d2301c44bf869104aa28ca5ebc3690a111a2605f84331eca1a2405f843301ae2c4c05f84331eca27ac4358bd695c70b148af8ae297af2f5c1374adb880204e43434ad3858a447c8bf81430022009c04a80a106fa0e7c04446818272124434083a08c5f02fc162917f0c5e2b4a344cb1312fe27ac0d18688945f0a9c6828e751cce38442808a2f01d22b6a65dcdb11b9614046e24bc18932140a57fc56708111a264bf868914bd2bd650e90af13a927460748d048d3b1a744e84aed9976155c09d4ae78b061392569c143143716fc1ce849093c314ac5e049dd8c8e35b24edc2c5023618ba223c4470bb51a268b390368cfb19f4344498f8afe263a4e9c46b07be124a4c7c5c1086e3cba4b2c5c1086e41522e8c5d11d8112ae18a905c831f0f9c1ef80a2817f12ac05f818f15ed1e062138ac6831f12ac0c780bf0f022c244c78965089a2b9a4c7c41f15a5259605f84ab0f022b4c05f818f09561e04584857513c2467c89790768f0312ac05f8781089a2ba23c0c4ab017e1e0428989768f031e042d684ab017e258e56a895b8ad6384a3c0c0bf0956063c586458d9ff60b7a255c18f0956094c12f858d0f02276c57f896b1446068c13486470dea45aa3c0c4ab0ace3d544ad8781093216b42c684ab04be15b44b1892512c2437c1fb895492c7068c3b78a2692b71e042c689dc9257068c09d4781831e2c0c2c6c4ab0ace3d542c6469d943642bc4b1458d8956163434e878104be094c2b3840901ae450482747818d3a16342558567031e3d944bd917915da11343c0469d8b1a27a2347c9af20f226fa2c6c68f0956097c12985670b1a1a744b3842d093216b4380c95f07ee438a34ec4990a1e16b434e844d21ce3b9486a841f14191636255868f093216b412f82530ada2d7c2c689131222242421683f7216d16362558fb704be1a3c0c787010b1a2642380cb5f1c1e419c44c469d8ada4442224c5030d3a1122347c4990b5a12ac12f82530ada063c380892b12ba25942be868e8e03063c2b684ab04a6097c2d684990ace1c040d1850f0812035c5eb826c8e03263c4e5857d13a61a3e22d83f70dc21a3a255c95b0e0212ac0c78aff017e2bd21cac5ad089e0e52442d137096912ae790895b0e02143c24c84ab12aa15d47c5888489573c8424c850f12b61c040d1905b159d09de25582769e431c040c78b0292b73c848a5895a9e431c044ed895b0e02277648a89c30aea3e424adc701031e2772380c701085a256a656c0d70815256e80c8cad220a1c0405f844d0b5e3c844ad912f22713c862b6851d1e41406665691050e02143c22685af20ae143c80c5057a272257a80cc56d1e4132b682b91050e0232b484a81131f722732656c9910e024414656858d939a16341fb9018a0cf143c83350578e0210b44f491051f6e143c22685af0ada415c4cf413b827612d2882c701017e44bc4ea90f595de2b1424c85751f1623b2571cfff15c643aa772c1a30ada3b941fa81a30aee095413486470dea3d542c44f23847e3b2423d82e28f0315b40d186631e2e1e041374701a1ea063c7b28f230e024254089844d0b5e4412380d0f5031e16bc2b68adf13d62c4c4bf8a3307ee12640d182550e013c8e0c790f5089a16bc7b28f230226063c22685af1eca44162b685db1e363d8456f4f238ada0b1415c8a5f059a16dc32f8f22a1eb063c5784edd8a1e3b727dcc41f1f71439e2ba85771419438e2b5891b21be24b2870c23d03c13d9628e850f12f50f6e34583da9e43068c38246618cc2178a09dc6b7027517de7b28f20844f089c2fb4f918a1e3e4476e50df8aee439a86ac1a31db942de8718ecca0cf067c76e505b8aea3b7a6aec56d1ab907ee31a81e303f53b762c48edd206d406678a868d0dd12cfe06b8146831f2cfc0c780bf15ed405e1359147082d3fce11e805b03c12cfe0c78b3f16013e460d191049dcf097c89387029dcb095486a4b3f9dca438424c85ad031e15b45728b3f12dd3b960c78ee522520b3452a896f13be08fc7734f05858a008c7f94ee789320b7c32b86b300f223da772c96f15ca12642d6856d167f)))) (q (q (q (ReplayFast.packedGroup 6 0x14c02887308e1710d478e45dd8f6e1774385869d8fbe1a741b243938a2e0e4a385c7b7013e027423487cd00a20c0437986ab0d3a1f043d78d29089a03f424045dd88421f322b8c7cd0ae210843db45718f6e17742b887de8bbb1d043c185810f9a1ddc028817101d2330c2cc8cca8ae31a742b841bf837e13322b8c7b70e8202743e68571013e015402980511b96160c3eb878308d21d9c3858171000a33346b18d91174a3614073832701f2075c05785dd2261372e3a0809d0b0e1f3404f82a70f0611a40b88d7c9b8b0b1415c47418f9a1d0434e87b70f820fdc7688fb90dd2044c3468f15212a1dda6d8d10f080d33962168b988f2f0f441af474180aa014c02880050fbe0d942c0857f0eee1e5c21a87b71b621f5c3a081bb19ca339a6d8c05500a6104c20787d70e8206ec7004da981f242826cccbb709922f7a2eec0311b321772672c40d19c9369e2918d6d80ae130a688c0831f5d2f062878bc09a1f17142484d078a1e41ea01bc0a9006d33f62b78f38992315b48104c89848e028a63ec44f0cc52f5e218848e973f03f468d4b9981ba413a5bbc50d0a2e2ada037c06900de0e925a9cb1b18212cfe56e8b0108b62bba00ac2c500d601b404c8f9d0029273e89f89ce95ff129c25e4afb8592051a57ac459091d13a62c184e8933b26740144aed88a62252571c89906de225256dcc89172e42fc5ae4ad3864a2b7a342c44d0d0929d61fe840894e701ac03682bc94bb058c15c48078072201a517c0231f69286e50d8c9116ca03f463e4a1b93b62dfc0818cca93b703dc07c8ba293930a6c74a82968cf3158c261460b97ca38940eb8df0818303047cf860b0cf126ae5e98e2f068a38d24cec0e1023a44324c9c58304c615a2347c68f1756428c6d3494f973e29ca495c19d03b5245e14d879581a615a2131c26104c51c064b7896708b6257a347c7010d1d098e13180288f23001439343d382e2114c1e9477997ce42f468343d387a612123adcdf11b8e07545f2470183b2074c5db469d8f9a1f0422d87b68d232fa471481d71be91a3e6ef90a31799032e06580cd0ad11a262e387068d0323d40dd8afa8c5f00143bc82410e4d105e28b8fe0878f445c2c5410d80fe106c1e3807f083602fc0fe84170832043220bc07f083602fc0fe912f021a105420b84990c5d043605f807f083607f408686811522109456f468180fe106c707462f834617c676f854f219d06d676483d10925043603f841b017e04340fe841500fe06d40864419951e108c56e41b5817e106c0fe81b4882f26bc21189cc882b109c217893e836b109c0da842f14e906d621784990b5a27e44d185771dc90436897810d162610544f5410d80fe106c51780bf0836401203fc0bf058a01fc2e285bf0a4e02fc162807f0b8a043484a82d102360bd4126809708d6420a086c0bf00fe0f1c21881b5225e04347dd841712fa42bc51844178932105c4958700882f28748578966821b02fc16289e912362d7c80785890de61804374868d0b8a2bd44e68991135e0fdc0748417083211641a28a1b167e04320dac0bf058a01fc2e285bf225e06d42f885268beb34445bb83491a1d17c605f903b0b8a0b141e38431086617c484a82d102361e5479b818f0d02051a2f8c0bf078e10cc2f88b12882b10544bf45f1886625fc2198415a34228ca0dac0bf058a01fc2e285bf0a4e06d41e3c0bf058a17142df848f13b60f1a0dac0bf086627aa03fc07f0ace100c0da807f082a163c375864104a636a457f4415a25e01fc0da80bf0862097c5a986eb169e0b1452e8253082a2d7c2b684990dc227541fb89cc882b1a4434e43cf93260b6624c907880ff01fc20581b505b2035c34442d980fe44bc0da82d9079e2d3c2b68b9d0dd6263434143cf8816038c05f81fd058a457c20183f50abe0ff478f82d70eb643ac0c7848d08b211ac1e783cb222a105216cc9e9036a272403f81b50b0e02fc0fe82a709fe39ca0fec3e308060ff424985b9073e3bcc246407fa25e06d405f843100fe07f45cc82d883fb02fc03f84310d1e06d203fd12f036a01fc0fe82d993562bb20fec49913f604ea03fc5f5017e10c489781b505b22e7437681fd173a1bac35982c522be40dc0c984090abe3c7c3ad8147028201fc1598ecb2126071c4f388a30be2246a16cc1b50bea44bc5af85890dda0b640fec99d03fa245a16cc1b5017e2d7c2c486eb0d8a44bc162862f0b7212241cf8ad306d2046c6b982d91ff118be317811b017e10c45af85890dd6126436286310eb60b148af82d9056e078c284818f06d20e84038899f123641ac45145f5817e10c489781b501ae038c20085f515b61a3c5eb879115c643cc2c486eb0d6644c482781a30aae253c83c894497af1a3c5ccc4990b1e04ec37581a30d662e62347cb9d0dd61acc4f484990d1d2b6e05f85f501ae10c40da8adb0b1e1bac3598641212e12645a081a31733251c83c895295b727a44e4d00d131b26fc22789d48beb06d44c685f501ae44c44d5c1a312f917d624c898d036a161c05f85f5086244bc09d81a313561d260028748935702fc20080e308622b8c29b84f7055a36c473d498d93d206d42c385f5017e100407184310eb62b8c29b84f7055a46ac73d46918b0e0a9c4c689c91356267448b8b5f0b120fdc074823f0dd233f423e868d173117d60da80d70bea) (ReplayFast.packedGroup 6 0x15742b28d58a363038c0708276967705b459d507988a641e28d7c237235b0f442a451a9990202fa308c2410c21437e07490de9b3f367c2d08d78a1e3145c87851a7838e06428d2c3d1086638d2069c43301de031c06984049f0717141648f8321a94026804858aa18312948a949d18a4a3f2a34ac42713a1180e30186949d2f430474b51a189de1e3a8b4c51922d13606588852b1625342e6c08d0b01fa2faa8cec3c307e13b6603984571db208022fec0e90bf9432e8658feea333432c76051678342432c03c47fd88aa1ff28b2c01b053533866ad8ce101fa2eda8b1c4330b55457e1208e28a2bb18840ee5147834244fa18bc039062e17b62f68076a27f15bc36f85b70d6e191c89f51418a3a068c3598641227f400c25a513980960124087513783422202180c41f060144a61ae83ea969703f407f8b4aa24f3ea419a51258b8a3f0a2f5c3b50bd50fbe05083eea223050c01f81408967198c2a884b2a21b12f42538618a20f146c2888b0aa20b032409045fd81ba042c2fe903e9ab33ea419c4d4f847e08026a6cd4d1a9e2e540ea8d589a9f07640e98b929a9b353c5c881d71a9943ce7e784c0a1e30f5c2a147df8a1e1f7a875cba708ea3052873c5511dbd175612085d4a1c70b2c0a050df8b1e042c30086f29b67016c5f44c59827a1552628c025002603924b6c96d07ae2542621cdb318b2310c0f88c5085e316e42de82f0a1b70f8c1d34c7585820bca197c32f21b631d40838b74a1b7040407d8b5c8533157c2b38298a1ab171416482f2a1832fcc1a78bfca17f160485ec7f905312c860b68b211685425e29283ec9e433c8484b50b784aa2e623c6c50d0f1942d62958542a15f148c26150a78a4a02fa851c0b901090a5e2b2855d052d383616482f49b6736cc70681f51b7936ce0fb81f31b654286019834f00b9087e295890483830eb41a0821e815f0ffc204400183ae02bc00081c089c313742708568857f423c09e82be9feb0d647a140af83ae02ba7cdc3411f351e561ab8c1a8c7b0c1c20440b181a21e5202ec0b100b918ee31d82dd029a18f26b2d1651fea10fa5f9d0a11aca2fca850c341068a302284bcd7b172e04046614c738202041c0848c72a0f70b0c83d508ba14e2f721b9c38106e52cee22a8b3aa10737246fa81d517d141ee781815b056d35c66b88ba6917f22fc0b8816b0fd122fe45f81690fe11ece448887b118112060b887b309010e5628883949283114c4a0507987ae121283bc52100dd1ef606e8b868f3b10c4205479b8f7a1e74226879a8f7b113c22987bca0d7161c156501388621012776c5bb206134d6034806d0b7216ec1114a73858229ca642c56d202532062928eea985f146477646e5805a1b9260ccc19190104a66178d3502523212833c5231dfd418e12f8a7280d701b4035825f1e0530c60948c30968711545a1505d81360264234505b84a2086a82bd0db04d9415621a840a80af015c8a9504f8b5a144422b8682a087143c8215037901a01e43f450358b6a3e72815c86308aa2b9221dc43b20f92e2e2918b8aa04312a40d491529fd3148c7e580830f0e344480384890c323fa457f501f8b5a1434889501984b2036c135500d88aa1a0a0bec17702fa09a2805c577203e4292802c89b13ae067c48a4969a256441c4b450038aae09a27fdc5150ed93bce1cc80b91de53ebe28e8fae9ff319bc3324ee18a1e43c267fc163091d15562c1829e889311241b78ee10aaa33fa224c51106de113c2244fb9893e14ac805492b9e9e24aa2bdc2550af606ec21f84cd0d771aec31f4d638a56358c3d64917852e0a6c0af891701dd3ebe0d1876c831715a4276818b1f5d3ed60f58f029f5f0a2c0e4408d807e02327cfc03f005203840464f9d83421db27c8c4a51eab148425e4de7869e38c252ec15d14b936be6d790b5176936be6d781d703aa36f26d7cdaf03b2379a12bc25704d53d2e2de8142803f009c00f801900220b148b1466983023eca1b9c2fd06e619a418c4f3980823f7a643c3f72069320e29084c4985704ac0928c2a814b029402e4c1b877e0cea5a3cc1b1906049c64348a191fa22840d1888a93c706740cf89e293132d1c2a449279e7226240ce89269e7306840cf89089e6f075c673463d82e6185431e4f21a182042407e8d049e3f3c7c08480fd19f13c7e7908b728e9f3c7c084874e9e4303fc5ea4f1f976603fc5b74f15896e09b2786c0cb01c93c160c38fb29de70ef41f64ee5812a02841f64ed19efa18341544e9582c203ca469c8d300e62222122c17903e209122f6c66d0bd9391e29184bc9067219c0b888329c6b17042494e0f894a3d2a0c4c1890391377e1e2830506790e3e1c782009b9705c40b5882c906b372c52a816b1069372e0b8816910d914d67ba853c806b00d479984c287770eec29a48858096013413d476d8eda1534442476d8eda162a6c8c56f21bd33be2dc8148984f33bc0fa8c269ac70e042a14ccd9d96100a1aac3550b112e9622886828fbf15b481547d789923982001c22900051f06286851711a91ebe0c581cc8eef0ee484547678da6132a3a7c0fd19b11cc66f882751c8d02be057805c8d3b01540288ccb0826363a2b8c5710ecd1776291905e8ae315c42ee869d0f6e1cc42c3809d00a6005c1568d2505511d062c382a88e63106c39887770aea09543a7904e8e63)) (q (ReplayFast.packedGroup 6 0x58c05147cd8f9a124a679c25f05a233cc84a451f8a3e3b6263ac2d118e93cde1fe8f989e3f145c63e4f1d8ff20a7a274c1c709d1250628b89409e330b540514a63825e080241bca63106e20ea769c23713113b461548e729d970b2c04181429d0b2a4472dca89135e14547ce88c89aab17147064ccda07633346c44cbd99c60a7a5c8c56d2059112e22a8f52826b04d422545fd82d610842fe4a6581ae3c62308c1690c21298e228845714c520de2278836907b20f422b845514c920f641e8453106d133e26b84cf122d299e28b851514cd1d3e3a78b911aaa040465e4e39833a067c4d44b918e9e2e42449c54117d521f643e88929c133f7c249448388b6120a4d6c9ad084e268a6c6d1af0f0d35c681f80d71fe1351e6a38d9090fb068c43e400b8afa002a6b7c9a708a6268253dca81089a29ea111c2cb044535163fc81409a673ff40a04d058ac6159c8e04ceb82b61ce4248839d1e9533a60ad8140811702dc0454005800a38e25f8c00517e1337e00291b0999b00147c14cc1800a43ca13bc00504ed327e0028f40932700144c94c99800a3f3a64bc0051da132260028f9e97ff00146664b95800a32224cec0051339063e002818e84c700141314b5b800a3632573c0051f8929de002913a93c300147be40a3800a028a3e6c0051da500a600280288f6f001476547978d8a1af23c8c16d1bc11e0e120874982d20b8a39ec9d10219174624b85790ba11ce677284908e6f14947bd47338342125c12a90cd17fd088e292808304451cb616382f88e533a3c74284411a891c9e2d68a8e8e3700fc20444bf89fa12fa385d1c314ed17662ec84848c5f00140348ccc8ae3071c57340b1816203ba1b2c49f13c10d8e21390de8493035c743409f9cba37c42648e74813b171416482f8800b001478e40558a1a2d82029c511207101466eb8c0f03aa381a002c571000a027c04e843108d6362200ccc9916b6075464b40178aee2622005c0e904aa405a002cd050e163d5c002805106c6002c5d991d921522f52005c00b06c6075c854871a8017014467440058032001400581b30e16005c6824051800a1c2c68280510032014c02a91b706c9014e854836300a60144049cd4d1e3e042407f874f03a62dc202acfb3002f13d415640058ae242a41b180050f0601540288017012609045b990c917a1024e1b1801721ca1e0a00bc09306c6341400b801904921c9c07c862f0e36327c3518fb323a60ab2393c05300a23cdc67c424986c61e0c120810102120144660409386c61e0c049805104921d2411d87239e3e2e5466081011add1c6e1b180530e3604046dd81d51bc91c6e029805119aa1c360ea8cde8e17014c1b1809304a234143c1805104820ab46b8870b1e3d150e2958e5a89cf148c7754363800a1c9c2b891db06c610dc39e436389ce00141b1873723b61cf4279872689cf139c2a1469d81d2332a273c05500a6139c04f853a8a871cdc1b1c363098e027c29e805300a238242a1869d19d61324699469d88221eda2a1c05500a230040808d1e86c7476c1b1873c86cb01446398b6d01f62d521b1c79106c634143c1859d0e661c8c38d854319021c344b281690f9a0d9439684210d391c8e28a809304a21e0c02a80510e463c7c3cb8f7e8a871e4439483630e661ce428a856d00aa14ac8e686d50f2e150a1b1d1db000a0d8c39384f50e790d8e3c8805506c5476e8358d04a3b3014c0ec81d3177d475e2b991d6a0071acc320900300f1475e286852b201131f62d78c7ca3ab0b2c04185250449474e16585231b0d341678e80511e4210c42b847318e623412704c05500a6382285ac50d216940160eb8c0e9a4b07645df40cf819e3ff40ac8d249fc315cc2bb88b096572cac7f042738a4209ca4ddc4f5086a26ec2d1438b8a560e2c2a14c298abe41f260ccc1903991bde37b827a8df7129c37d4c198952060425f412992d24012092cc19025204ac0928c28a3a33edc4ef4c2d80c2019c61642dd85ba38a28e7c2c3056d3136032806100ce31323f1c241047e1f8a71ccecb0811103e208840f1c71436e73a85411c49231629290da9117222c11f88c4994f16bc2278ca6a39b16b435986c50d06341c1c287ac9f7315cc7dc510388a6440a6d1c1011b4535860808d60a397025405083f08a07116c53c438b87160e042814fbd9e523ef43c651c993f6228c8e3c19f0342246a6face7b0fae37d28e2c0bb07e1470e4a7842115093d3e7a781e094ef253c53b842b15993d9604185250c312c267b289750a262c228e0d12709d946fe1ff80e4a37b100c2b191529dc315b477051bb8b7a0e9a858c3d70a9132c62b58cb09b0b0b8c6c286570a9e42c28dcc4a5215d46de639810516a303fc5a8517d803a0392867c50f1f393f4e28a9146999f09044514c93992636a46674f9b8aca459274bc08101c939fe2bb8a0a9cfb15f45194e5b8a3245f2643c44f190d0436257810c80ff12bc03f41fd886207f21d6c3ad1f35029601680a48eef10343bb4015804200525fdc50f219d1c162b787048183054c060477b8a3a1dea561c42d1585276e07d89da802b003400a4bf388a63f4a2fbc50f0bed2fc6160913a876b0ed41c0847502ae19f436d4bef97de2fcc1a58bf097df396c5f78351069a2fea5f7ce7d06a62fba72dce971cfd1dae3b58e5aa36b10cc2e0848aa367) (ReplayFast.packedGroup 6 0x410444e410f805e01342bb85890dd61acc68385ad0a1e19040de8d47218e1bd432f810f04821d2440d410f8aee1624376856b0fca225c3318451021d06f62bb85890dd619042c382ab0a660e2c3f4404d805e0e240de85770b121bd432f86eb0c82161c15582d903fa13fc0268d0901d2237c4e2915f1ae2092a16cc50d0b0e0aac16288ff232e0b6412a903f1bc2035c7a38103028218e67fe8b7485b326dc1ea89c50d2a26a20dec2d90aee162437586c5037a01fa16cc6390aee16242c382ab005e1bac359850f1f3a19fc72d82d9137d19fe2bb85890dd6190434a8e668c7315dc2c486eb0d66341c32085ad1a8e228a1c4c02f07120f3e4608587055629141c5c6950c710e2601785770b121bac35990c70326126428786c50c82161c1558831054a0e240d083cf0d2a265a1c4c5770b121bac35984990b5a224443d8d91037f0fd47e4402f805e15dc2d681bf071219fc82343898b0e0aac1c485770b121bac35985ad0a1e431c7ce86fe871322fc6bf8d7b09fe13e41ae835b098e2e5c6bc8d751aee42847c081c0837f15dc2c486eb0c821acc2d681bf0fd2143424c9037110a0e2a017c587055600bc27f84391ce505de23d8de0805f00bc0bb80bf0aee162437a865f0dd61acc2868241232e407c17183d102e21e1c57b8d071f3a0e244da402f8aee05dc19f901f005e1a3403f402f8aee16242b5873511be227401788488d1b15dc2c486eb0d8a06f48e68aec8c73396c27f8db282ef05dc2bb85890dd61acc1c5864110621ba43468639148a461c525438b94a231e44cc41778aee162437586b30c8220c437885d70d8a1ba439288c11122143424c90c71a0e06f40d288bb071605da3f4c89120821fa24f9c0e301c232624cac05722a6038c07090771931043e2bb85890dea197c0b482e30aee1624379860101d2043c0ec88988dff15dc2c486f50cbe161c15591d3172e1bfc0438129110b11545b046ffa3a61bfc408889703b21d2237fc0e9198603460788ffd0dfe034484743cf8932143c43d8f8b079e265243dc8bb05b222e2418c831118224d48ad899a9063431c3d6c87b0f66067c48546398aee162437586c50dda06f48ce4177893219242bb85ad0ad609546c88f8b110a05dc45e462b9b1a47521b1c9f31e5214342958fbd0de2078c2eb8e6304390ca6820887285bb1144227884e849f0f6485a42438a5643c2113c7ad070642d20f3c34517d106fe4cd9041106106f628781bc82df05bc31c41bd9dba12640b3c193054901360798ffd0dfe3d3404a8e491afe438c12782dc805f03a476686f30c021bc42eb86c10aee127c0df83290a863ee429591d7216a1334121804d037a089c0f381670c560d8c08785df005e01728cec50f0b5a15ac8e6919d0cc5399e2188fc90f3a0ff406b837b207e399c4d8836f1381474e0b491d2905b144c8064533932e41044164531938a410442a4329893e14c419484ca837f127c29981bea3b31edc0f590928ce715ac339876e90931bac32086e9214a00ec81f4673807619ca423c849108d351e3b784b11a8d3ec68ec81691f6229428efc339060e100a08fc01d023d47762b7904e9cfb15d473e50cd8a9643327dcc50d1f7144362e284928ae312b42b844a7894e3d52616c0631859409e2d69026a17f0a8485f44b38ada12ca873c52122191f7e2d687dea19b16c487350b78aee42da000c229000118ee059863a8893113c2244c8980d23222514c56f2199000e0eb800286cb15e41b2461b8a2a1434514403b8076192412a88850b5a186a152c223054a34428edc44f15dd4766418817110c9474e0b88814a39b163c37586410b5a12646a349b388a226ca682c55f1a09470e77a839ea29b21bc2288ae8a05740ac226845110d905de1fd8176a217114481e443d885a10f2554d14d2216115c5544ff79f12343a3c0cafb01924162371c4310552333234ac4311a6e1a5230dc0d902ed128e216878087f32acc0e1c45710dd05de32480e90dc609ec0bb82330386186c2e684a307f2174a576caed11353f9e2dc85bb04393a5e1078ff69a6f03c47a683ff0809209e37f82f28fdf14847f347eb904e1fbc3f54849889a21223f7c44f0fdd209e22b84511199205e64389d48cff19fc40b845513ad19fe4138e970816035c3398d370cfd3a5e413841b10ba19cc06e8864904f287c22a88269a6f11542288ae090bb113422a885c98631494201840b07fa0ffc74b86189857010c2054a7781ca001208fc2c3004a003c53b811f01452d1e5a38c2b186234da602c563180a32628e0c95308a625ba8d8d1b108aa115c5025103a206233c22a87eaa36f144c58551b1903e114c412510ba29a21a2540c457221529a6540845314d1280e22b8451140525162868519128946be3398a2aa33b26642298994a2cb01040218146a27703840718cc0a1e7171477450e58982158c20150df9eaa09cc864c55d0aca158c8b280c701de057c86449798b5a2412174c57312f10b9617282e89f5b3eb48ce50c98952072c14b50a982d220ca7f3cfe7080540e622d8afc8363009c00981b08f7b115c3de50178532006a7e7c8831131316612f82d1017e42543068ce318b13f1622989de9f671edc4c94f9fa20e2aca7c1c2d701453df60408618857f097c15f4d039a0603f45f142bfa17a0afa7abc42f14f13d061df91269db3))) (q (q (ReplayFast.packedGroup 6 0x1594187480f901e39423b9d09d0ee5203e5f283451cb9200e5d38c8d17451fce83b8c048fd32a4c22888448ebf1d7c02b448d9f1212323f2c44f08ae218a3f1c45322011d7e83b852114ea186402080052042021404b80b906fa3c4a3a4c42715a90f3e1e7845713651cae3958457089e200a395c7ff08a22522315c62b147611444154725903611444ea470f8b6a3d7411d819d14c51bfe3f8845111c909de7ff827713251a5628b8a068d1b280c40f844f104519fe6ef839e8c7318e46d340558b5a0152259c58b0dd61bb435984b28ce7015c8108639835600120b3c49902ce431a289c51316c118ae22b844f105d186e1b782319fb62f046b9823122e9181e2de8d6c8a672b8422888648a63114c42d44878b0e13f21e7c80f089e204a1c5c3f714510d8e0f18fbc865f115c81e43299bbe0d7a07bc2c301ed0b7e2d6849904bb2e042e9425b8b5a20b20dfc50d0d05043e286888481ef09940f582bd20f64412061d0c3190500be01780c301ee109c50a40f7805e030c2bb841b0b0e34dc2c586eb0c82106c15389e9207e035c19740c3805e106c0618427085e10b450785ad13f226140fe840b1402035c2888a0d089e32c2061c02f0186109c21780f70aee162c37a865f0dd61904087893f134640fc082861c821f00bc0618427085a043c2bb858b0dd61904376879d01ae40fc2b581fd13623c7c4e0410f8aee16b44aa8513017e3d4c4298451157903de017842d085e109c5218577146a1e7406b858b0dd6190481f899681a3143481e40c381a200bc2178427018615dc20d85870b161bac37886410d8203dc08789ad208220e2087c79d0bba035c81f88972156271a07bc5770b161bac32085ad0a62143c20580d7207e204488589c081a3043c01740c3805e15dc2c586eb0c821bb406180f708363fa400a80d1085e109c2b58a711e3e2982068c79d1f92038c2b18bff035242ba061c02f085e109c2c382a70246106c0878e8503fa0dc42bb858b0dd61a6469b81bf138a26c43af8763093203448078edf0ab2097412d803d06263f242e783fd1382181c1bd836f1daa030c68041bf8aee162c376856b04aa034454b8f1f157d043e2bb858b0dd6190407bc41b229632b481f40d18b161bac2d6856b093206fc370402f805e28c4068802f0aee16243758641065227a2068c5770b121bac32080d1005e27a4852819305be40fc06b8057021e1bd432f86ed0b0e0aac2b58fd501ee0b6216fc10f0aee16243758641005e27a403f88fb22b625ca087c02f13d2161c2bb858901a21bac32086f50cbe0aac07b802f0aee162437586411ae21bb42b588d50a2e043a16cc8d5021f31f447540d18aee16243758641005e230c068893722b627a2068c02f0aee1624375864101a20b644f440d1918615dc2c486eb0c82295c4f4804d83424292017c02f009a043c068858f0dea197c45b82df04761d2441442df8f061fea0dec0dd037a09ba087c04d005e043c4c888b7125a163c37a865f0de2189411d8f5d033a07840819130821f22944c0891d033a163c89886f101ae189405f879d1fe627b2026c04d021e00bc286858f0dea197c1b186f30c0216b45b0838b05be20a21c5c7e708a222aa1b1c80b0f06223a16fc1690e92037489881bd83b20442026c10f005e2604452881d01ba01344f885230b1e44c4375819323ba0b0c4f790c106c5043e286810f01a200bc16f81bd232e0f443c38a0a85bf043c068802f116e09048cb91d707aa28b42ee89fe837b3fa4454410f805e186c0878991009a28aa087c58f0de2175c2d688af093204ec0c98d5d0c5622a422788aa81a300bc4fa404d8932143c0d0813a805f00bc02680d10aee162437a865f0dd6190408782410e92206c8ad8808821f15dc2c486f50cbe1bac320810f208205a430e8876821f15dc2c4856b0fc61f9438791d710921fb2068c02f009a161c15585770b121bd432f86eb0c82043c12087491036095481f8de11e8e040c0688b74821f19043fb9041114500ee11e8932805f00bc2bb85890dea197c37586410b0e0aac026810f00761434120919707a203dc0de824b22be389421884fd094a0b7c16683892246454c7b3801f03590e264df83d5135d06f62c382ab0aee162437586410dea197c017804d007603dc286919707a21bc436090ab13ce17744d783d50f0e26fa07bc241207e378406b80f7020606f41258bcc837b18e4871403b914615ac2bb8589005e013480f86f10bae1bac32086e9214a40fc0c980d700ae0e240de803b089e0e2a01dc72b0076232a1c5c8db0e5e21221c4c6eb0c820b668528193207e035c6d3410f809a161c155802f0aee162437a865f0de21b0437586410a1a407c16c90ab232e02fc12082e302e2043c4ec8fe90bba26d41ea8d6e821f40fc06b810e85b315dc017901f05b22bb41c1cfe9017d0b662bb8589005e1bac32090a5207e064c06b8da7017d06f62a18487216a0e0c43f410f859634cc56d404d805e01344cf85770b121ba437586410de21b04087850d0c92175c12a915b207e429406b81930f3a015c6d3892f126624c407483d504f6074c2a4410f8aee1c94448903f01ae1e7445c88bd06ca19ca026c02f0aee16243758641203e267c81f90a501ae064c02b8a3c805f043c026802f079e15dc2c486f50cbe1bac32081bd04821d2443741bd8fe6) (ReplayFast.packedGroup 6 0x1fd23f8c89513d2090c44f45b38d1a005c2d984290ff6161c3f881cf0e151fee27891728b673f542b5858f0dd619043ff85b3100a2ed449487fb23ba2482402c9091016096c4f447ff90f222b43f3825b11651fc611b85770b121bc42eb86eb0c823f542d9890f176a15241eb90b70ffd1c2e154868e8b6719042b585b3176a25ac40291dd129516ce40a89b50a63413c4f444298aee3f5488189791ea5022e44d87f10116233a10ec56b140a25bc511821d0b15105e41291dd144506262c38188843b14442984017802e148c2c38e9e83133b4c10e8189218636ba045d1dd11e5005e34685b3122a08dc2b5801708521c9c41e808b13ee1c2c20b408b885220f4393893d2079005e34683eb10be16cc48a808b046e005c4428925140a20944fe819d07aa01cc62048858aee162c375864122b645bc48f40179342229c4c389a7002d16ce3468fd512c2217c51083eb0b6622124b0ca2110be1a3428c8960965715dc826915a94431a34487496f8ae615dc51049618b1e3c9c5da491590be1a344b78fd5122a2214595891f92c210a4393883d207a247a4b0c805124a252c22b903d0b5e2582595c587047a06741548db4910b0fac2c786eb0c822ed45958b6907b22cd44428b609657201449289431296115c8ac83d5166924561f5856b21f6243c4d089a7165608f448684291229269e1ea9155134d25be34683eb10be106c2c786eb0c822e647ea8bb50b6725bc20d858f0dd619045da8b6907b22cb42d98885a36215dc4424b2d8836161c5b082a9165925be346896e976b06748ad91b10e092e6620d890fa13243ec6ff48f587aa4622453c5171369217e346887f2206161c154885f11ea1c9c81e88a690bf21fc1f5910316c22da44988b2c9077371c5f281d91c491a36346879d1f92158c2b383ff215e130c07285bd0022292a346c02f0b8a1a3416390488d1b1a347ea8fbb10762ed2346c02f20ce2e64487858f0dda15ac42f8b610e561a343b78bbb833a2d9a5ccc90f169e0f3c5b0485f8b5e152c2a985ad1732217a5dcc50d0a2e21325dacaa1207a2ed421189f6976b40f4500483b9f7620ec81e89ff08462ed241dc457089e20ea5dad03d143126864da8429134114c63768c7d0dd616b482785310d052a863f48423106d20ee41d842310a127b655089ed0d052a061138a80909b27a44269041140d29462b58aa10d05243e28b8519121e1ffc85b8920927b145c28c8a511279270e4e184292035270e4e18423134d2da6393883d16c1028e0ae80a296cf236463e88ec96af06748054b539b120d746874b4792a6290455a854315710a0e80e8282927313f426041ed83da0b9c15b488b9272222a0c8c1910ad12cde03680690122416a0c8c1910f6d001e00384929637081c6aa427584ea2fb258cc1171776074c5e84939848224e254bc519152d2bb688f8a431d9d2b860c48ce68ab715f42ad4ad380823a5a552c51715492a7e54f8b36927308f449c4231862608c2566c499093e23e2558d16b21ba42aa2adc55b230d2216442911308a61ffa555cd5719b603f45da4a9f889a114c4664a97847a40224d5c5190a2e254242ec427159514ce42e853290ff146428b887e926f12642e946d98a321b6240fc9ab126e207a542c50d16cd29c65698a9083cf39840f38e5494db08dc8404a6398f63692530c619007e428c042839f012e344a40ec81d0571295e2a689d886530ca41cf45d982e21762528c4291295292e88f8a432209291615e815b2209290e0f6815a947b3ff48bf815f0571056e15b815b057924fe18a892e917724fc45d8b68947740041d24a359f523bec8cd49ef972e27bc6ba4a31933214ac59f4a0d892e132c7f684b4861f159c187499993322bf2501d17b1601230e55588c293f3145c28a8ab093e317042d349ef868a35da4f6c45108aa2a7a4ecc56d202926ce7af8ae8936303a469849a98a562c1a4d1cbe91afe03f4684499995d6116c56c499796062bc422d8ade9303109c2168a9492ab116c54e46cf8d9e1dca424cf7923891c2e38589f6906321244184839907225541a883531c5d25565e9834d179d20e641c8bd48e43124c24780bb07820fb2092c1250e411f1e69781d50f8d25262208c06927f324c08180fd18fd118e2318b52917322e45c14937869e0d24716493396ae074c5ac48cb919624cc1a8834d181924ce5fb83531d1524c61ec83d5119d24be6c58bf701fa345a47ac42f085623d2472c16319d50546691815116fd237e6118b4b1871236e25290c891973a3475a834f1821230e53683d7150922ee6d48b82905b3a345a9882d1821049609281d5168d22e6693834f1a2d09d65c18275178520763fc82948e170f5c4fe45f58bea207458c8b788acb1594385480f880641dc3db4565929e1592239c473101d21ee5dd834317711f5e68587d719c1216e77a876a909321245de83511bf121261a9834d1771211642290d31766075c6dd48459bca34946d648399bce38f2418cbbf1bf60d3c701482b90562efa417ce1f1c3a0d145e6422d845a08d41198e14905b0d3c7a18eb4905737ec1a28e008407080c78548239f523bec893450394fa140c543481f979e0d045e8481d869e0d1468c44639636118a409c3c1091d14067618e190a023ab23b9ce6f17d20d3c72a476b8ed61dcc7278be28acb10ac2128acc861f)) (q (ReplayFast.packedGroup 6 0x133e4df84cf13be10b42c786f30d5647443d344cf802e27944df85c513d22e6c807858b062a1bac4d78699139a2f5c22c8816896b171484282d11636183220cc95b1399105e28d8b4f06ab2e6c7a942d9a27a217215fc01705b20afc4a68faf1f3a223215fc01705b2253445189bf238e0afc4ef8453219a295c7a942bf857e246c451801705b2253420b83550d6e1acc37886d5083226bc218910d07a2463a20cc42f17390d5645189bf1236161c2558355135d105e00b82d91146471c86689bf129a15ac40d84571df2115c86684b50a9a3d4a1aac5c505a2425408d8c751aaa3de41aa42d9802e25344f288ff12ee067416c8af721fa105a16cc017129a25dc4f288ff05b210c488683d1047a26242a482f18a9e0bc436a42d9956625dc4a682d91511105e216870485e3190421f42d9885e23d215fc01705b2005c15f8417129a471c26785d505e23ebc37889bf0bae10622eacfaf13bd133e86691c1227e246a20bc41705b1106611e90b0857f0afc00b82d8857f171400b85870832471c1548dc9057e1b8c27f42bfa38e005c4a685d5099e10c40038c3d1f5e0afa267cfc705aa16243759141099e26fa2ead0cd065d133e3599141095626ba197c809125a0cbc4a94419802e105e4f28a2b16ae25da178c58b1f5e2d7a174c23d04010b6644688ff1f5e228a15fc81b00e626fa01ac1a31111005e04591b901161fec16a80170116160c2c38035055a129412f8917057e0b3431483fd06f604f47dd858f0dea197c3768fd50ad62d848b984cf131a0bc416c8bbb19750b667ea82e91e920b62178c58f0dda3f542b58b670baa24ea174ca3f18fa2932113cf6b091d022e0458035044e2cdc0c44227806a445c2c586f10bae1bac36286ed1faa15ac7dd8f53082e2d1c1138f1f15d509e612f8f1d057106d64098492811715ac04581b5222e162c37582791f763d4c3f182e884f3106c01a80170b0e142c2618563080e0ab486441b58116106c01a91170b161bc42eb82f104f23f242b18fbb215e130c7a9872b0b7206d213cc08b05e2445c20c82790b5a2a847a94419a22e162c37886c10dd615ac20c85ad209e3d4c41b885906ca21c2178c50b05e219e47e442f18a2e143413cca9b084629aa045c58f0dd6022c13c82f121fe2942178c0350b0e005c2858fd509860ab446d8da684f3022c2c786eb0d8a1bc42eb91170a2e09e42d68a8116c109e65548fbb2225022e01a858f0de2175c04584311f92158c88b8fbb215e130c7ea85b9222609e40dac1b50c55022e2c786f10d82022c55c8a9d156a0d94537408ba22e163c37586c50de2175c2b5851705e2413c0458d6310e10bc628b89e90f7a21ca174c9ed108d0b562138f5684f31cac8d182e8806b00d413c870b05e200d400b82d5017e171481d84310f991c2e178870b1ef200d47b890230d1a130405f846b16a51c2e01a8d55017d1a362b189f308110d5664b835507d2343a01ac01705a200d2176c5631f3507b62dc85bd05e500d617887fb002e07b43468523006a13120f6c70b05d60bb4824870b05d6005c7b8825f212a07b401181208e170bc43fd801705821c2c3fd825f0582425414187f9053e157483984c2806b148c01a90ae8b67183484a901d0b651c2e12f860d203a207234ace931a1e3e24126421d93d208744514355a12a046c23542f185e212948578017019e0bc62c38355002e0bc4346c25f05820b44306813d10390bc62c3801709fa0bc481182eb04be07b40088023198116ce6718294806b00d414b44bf8816038c5ff42f185e2129485784be8aab16f417c44bf802e033c178426184c2469a067c58304be0b443069095027a033c2aa42f185e2161c81d84fd1272158c89d840885e3161c1aa8017097e161c17844bf802e161c25f82c104be0b4484a8283197912fe2ae893885e30b041688ee705e2157425f42e985d2444a1aac5231d3d022e438884310b2213c1ea832506a9005e00b856b1f8e282c2c586ed1e3e287200bc08b002e15dc2b5858b0dd62a7c3e089790d05005e00b85b3083600bc3a08ccc8b6716cc2918eff005d16ce2bb808b1faa1624214c6ed0ad62d9a20bd1db1571022e0458017017e09e62738d35031342bc4f98da68117005c01782c9011609542bb85870b8a0aa41798ccd059a106c2c48b2b09ce1ba432490e904f1022e4df8577002e00bc20b808b13d20b2455881890bba279a0c4c5230a1a269c0c444178aee105c4df8fc50851105e00b802f13d2161c37182a9199a106c10ec50d137e246c47a89ae8117148c87940558a1a1a5200bc0170ff61a3402a808b085a0872045c5770116015420d868d0b161bac32085b3082e15dc2c586eb0c82456c7ea872b23463d4a2d9c57721f610a64f48b4f208d022e02a841b002e1fec3468fe10b161bac378808b0bae1fc43ff86410852105e85785631b61015600b87fb0d1a161c2d990af0ac615743d787f50e1608dc2c786eb0de219042eb88152362209420b8055140e2ee48584417882e2812412c98b23ae27a240ac58f0de2175c3758641102a2094426850d156242c485b884a909b213428b90b0904b42dc4338ab110d1205687d880580aa27a23fac0170ff61a342c786eb0de2022c2eb87f10fea1ffe45487e723ba22ca3fac0170ff61a342c786eb01161bc42eb87f10c82440c5dc9149216e) (ReplayFast.packedGroup 6 0x338236ec1031936338412f8f4c87b70e341ed880688fb356c5db8ce102063db464d447b99c2040c3738c9a88f3067437586f50c821b7223bc47908f611dc3a544798b6a11f423c8f7e92c3168471b495b835e092c6de46dd84de08ec32f862712b5188e0ce823b0daa1b5c36e86410c46197c137895b83c2040c7ae494d8cae1b54791494b8afe168a49ecfa70f0d1a161ec868485c705b432f861305c629b465549398b8e320249acb5b0f0d0ba628c915b033a191431a82e8925b06748b4462f85a2407431746618a1a145c53545eb9c0638f40eb8c08822f045c422407785fa0e1c2f5866100ed24ae1e08ed8917309c407488b90b4205444948f4d17fa363c0818cae82a30cfc19c8c1b004a03c40a848b9867e24ac19c8c1b004a03c445c492b92523d346c98cb302063002494cd1f0b42346a489c0111f49228664c8f548c5f244c317486b90d62282492d165035923f607187b690d723f44f1886b123123f647e89e312e924562b58914924307ac05f491f831e1e1a48ac5b721de3d4a136d10d1b123b947bb425d8932068c2b6826d04ba18fa427c57f109d03b625284ef0afe3cd4076491385822132460c23d037624ac8ad484d84be0a0c13c42f18a322a5c178918c854f2134460823d126909f613e82a6835706ac0d48028921f0a8c2c082ac921316e41d347b3825205c433cc6790f66266c0ce89349067170c706414f9066053c0b58a528d87418c361487d99be10223f2c7e510f90ede5f08be708822e22001cebf1d56381c74e8e41181e0edc264800291eb26cc56a48f394ba11aa3c5c56f033a1e2a472c5c51f291c362b7878a8d7718b4790467da1561aec81f41578e1a19f40ab48dd89aa404245ec193114f454c00b489b8326430400b470d87560e0436d440f9c82103c67d840d19e9045e38681171136074c58c841116e1226e5d7841116dd045e08b81d903ae334a444ca1b18e6219c4ed810516d9219e6398b5116a91c36433841119aa1c345b9409381262112442c3ff1045220e8ca8404807700ec440823f117900ee120803a90e322b407488dc90d3290c090911e90cf2c646db40f9991e2e8407c8cc890cb16044f8485f98be2d141a28c5c90bb18f419c485b8092013c5ef485399462d741a28ca08117320c04547338abe1cca427c4ef0b492136120823f110d212e3fc8f4a908f0c940398c66906f12a440e8fc884c307ac1304825886a3c9240fc52303563a7a254c523095206a4261481d8ac62e2c3db44838b5e120a40bd1c3103d20566ef8c1b073d1fc62c087f08f2f1e5c2824813893e409a404d1b309791ffe0b488528ff7097c85e82b88feb15bc44e46cf8b061b3a2d9c2d10b66160c67947f18b8241823f2c1a1033e24323f1cfcf1106067c48947db9e6627223e6ca3b07d51ed62c09017052918f6628863c8f5f1b9c6a247ad84be0b4485f90948e7f314453a47398872159475e45558b721552399c5630ace245a385cfd113391b4e369824e8e0b3bd41d246d38da60d9208fcf83023d1c0e5388b108dff2c0c2298aba8d9f42e406389c88d87097c13b4679895e1eb232acff92189007e0f5801e8c5f0b4438145f1880646fc20544eb81b600ba21ec85b073d070e1f28f2a81b7036c0e185f10a4a43cc06d81c30be210f437587871a220ef41b48ff101ae020c82c903b0d8a046c5ca822123aa078c0c98d7309d627a230dc3351e860f2c68745f181b604340e145d581c62aba259c4b313d1174622689d4887b163c21e858a88eb11d409441c38012064c0e185d10baa145473f8ede8bab146c7e38ede8ba315342ab861e838700240c9851516be070a297c027178914b633b80a70281147e0ae8738885b06bc00440db81b600ba187c331061d105e1f184310925036e06d842d0a5a143c2d6902b0a3d036e06d85c513a2105c296c42d16be143c2d687251ea510b606d852d0a4a21cc8928b010a2a1154216452d882e27a2259cfaf12f9105e20b89fb2015105e7d7892c86271bfc22a911881b7036c0d281931ff5036e28a80db130615dc0d2819303873b7c24c89e8834b070c00b81a51565070e0d280170386005c0d2851710de279406e83f8834b036c28a85d5137d036e3f284170a3615ac7d7876d07f212cc0d283131f763d4c2ed85750d8621643da8add158a036c30d451f87f229945b044b38ad612cc2a6854b2059133e4eb88652082287a1ddc5150775127621390b6893701cc611442d9f8e3eec7a943f99962152c2a98e868777145c4db42d9886217140b1849307c211aa130c4ad04c10b4e61489ba857f15b4653413588a204d211cc03f0c5d05be2b685d0829f0b6c854413b8b72239206fc56f0e65036611e851e8013133c15f81ef002e0b4c1fc800911b2433c55c4009a20e0b6c00487430e7e23dc482842d07ae163c23e86f10de6175c35590f10f4e41e4297852d029e05ba004c1a1001212642f840098342435c81a8b010fb61f741eb8b4105b2163c09d847d01b2037c378854d0936127411c85d707e60024878865507750fe6559919f15ee43f4883896285a70afc00b82d307f2133c28a8f9d11b225e43fb845719622d8406b879d05a90fe615f801705a6005c5599107233e0fe46c18f528bab3e7446c42d3a076161c25a86e309fe396c2ea82a921aa0b4c36781e68bab355404e82d10551))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c9407d80e51296149429081af00b610542158bb304620a9c4e24231834208c220ac9df141e2b2c8218ac681cb0b246c3910d0b8606d46c482c901c903ee2e180fb1b1206d43908ee3106503ee3f487f509de0fac53c82c91e4a128402d881113be2b1c54a831507aa30245be80fb082a283a408c42b07b230223fac3eb14f22a64564805b07aa1fd2136c5c31902232c13683ea8feb10ac60447ed833a09bc322862521c11fa63f489cd1e4a257c4608a188fd32734792894b0a46286456a8add092e01e47f690aa8f4b0b2479281411ffa22223a4c0e9064a10940a88d1b1e9a32ba380c70106a20d3460547019d120d4c5fa4675905621ec1a8834b1bed18f619c80270399109e2e18674882b095444043f98e6e0faa1e7c63d06690e164878f1086ab2b8c4f442d58ada1fd2118c19d12ad059e20d82d51336064c11885ad02ce143448a835485ab1d2411881670a1e16b420d8f530aea102c06b83f9139908c62138adc82cf08c40b3844f084e2a72118c70103fa0b520b3c701079e08c40fe87e92236162c37586c50d6616d42c387ed02ce10547d7842f135908c63f4911b0fda403c2c586eb0d66431c01e856b08361ba416f86c5084e270454987a51f5e09641c282308fdb109c56047e98fd2109c55f47e9a236162c37586410836266c0c9840b01ae09bc21389c0879f109c1e7845115890f3e1e78811206a1fb21e7c41b079e24cc4288855089e1b3c3f4493388ae114454986cf157d0f3e20d8575126606940c9840b01ae0f3c5ed858a92671b3c8a64701a0561c0420d8427157a113c4c08e131eca02fa380c587089a2b0a289d02b1f761c042898b3e8ab7116c4314443a28a1d2c221855a8033006449981d903ae32524ddc8c9047a464a4dbc1bb140903160628cbe936b2ea46d18cd09367149404189d2894f431c4f44217894e14ba09fc217027e44ca4d3c57f1e5d1a4e2b686928d9f1d7c36791bc809b125c02681a12089268678b86ed20ea09a24cec0ed1c1d266e8de8016931746f427d498791b2113c47649838a3a44fa4bec5811e2122e62778f10912315747aa46538326035c02b801689d3224444f82a1064a22e444743278af20c9a1bfc34106fd0bb62ae82ec87a710ac1e944ad895a13a22b9c5730ca519ce83b86728ab716bc2ad49759f22437a4b7c56715d90a0e13f828291e714647e6469588a6409231cc4a90c71034e21985c1091e124c7cb8ee517fa363c0698b9e896b0b4425a86951aa907e620185671b1244341e082c911e504de22a81f703f204da171c2c305c504ce06e8455026525ae287816681db13bc076864b0a462bfa4b1cfe9002d252e1648fea922310cc6c4910d07820b24485d12501cb039408d8f768d031a045124053893e014a33bc1cf17262efc08280ff16b219dc5b8414591fa0512288c5112065242602d8bc28c8732148178381172104be28a8aa48257242428e81a3047e08042b7812f04de04ac0988642825f191c32085b70cae04bc30e4909834614742b786330c6e18d478b865b04de09a430e8553025a16da46dd18304f112361f18431082e24242469132912f08f40ce8f4f087d220628a81a11e2915468b385511fa5216e8a982ad11b5201e65285a119691f8e5e685a117b118860d0824103c2400c31044b7862a146c0d084b700991f6e320804c8f2f02ac1ed47579b26362c1a28ba68e97450c8c346e189de252a331c5150ada198a36ec79d08621b3e02183168ce3157c2b383ff0fb5199e61d8c3508263072265c49f0a221e5c26546538af22b7a2e6c927111e21e40d188ae8523472447f8977033a279200dc291003512c67a69195081112867a68d3287f70f5c50543b59eaa41dc34640e58286444405c83b4819300fc064813901c90cb60dd8076864f0c9c25084ca83833e1c516419f97d6075c71541959b322faa073c5150342451c2a990d0818b35845c9405d849606bc36e81c100ba03147d786cf047e08f444840c58dba070428a805d018a06bc12582ad1b6a09043b6890a818b1db443b405d8cf2017411f86dd0382090444087e3084e1b740e085af1aba114403f808680bb01740e086dd054e3ebc89b405d8dba092c3a58667067e1b740e085150aea262480483b10b161bac67e824b055a38a459484f906b6131c5e68e1d1c3e216c01884b105f60cb433886530bc201740d0819f032a1d142e680e707f633c437087f9018a34f2333c24b09fe199a3a5c2ad084e3892153c897033e24420e0c24b054e07041568d6a83830704153824b055a04245e641c1854e092c0e084f90ccf0ab471441c1854e1d2c12584c7055a38a471284ff06b60d7419f8e1d1c3e388c01e82fb0382199c338474b854e06bc12586ce8dbb092c0d7888b10d61b3e1568db48cab335c5d580fd1aa111f67228c1703b23772036c06900da408c621875688f709342aa43879d2231c41c38eb0876b0e7484b8fde875b46a41f5437f875a00e41c6865480ef01dc6ad431781ca0334201407780ee2eda093c38d062d01de081810919c2326c6f880c708fa37cc36e807701e203bc3fc86cf014234ec6ef833b1bd237b41ab8441076a37ba03bc6dd08fa37cc0818c9b19c2031c0568deb0e9634ec23d88071bd241a401982fb01ca314401f8c47024e01dc18b838d1bda0dfc8468dee900f057c6e2474b8ff2) (ReplayFast.packedGroup 6 0xc400380111e4a011c76b81af124e002a023c425084227f2018c0070022170c79282d31e62102c06b8737035e00c400580470842289a023cd9b0c8a18fc35b8649008e0124863842115f101262108af2808f09542be81bb01d209ea018c19d0342249c4b9867d12e1002e7928f4d1a5d001e4518f250022170c003842511923cc403a82d305aa00c409282550fee037481f863f001623e447489010b5e0fdc49b400b8022001c21288c905a6170c798804711ce23ec566800a808f0044003842511920b4c2e18f3105aa3c9403a8255092e002c16f88ea801716bc1c54007806200442e18f25000e0b1c01a80d71e9a314476b840307ea41241bd8049008e22dc57a800a8093223c1aa8d20808f011c16a8035000e170c1638ed701ae00447928049115622a445685af02d62502024c0490bfa23da024c0e91132277c0b591870c06042a01acf250069001e7928007006b220c4444007808e00c421380110b863c9416d80d71e9a244c62886bf015a03142be80e919b2001c464804916fe131c02c80a510ee1c7444382550bfa40fc4b4819b006902962e182db1e4a109c00880471e9a00c44898c510d7e02b406280e919b2035c00388c900922dfc02c84c70afa332c0b580a50252227439a8255207e065c01ac0350ded02960238ccb02d6232402c8f250346066438f89df006a07246734035884e232402380110b86332c0da8165066a24a419181b70be608cc67c82e71a19001e48986bf1e9a03a466c8c51015a3cc40038035113d001e7a680e912263cc40e68ce70d7e2c7c62880ad01ae02940038877110e40fc24b863f170228a2003c9130d7e03a466c80d30bfa25a40d1896511a2001c24d40d398a23cc448986bf19b2034c49484c91a5a4224899824d184607dc67c40d39f320d64694848b23a10316792888f01ae00c42e18011008e3d344898c510d7e02b42e6826f0c8a1adc45790c7116502b606b86e105a646f44648339191202b44548879108e22c2056c0e90e92234c61140478fee00c63d280d7008e3c9400882c9094200c421288c90b863cc42108ee90a1602b444f88b111e209544b28987018a3bda056c1250b86011c792801105921284018842511923cc416984212062073c0fc89df018a02b447740c5963a042458a40ad81c602b420140b3998e04245bc40ad84aa0fd40b7819323b244aa023c0110062108479281f910e100c616480110b863c9406280310dc20b4c25088c9008e03a445888b3064a1b4c06988ac808f2dfc0a880471a3502966958f4d197101d62bc857d116100c609280c50062234416a88d50932225412a8011119a110c0fc88ce80931d242748035806a23e2018cf251a6e08c409184271e4a0b6c665803105ce33e40598049014a336403a894b041a091467640a585b63c94213823105ce33e40f781231e6a339c5bf894b045208640724075984633e40c986ef15c2086a024c231035e0a4466c4031846220cc0188f7100ea03147bc80bb035e3364444894b0092223203ac1af19b2443469183d7025101264f0906f19da04e40fa8c22806320cc1188ccb024607bc018820f19b201245bf894b015a08541038c2319da01d40bc829c809308c4419820f19b200c40f78ccb1a1a053458f82d502460b6c5bf8049015a252c10a8207184633b40308075045e1be42f385e30bd2177c2f78615014a0db40b983150725083e2e182111dd100c65bf8031005a33641078c228463004407481259e4a22da072c6e5184503162e191a912ca244200cc2c90b863e52008c8e30816039400885c30afe168c27786d109e6314453c80c500b60062062c0e50022170c2bf85a31e4a27342b784ef04620684163885514222afc82085af08a2191c82585b680332ecc5d68343069a2ebc7a18bb080233c9407280110032172c07886d11111006679280191426271c0088ad120862b5a00cc2a701ae004400c8f25139a03145008a110a3603ee0d090ca818b06ec79280e5054e244c0e680fb024a031418b8bbf01fe2dc218bd0d90f8d0a9e07280fb1e4a2224092cffd1e9a03c401181cd024a2162008c2d30021006600885c3003213d444885a28033006407281df8da2102a00cc737084e039400c82eb0816041620189130ace292a00ccf25039e04147a68018820b3c940e7809281f70394205803f0be1006600c8d4c802329e400880e51e4a016c07d81df0376035c7928105039a008c136c0f1111104165df81051725077e4c280dd104103ee53c805b0022039479280fb03be314419c8913039a09b40dd8821141e10ac0b58ba284db19d453c41df80b62d942158a0f0376073c5ac40fb939a29e402d801101ca3c9407d88210376095482b81a1033a2154833880081f729e402d8f2501f6077c3f6892283bf3c9450a826d04de191435b90c703bd09b679281a103bf419c50840fb9e4a109c53c805b002206ec12a90410cee415c322819d0c4a077c11b85c305ea0b1c4af401194f2271c07288571e4a09b402d80dd002210145b2919510cd00464e380e51e4a284c54c84b715a2095402d87b1138e0c5c2018011103a03ea136c0e514f22174205831708c6010c4c54019908a041400c40e581ca1fa413684f315b109b63f485c30b4615fc56c40e58fd2170c7928a7901ca168c2bf89c7142609b412a805b01f7225c4ac40e594f2)) (q (ReplayFast.packedGroup 6 0x18403281fe822f007c06d86eb0c8218c403080650eea1f4c3aa851913d240fc32981fe822b42943a2405f8f0a1bac02f80f58a2a1b147ed801f13d23e7439d405f8dd61f543ee86c50c82007c02f806700ca14347dc85090fb2155c3b48743087e1d6412f860d03d6039640e862881bf007c062c1670b1d007e00f8719018a1e143e1806300ce01843dc83f702d204d206ac43117fd007e00f87e081570384014401f81be007a053c5811099007e05f811501ca007c8538095087602b200fc0e51d9603948d4811500c2019400f82b31896029c2cf8c33183e03fc627401f803e0454072878700be047449a8d1123520ef47f880ab23aa08840218f73056a3c1c7b28d1301aa055487b80f50afe16442c987d903a21f5a08ac08301cb1f3c3d1806300ce01843e187b917e63f047b040df80ce019406f82cb1b0e039410681151ace10cc70b8109179104562e08c81232217042478491086e3bca072c5c1190204540728c4c822b01840338115185a0b2c6c3820b187e081c62a81ef08da048c1598c63022e18ec61b411780ce01840ec8b48822b170464080e5a322462c8da40df818a037c07280f905a6149a07cc2c51b0d03964b280df8ed210cc1628d870a0e1704030806501be03947ca86e10fb203e43be879f11e63f5c3c640f980ca113c3c487a90f7e0c942bc852b099503963ea85c10e7a1e8c03080650ef618cc356844f0f1212ac39740df81ca1d4c39e80de81cb3e5406fc74d089e1d42069d1ad0925031606287e1019710cc00140c58f9e1f8406280cb089a141c03380d31d8e1ee2069c0630d42184c09985c301a6421438940d38b86019c3a587ad210a1c42065c0030836019c21a87630d0a1d72062c7a90eca170c3d687710bfa1c5477491a90f3102ce28e8faf13be17444ea85af08310036006917c815b020c3e68786815702ec1f585250f99016653180f880a33da4112402980522b9c7da4047972a155201ad0f9036500c63488773119100664ef91d302d62032008ca8516ee3fa4890400b9ec60be2003ce7d15bd000e01885c3006a000c79280110592128400c800b000e011c4d383eb00a211844d3874f03420314544805917dd014623083eb13be474463b91551d65011e00180350806102c07182c920622ffc79281cf212600644904031806a00642e184e7017d000e2018003006a170c2af85a309763ba2001c193006a170c0d7852f2052100c20588fd0cd23ba438381830422002c1bd8019000e000c1f5803108c2014419a83a9008e1c0441c9005106101465f78047075e0eac1d98e988063002c00c83eb006a3c9400882c90942001c281842517f217ac1ec8a268007002c2e1803506f6100c2af85a30592412c1fa8019000e0044792833f134e000c18f80311fea0cf47dd83a9008e26648e888f50af2037c7c38a0c808f00d400380510156011c6058e0503ae38fa023c123008d02ae6248b4d03ae315a028cbf51bfa075c719404781560f6c09382fd1b2d000e2e189a7067e00d4201840b11fa05d416483f51e4a00442508123003214dc2308fbb008e01442078003015a34542088e80815b00e408a8d6902122f2a028c019000e0044792899923a223d406f8a1d08b6289a023c4610cce011c46f8b4b081a02ca023c003184a104463440358b86182402384270b2e014425c8035014b032c351405183be011e205804700223c947a680a518a2006400580070b861d3c0d080ad018a0144169833907d614dc5f7850305fe26c44ff405180223c947a68007008e02943a780ad0342035c00c800b21fe467c47a80510842289c0979176818b1b844d388f51512109402840ad92263c940e440a58032004479289df23a2108469480e9101605ac6d040878ab621b202cc1cf0afe136c2d14049825205ac043404788c200662e1848f0b86124c00c81b500163e241f640198b86123c24982d3003206bc1638f7b04220bd40b18f76803300642e1848f092600440da8f25084e01644c78007008e045c17582e70f5644d40248b95040e057415d40499ee23dda023cf25039d006600c83071f9100664c785c300620cf41f08fd88017002c79285c300320164444400b8e6e006402485c3014a46f4792801100b2002c003848d008e1d3a052cf250b86004400c80590e6e01240058007059225943a788e5008f249c5fc8e391219006602380190d9d011e79280471d2a1cdc03ac1af05221d3a023c7370022002c4ef8421008e00640d78f2505921284003874f124e03a48e88d28808f004400589df0e6e001c79280471e9a244c35f91bd08421d3c043892702d61a72023c0110016277c2108737000e3c9444480f1004628bc8e881c900a1002e39b85c30016105c00585c3036a002c2e1848f0016029403a80491e4a170c0088059000e102c489846b1ee2011a052c00b0b86124c03a800b07be0f3a03ac5c3001625946c4910d059206d448540599d2a123a024c1af145e148487986a31e4a09b2018c3cb1f3213cc778400b8016102c4898031101e010c8de40318016102c0088f251e9a00c400386d10e6e1d3c0ce892717f2251a023c1c9022d002e20580110592170c7ca803101ae011c2be8255001610943938a8908422a0c39b825d128d002e0238f250b86004416484a11f2a00c40038ed717f206bc54487e50015011e2e182c91f2a) (ReplayFast.packedGroup 6 0x3fa43398c511f6505d61e8881682e702944e689af137e267c1c488a30846145c8cb40a5814a059c40240a5814a12d439240a5818a1bcc35589df138602948aa8fb7139e11fa0b7c81d0319029625288a70b0631647f480a50ce5047606286eb0ad61a0c2d7811c816702cc4a3416b832626842b586330a322d9c49681e30c19059629083a682bb24542a585530c3d007e00f8f0e82a3007c2e4408f803e023a09ec01f0bdd04be00f85ce800313c409e800102a20f0c252812e82a313c41b0813d800200ce199853a8003000427885f9094a160c27282af06ea00cc1ab846522e6391c7498f39027a31841cb897a806713c473784a509ca17e41ba84f11cd217e42528e47097a395409e85b907020e5c4278ab6800305740008529094a13c42fc81671c8e0d847ea83d10f950006278815d0a5212942fc83330662137c0a880771cde059c19f84af04e212f472a8be90a160ddc0198e6905fa0e042c783190de219ac33685d71e761784000854482bb129427885f9067e12bc2c18e7b09ca0abc199833102a22fa473783b11c8e395409e837700660e5c1b98e6882a30d5c0b38e728263160c252813082673dbc49d8241111904c612f89168057160c85684db026613fc1258151026200ac417413189fe04cc26988a6805712bc26b84db038e3cfc0d6847310a6395c01580410836217c0ae80a9162e2f745ef82fb0a7e2d841c881310bda0c720aec10313dd04ce27f81330b0642b4445824b09b620ba0a8c1510267160c856813309de2a420a8c9af0b0642b439388c9049626ec4a38a3905e2067428c8915134211dc31986590dae38746a7870f1d920ec43cb413f8342232209bc5150ada1842099c24b137638a2097c5830a76138a096cf9509f5049e4b08e3a824b2ff42d08c00822f216c02b408b91da045c578808b14fa0b4c57489d5023a287412a81a117f62bba08ec11715e2022c53e811d104a293a08ec9d5022e2bc40458a7d023a2bac0928ae9092e23b48b380d720a9049608b8af101160b4c53e411d822e2bc40458a7d023a0b4c574411d811629f408b8af1131e2b94279817113aa0b6c25788ed0482378428a81a10cae256c7bf8c9107a240ac3c38a48822f275408b886301ba049413786470dea0472092c127230a259a08bc08b14fa045c574812d2236162c3758641024a119c3ce412d817e049e08b8ae9011629f43e285dd106e2bac5728ac506021bc42eb81271546090c5774127811629f456287c5106e2b9418086eb0c1e107c7f48863093a04cc0938a1d02264254527411da236162a045c11d11da04bc578858f0dd61acc0458ae913aa06848638aee811704bc578811d0b1e1bac320808b025a064c85289d4825b022c476812f15e204742c786eb0c82005c4ea915b12ce3fa48208862811704bc578833f026e04b427e808a825b04dc5758a1d025e2bc408e812d0c1a0d8c577412d91da04bc578811d0b1e1bc4312819300b604b40f04137943a23b402d8583025e2bc408e858f0de2189409b819303c207740dc8241149e0b441608278826f129409788a715e104d60ed817d04660b3c17b81c4825f04d4476805b025e04dc8d089d5143a095409f8523112e259a09fc33f026e04d409791a1133904de527812f026a13bc476857f1f223c445518ae507a605c4357865f1eba259c2918148826b23b402d8ae9026e2ba4476805b067e000c4ea81a1026a10cc57283d9027e218c81580dd0aa104fe001843305922f8c5d58feb07d614940d7413593aa23b4001805b025e15fc2d082a1143a095444b8967058e3c445628ae50bfa03a443184a1170504be476805b025e2ba44768aeb067e13ec09a8ae90f1e04de527862113a904d650e89d503761f6c0d0915c825f23b4575812f0a42148c5518aef12ce0f54295823d0a8e1b5c35a8365158904be09a812f00061684476805b15d614dc577852b17d504d652788ed0482016c08e813515ca170409b83d107aa2a8c2df81390496084c8dd41398fc62f5209bc11d149e23b4120813515ca04dc0b480f910c504de52788ed04823dfc2868aee826b0f640b891611efe19742da8cc4825f23b402d8135143a1e3c09788ed149e0904575852315de14dc125852b1c8904d657588ed026a148c4b388c113a904d60dd827118322422097caeb067e2b14404909e825b0904527412795ca05c4431902b01ba2e1c6c2850b0b1e44c437a8193026e0b8c4b34125802e45b43f988a6823b109456241178a2a43d208ac305061a13b207ac2c70b861e3c41389a281bf454c27c40a3942e0cb447040678782028a032c9b501fe04245c240619226010c15690670359017e244852107ce18b409f85210c321cfc273864a803f037c37580f50fba007c02f86c70dda031202fc5ad003e017c2b5806700c2019428687d50a1215342ab87430b161bac37a86310c82197c47987590ed209ac6f0868304d204b40c989630e31018e2d681be80bf007c02f858b003e15d43dc405f8f0a017c3758115022e007c06d87d3022a1bac08b89e920ce1bac33d860f00c6019c03087c917e604740998716823b3fa43cf4117858e007c06d86c50cf6019c03080650b5a1434284854d0faa41242e287cf17e61e8c7f4844b0e31045600f80db0dd6045c3ea86c500ca019c2868509092a007c45e86410c62047408a8746823b))) (q (q (ReplayFast.packedGroup 6 0x34784881d1df904d61f5807317d239bc1a98134845f087411480db0b0e00bc3af86cf12261afc8338438836f1c141df845c810f022c04391d108a2245209ac229032604d402ac58f0dd619043b781b70f7646c402a8f52843b08bc06d858700e600bc10e906702ce0fac154823188722f1a10ec22f00e608c4217821c846308bc0398229005e064c2c3823b01ae102c1188438847710bc89842318592459457d80891fbe3fda117c0db0a4200bc87983828453036c00b90c1090e320a0dbc54f0aee09a44c840db805e01cc21781b701b6467c045822f045201cc51589770476090c2de8231235e456406b844f02822bec5598ffd15aa29d41ce80e90c3617d2121d125036d08ee06d91b6846728ac148900a846328ac85b886e845f08bc0dbc0db0b0e29fc27f8439036d08be11785c501b601cc11889d1156508c606d8a2b0aee2c2c28683d5131208dc3a0809c845f08a406d8a2b10de09542bb80dd1d0d08a606d889d0b0e13fc0398587055236ca112c5810b49086e3b58072835b43e45ff81ad0b36139a109c149048241c20bbc1a102ed083e215807281ab3f4406a420d896a02fa0fdc2c51a3906fe1ea80728373145408e41a388ae06e20b9c1a3233103960b980e4829b060c517886882930684801413f891a1e7207cc4fd1ea903b61a6807281a70f3438440c18a562c2a059c9a9160901ce0608a8d01a601cc059899d016626bc07685c100e61c9c5448433000628e407c8fcb108604ac4a340d381a603b43f880b281a7030454680b3054223244d780ed0b8204fc5448a39034205242d085150482400c36a80d2829302cc4be80ec827f02cc0768581117103b64d780ed027e28e2076c0b30f5a03b209fc1491512030409f8727029a29ec349414d8cae2a1c0b8814c829304fc54388c9048205240df865722c106fe0608a870ade1c9c8068683107e0e0c534414981821434545413f80e602cc0a4813f11922a1c3938a8902ef145412090031fa6195c36a81770a9104fe03980b30326383c09f40ed816603b44d785c300e629e47748a8713fe17f442140ed947226bc4ff8255150e1c9c0df884303f603b4832844d011503b654389af037e210c0fd80ed027f04fc54440ed93fe095454380ed00e602cc3938e0f09de12940c9906508a63d5453741fb8a2a145c4a28a891fd229ba0dfc1bf0a1a2a3a0dfc56f0e4e403432b8791119105366f088c881db2a34060c9af151e143407689ff01821c9c7f186c121562322076ca8f0182131c05989af0ade232417f850d00c61b542a282410f5a28e2060c0c10166000c04580b3089a0532060c073016603040458451089a210c54382cb1b0d030651c89af1192251c54786230a8501ce4d78073147216f40768a890b7241244a3820d018203b4544852114de15bc8528f1702633c7c04540c18b7a03b454485b92092251c11f852114de2a3c2b7850b0e4e27fc464819d01b2097c0df85590116113c76d83950e1a030461740ed81da251c0398a3901661c9c0989141150e1b548d28ec8837f08ec2de850b1aca09a4166864503f60ada0b7c4990c8503b6292872714de23247e9844f011501ce54781bf0a4216f42dc9049119205bc05989af13fe251c53782e9118206740398a8d108613bc25080ed155506fe464816f151226bc82189fe82df1eb4059414d88662a1a09ad15513bd02ce548856b0e4e04d40df8a91016604d40a6822f04362a243309067018a1bd432f8a371fd221043c188c8829b1c9c06286930dd504d64d78a91026a084c544413582de2a4405989af0b6a2a3c107802f147209c406286eb0de21bd446486410c4a175c32f82411bc23d242a291d7029a04d444d82fe841f05d425a89fe82df210c228808a816702cc544820f04522a441128fe9002e1e6c0d4816e844b02cc5448229041e20f483b8224841f02cc5448229152203143758641046202fc41e820f0ebe035c106826e846308a44ef844d134908a65488229045f15ac3938945037d08a60598a89152215ac393821b0f26031437586830cc20896810816e843715ac03182198dd60312059ca910e4e0314375869304322a4405980c50dd61b143598a87151e11544b5884284332a4406286eb095e15ac3938a6714921a0a109d0351191083e3fe8942841b067446441ff89fa0ed20efc24b1b69077634185b103b716b40ae89e883a324c446441cd8b5e111a0e2c5af174906fe7a880c48373145c0ae41b78b0e3b42043c08710b106660458b0115fa014c5564197870a458a0bed01d1eb504c68a0894d026105e6227891482eb09542bb900b0326005c12480568263068c4c1403387fa3e4a015cf3d016100062c1817503de029400084a50b0e00cc0158f54806712942c188a7032605d40f780a500660314098851902ba1fac23c862a82eb12942c1825f0ad205d40358173103905d62528583114e064c01980a502ea04c47ea8178826312944538587058a0ab409881c7124905e6395815c82eb000425285831eaa02942c3802b855a161c0158130814b0294856417383520982000c5830002177483580a584be0b4416088da8067129405285dd114e05cc0198c2b08623162019c4f1035a12b4019857082e741ac00040a5894a229c06286f10bae02940b9852102f2092c4d7899f123604cc0ba8ec882f341dc2528b8b0352) (ReplayFast.packedGroup 6 0x1bac320914e8083015c3fb400980ce0b0430682d112f2045c02b8067008200243e08193040602042e282f48103015c4ef91031229010606286eb0c82161c29088e500821d7c4ef84671d3d015e00f88ff00ae3fa406286ed0ad6022c78f88d880af015c43f84290189015e03385870042015a033c081005e007c0339067022f007c47f4081805e020408f813f022e036a09fc2c111ca00244518193027e05d40d187e6827f22540ba88a8823f007c0334081805e007c040806793be019c47740818b0e228c04086e301b502062e2830b0012064c80588b680cf05d4456401f818a1bb400f851b0ad6019a00fc01f018a1bac35980810012064c8638ab880d7035c809401f823e0204062813f0dd61acc86381931a0e01ac37886c10dd2022c01e84990b5a02042b58a9d0f4226fc8848ab507ee066c2e983650a560964193801e80d70694017806b04be160c0c5819990fa15a20c5c261034a01ac16188fd0f6e052603e8146827f020406286eb13d2052446a40ad815a4752040c4eb037204fc2da876d032602040c5811f23aa022c2288872831704fc27585b50eda064c08f806b004202b4292825f058602ec102818a81770e941d383bd200e18b48e240ad8a4a0b0c11181eb097e1e1c31680bb0159020627580c50dd61b142da8499023e04fc3b68193054a14947e5825f058601ac0108587033206c41d28081031e07ac3db8403091210e20c7c25f0c1a056c0c785c6836314941b4839921da35ca0ccc11f058614941cf83691ae6078c0c5ca451e06056c7678408827f031437586b3094e064c36289e90a1e047c24c82a50ad6143c40d81c50115047e06286eb0d6612cc8e490c6822f0084216406798fa022a011ca030331002e83380671aaa008c16c800a8047002c03380231aaa027481d8d0f07d20f8478c82a880cf091c81d82c91dfe08540a18117221a019c6c441178862002a011c4370005002e06582c90046045c0398f8f0b8a0aa408f8d55001614b438384ff001236bc586893f11ad047e011821521e5045e04e82151dfd008e1648f8f0b8a1e040a1851f01de12d406584ff0552268a002c023000904162b785da81ef022c47a8c8681cb01ac12f80e4810b394c72684411a7d01ee5f7835f00e501be09a8057800207fa010c057086a000c01082a300ae10d401084b11e41015e02b81fd00f6015c0fe90a700de02fc0fd893480f7020c05f405780ae10c43ce813f118a03dc11c4057811616bc01080570a16148403d84eb02ce14cc5b0407b80ae1484285808b10c2265c586856d010a106c03d840a810b16bc34186a7022e2c0a03dc0570a4a16f408240578042015c4cb84b108c20aa43bc4075855239da02bc02100ae3f0c017405780423f1c275808b0b8e059c2c486eb0c821a6403a853311ea015a03ac5f90a6e1d7c230802109621cfc30c803f01922fc4172808480af128c26783f307a20e7c1b48445225a15644e28ce510a900860c5802100f601d402b805d20fa415448983e522661cfc30c85bd12dd01ee03a82d3055a01ea03ac05700420f8c4128041023e102c05f80d7035e06c4148846100ea059c6eb41b188c208c404585af035e2c2443589970e1a375c4ef84211395047e412804100ae00841f183dd0836062c118808b0b5e316429e912f16c2047a0c5c02100ae0f8c05f411f88c206bc43589971b02376a020c0210316047c0208c2b06ba439a0c5d1bd06ba320a08fc0571ece183203dc5f9004225d41ae84030ce246f202bc02107c601ec08f841b086a0d7449c82ad12ea08c404585af08c2015c73b411f936630c203dc52500de00841ee83e5212a047c30681eb16b6046c39f8f7d14ed015e4cb8d5d11e900860108525074e015c1948229086a0d8427c86730192425403d41179e5a21d2042cd0b14621de203dc02100ae14941d38329086a08a41b084f908621a2408b4057804214941d380811f1a01bc3c3873f045e015a03ac08b0b5e265c47a8515010d015e2f884351e0e0df41b080a1079202bc03a84010192015c84a82ac80eb102488a800480af42e42698992804300840fe807502ca3c4c02b837d012e010405f808480af148483b915300ae1a34530407580ea07f403d8c5900b901ee010807509f20d8419e80a1015e13e40d782428043008429086fa804329d41fe801300ea08ec010839f1e0e0c341b084f90b06045403d827f0ad101ee2c1818b00ba3c3417781c3049900860d88a7503da0ff40098025004e01d40fe839b004213e41b0830900f611841228dc91cee35fc23a8e6e848b0a24121407b89f228d402e8f0d00f611ec140824385222aaa010c013004a0084187827683db0ff40098025004201d411d83a702ca0e84783830d06c213e42c184ed031609dc13f81ed00b901d683e83fd05a610d41b3835f09e60cf405080af00e908ee11d907d086a16042b38fbf073e16e44d38536847708ec0fe8c590a6d08ee29b85f900b908c61898861223a40d4299422f8ace1c6c131422986ae19fa057c6e7015e03ba10ec0730ee6079c0d4c3bf079d04d611480db0b0e0aa409a864b0352087403987731e86079a10ec02f097644920d4c22f0b0e0aa403983eb129e08c209ac587055200bc117821d0452036c039881f0352419c1f5813509fa1dac11d82430ace10e4203424389b2221477e423b8352)) (q (ReplayFast.packedGroup 6 0x4400080d5055603640dc908a80fb159c029800b002a0b1478181eb028a01f43db40538116014c0bc80c500de03641b78011000201042d780d90a36041478d8ec701a1014e062808b1d96044c010822301a21594645401180de16b40458fe90022036422780410ade1bf434f805302263b54051c3f701a1014e008808b1fd201bc02980d9089e16b4020856f0b6e197c06d80f71e920b3463e8f172122438c887805680a7022c0058461001601bc7f48053031a028c2ee83eb02ea093406c836f1d4e0dec0cd8027039204520cdc3c906f1028e029818d0016062c09f8537039e0aa403b8e790146116c0cd418d8c1a03943174053801601bc7f4818d031604fc06c80530d8a1b5412a90b4831b157c2ee818c84ab0f5c06240ad84aa3992028c0210a4a0e8c05682cb1fd201442ea81b280a332042e180210a4a020c16580511eea47143c341ab871a3eac34586da82e706ac8574167a0ce03ee07d8f8f02e503ee000816701ee062c0a080fb008105ce0c58001028205ca12ec33d004a004c6604215a15603da0b9c04102e601520a0c0d7019609740a08258816f0be42df80b7042a11ea0a0c2c902821fe456d425d81960aa406584b504b1096e60a8949171d096602080dd0185095673684411a85019603289b51a5a03f460941978196065a127c2391cdd0936062845b01a1092619f831a848f0cfc1954073864201ca122c34100e5090e1a3807284770d140394239869201ca119c34b00e508c61a78072845f0d44039405b80b601ca114c31100e5088e1ec807284330d0c039420986a601ca102c42500e507fe192807283fb107403940ad804202b20fdc0cb0dc5006e00d81ce83f3115465541ed902e01ca0f4c43d00e5079e42687fa83bb113424141db905a01ca0e2c13f0a6e05ec27b8ea480c300840398521098a09cc03081e68387022c22880c283730c5403941b18fbe00020d2cd770b42363a0d1c75700e5061e4658072806b061c01a40c180420302000c0011619028e00080a2800f0004003419b80021a02036c00100d9062e0008b1082ff0004435417b80021c0a0bcc0010dfd05d600088c282d700044d54167800227e20aec00116110536000888a827f00046c04135800225b2098c00122f1047e0009120823b000454241178002272a087c00114110436000895081f300044de40f78002241a06dc00114bd03660008aba81a3000456f40c580022c0a061c00110e9030600088d6816700044ae408780022462040c001103101d600088b480df00045894067800204341858b0c802300040084057800228ca02ac00112fd010600089ea805f03040594023848227d200fc17b03d1005e01080f88013090448e4001803e005c000801f005e005c0338009017e3fa40b380c50de61aac37885d70dd61b14061802321e228c43d3402f9f76005c06286f30d561bac362802f00ce007c004860d00aa148c0b380410326082402b80c30046145c04387a680af1cfc30c4055802e00bc00f825f0c1a0b0484a82d10b66460c671829f0aba05344534017805e019c00f80090b0e04d40108017032601d4037805702ce16141e386eb0c8201546a58a7309521a3440e856880df019c05f807522ae007c09a8021002e064c03390ff1faa01ba03ac01f026a019c2c385dd09e2059c040851308c201d2040c067003e04d42ee80be80af0f1c37885d713be27a402b89b915620fec85a406f83b63d4a02bd1ab21e100be2c38067003e171c01785231f9500be033802f003e0024099805702fe0314375856b002e064c0ee8017032605fc01791c1139e03640684067803e0204033806f0102007c2c3804100421d7c83b81350002010c51784fd114101be040806f003d036606286eb0c621bc42eb815d071e1522068c0010185020600f80170326022c7dd808101b200bc00582dd01a2145c06d903d1321036e28b891481a3282c0688ab881b3007c04580170326002406286eb0d8a000406180d913d246044f340d98116145c7dd81788187031437586c515722ad48eb878d0482078c3068a408103022c2b58fd50102031406c86ed18fa254a040c0c3005e02040fc40d98012007c00b80c50dda3f54045856b023a31f44c6847902d62902061cfd501160b7408e808b05ba007c00b8fd51f76064c004832f0ad63d4c2bb882901b2282a040c431026901be010813520ce015a00fc01f00de21bc04080c50dd6190400f8291229e2792040c01f00de002404089e510de030c010816715663e7c3de40c3803e21bc06e807300b610bc06286eb0de61904300826f0222064c0b481a51f1e2962040c167003e21bc5858af7233e043a037c06f003e2c2c061800b01ee036c515916b0dd61a64010801f01022aca07bc01f00162bdc045844d1616143408e40c3803e2794037820d0465020607b8ad480df161c02e806f018a1bac320801f13ca3fc406b826f032624f48ea406f818a1bb400f856b02622aca020c58700820692004c06f001211b405f856b120a22343fb825b043101be482806f026a031437885d7022e03940398009049e240a037c905001215ac01081670b1e1bac46c845300c5019e2c3802100dd010629080210185002603381170012010402bc0210a42161c0398001102a13f415681e68083010406286eb0ad6015c298889480af015c0d28193018a) (ReplayFast.packedGroup 6 0x4fc045824d08c23ae412a80d88027148c27e880900c202da003c13f0a6e001c059804d007201a400980210b8a10c43ce803f1c11004e010803d0042004c0198089012e0de2034c069016600841ac835b011a00f4013801317fd00e600380b3004201b401c835906b60234709803c811b3f2479b8fd880db02cc02684bb00da43cc36e406d8c9602cc027c021007b022c037837b049a1184757836f01b100e602a818b009a01bc24f8007016600840b585730072141436386c50d6a1b54266803d0a8a01bc0c580b3004205ac0fb80e5164e37341c88812807b01bc010816b0a0a1b3431b8c4520a2316c0e980f6807312bc0f181e5007231146328c6b007a07c402782fb0492316c3328f711ef219bc0a880bd08d631bc1dc8247082603bc6134039895e07d40f98dcd1b9e36fc01c804f05f63dc47bc82490cca19bc0a880bd00da37643bb846b1bb501b60108431225211a40778dd51bb63374209837e800f02cc010816b009a062c03781310a6e04fc24f8b390172030403690e50982377421885630d1a10240e1808d204e001c0fa8c70818301bc24f80210c96037c7228f7915a6080c1bb838701f20304086857b0c1a043a06fce910042037c1bb8eb101ca0e1c1c08f391d75039601080c1047a043206fc021012e02847858e1b06c23ce464f838718e207cc08640b9827e14dc748802106ea3ac405c864b067a0efc75d838101b102e609f853700da09747bc847d01ed02ce02684fd017214dc09f8ddd016646cc26040b3831613f407b8ea503fe045c0ce80b28173062c27e864b067203dc06f81ff0172045a06fc05b180102e63258339009a13f403080f7017205040c98055047a09bc322862500b6078205cc4fd016f0fac0ba817b1d3501861da87ef00c210e2026c4f901f6062c00080b700821454002804c816f000424b817f035e057459289d90022070a02eccff00cd00a602e802881231d9c85a404783ba022a022c0030b42032c279804522521cdc42485c30aaa0be4164804701720e9404b873f06f9011e8e580af0f9a44cc56d4045808e13cc00185a10b86086c77a80df058e0bcc0228401016e3bf40728c5105623e1404840e5858e0ac40a140458006170c2d0804701be0b1c02280b7028d01162e180030b4215fc27980470436136c26880df058e1cb420483cf1fd602dc2b3809b0422081c022819081bf11ec7e14091810a022a023c4f309de000c2d085c30122025404b821b1dea0f3c1648ee9008e02dc1d08526810b02b4041c08504620eda03ec5a10805018e05683b70472397c6a084411cb1014e0db83ea802f40e456c400f849e2fa2002c7ad000a1eb400780e5023a07bc02980410c1a425408981c30326082c77f808b049a01f2007c0170026003c3d682d10c1a04fc0f7805300de078c0e182c320c6079c2ae81730361005e3d682d10c1a04fc03781e3212a044c161808b002e059c0f38461049a157422480d90042037c39c40178c1a082c04587ad05a204fc03781eb03c6425408982c31dfe079c12681b30aba112400b80d8800b010400281150ade070c03781310a1a3f8c35b80630c1a078c07b808318f2160c0c6800080c715bc00281c300ae018c08d91b90001046e00281c302623f4c07b406380de018c35e82150315045608a800500f304c4000811b0d5a01bc24c804100f203da08ac04100de143409880050186036c0e1856f1fc60454364825f01ca062c3c681e3239e0b340b482e0822b001402081c30262096408a411b8386198a08ad17700ad01d68bb807481ab352475b84411d5102ee10781288157300c2208c0a814736746ca84411a71020e0c5806f027e204a014c0410052014c0ce80f68053014c28c802921e6004203ec5af0ade16dc4ee81cc8053022c014807d00bf113c06c4029a10a171c010805f010600a415681e88053002c00280290d1a130c84282c50c5a063c2ea8183101d020e16282ab147a1aec0f4405f8016421400280290b8e008434684c30ace097c20484030556017c0f4407d811616bc02982c50082036c2b78fdd0b6e015c12f823f0cbe18dc03e400b80160042026c057009a03da033c067091d002e005805d000a149a03ec58d1d89002e879800a80cf06d4235405d8b7200140334053800a0152014c01521e602fa008c005017d002e002805c800f04d4817400580de001404580d107ee001c00880010566044c2b682c5072a036429280830442008405d40078116028c02980050116044c0088001058a002c15b856704a6097c003807d00de16bc2b684990d2e1a6c014407d81061a1c4e8400b80a6002c002808b0236044c00a80110002078c0378499123e0454365869f00533b5406c4005802200042b682c50116001415d90910572078c129806f09323b2c08a86c70b5e001c0518696800b014c03e800b002a00142b38f0303d61eda002c05300fa002c00a8005005101f616291108053014c00580150052009c03e816300220b1406a846b1f460f2c36181c480fb014c00580150022000403e8fd11d960014014802701aa01bc05581b901b102ae029807d001600541628fd100223b2c00280ab0116051412f827d1f460de4042414580023c0c8bf81e30d8604fc2fb400581c2001208ac51101b102ae03e80530016005416282d702be33a488880ab004e014c765800b002a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c8a04ecdd10212354a048c09103ae00f2048c001011a10d4169809d0cd2024204ec03d03b2374c6d5800109e6000403c8435039e0a1c3a740919c0604246af408f80060a8a046c00120aa000465b8807195208bc5b1408985a60002042c0030109021e0018a46810b0a8c03c4081800605f203ccd7900f22f8c0818d03194a031c10d8f6b1dea1fe4056808a80f300045f18d79021210d4735403780de00b41f584610006088c01e8b3516663acc045845b089a291c01b8a9c80eb016c5f440738002106c0d185a1034a200c11d8d7480a3000c09981de807b022c00188e3007a23dc22d844d00a2231c210813309010146482850d12f2238c451856f007a23dc02888d90d2a1a7c829808a80a3000c00088e3114615bc01e88f7118e008402881fd04462d0c3fb4049800606bc1488133049636ea01ecfbb000200f44c7890300ea23fc02488d90a3624142b6807900e500f603a88ff009200f203ac00105a6000402488d90b8201c43708903037e238c2bc81ff00e901e6024898680eb241410f849f012101c621980008093000421980010b8201243708903004201d429b821f1206238c40a820500e10126451804911fd01d600188a3118e1494290888d12f223fc09587f70e7a0c2c47f4073843e05ba024c021009201cc3fb800b0006231c25781af111a4724099824b164604aa039c0010092170439e4049805a14541118003118e05c447180478ade011a01ec8d90372261c7708904805b000c52a89df005a2bdc47b805b0c4100b6000802d0fa21a3401e81890c72391c25488fd035900f6001800100de00f447b824b00b604e201ec00314aa090447b402d800621b40168a54806f145c5bd402d800600f441a806f01ba00b402488f6805b01bc111845501ba12142ec8b3b16d61a9c35486a50456054c30786410bfe07e4820901904de09ac12b81bd2272044408580a9005a0b3c0fb85570ab2193c32686510bf6185c09786050bca023c07581a7045201cc181811906d600da037c205041e2b3a01ec00100f205a44e6803d13ce01d410281ff00dd01d6000807900420b4c4df89e508ae228c5a78136807b00044e68079007a10d401082d3131e26fc1dd89e513be0f5c2b68421164100f601e89bf0a2e00f41c4807902d2333c7bf403d939a081403c816900ea0004219803d114501d64e6807500f3000c4cf407593be11540b681fd04461214357865f1bc2228a037c85d00dd01c60ff8ea080df06946c9405780021704247404980b642cc6f040459b86370411d8baa800700040458049008a000c2d08057086a032c230806f04363bd419d833901420094090808480df00040018049086a01d4022806f0196170c03884fb07d6181c7ca40758002000c21a80cb07f101c600080cb0b8606bc00982c11f2901be0008003086a0124022805718a20ce42d080cb043613ec1f5852122a10126160804880b3117c1f5404980021e3c02b8003086a12c4024806d1dea0f3c1e5808b014201640349105081101260008003086a015c065878f1fd601bc1e784b10b86068c0248001000610d406583ea80df0004001878f0962032c21a83bf03460fac00080cb00ae170c024c52113a206bc0248aaa80bf01a404540598002000c0658057014210d404584011d9e11840348ef500be0162036c05f00c301c4745405f80c22fdc1228c0080af000400184350592017c02b878f0942106c036892f00de01c41228231024901c674d823b181901be000806d00060b2402b878f094201bc6cf8d2701fa3032037c0010196170c001843500ae1e3c02f8599059240ec03691a91dea12844978231180e22ec1c080e101c61004843806f10461184045806921d60ac413a8a0480df009c1328199067101b60008003086a032c2e183ac80d3096c394823101a9018611882391d05017e0008057019603d405f405780020b2400184350196170c0228057025a0faa02bc001000610d416485c30b42011410d833b05f23de427384fa80ab0004677884e809f087c481400f801e3982026ce610d223e9c0074041979a08bc70e403d8042016c5d14039a33601ea014c0bb0e9d004e00082d307d5004619e807a80170b0c00085c108663b5c003c0010b8238d477280668003001c0008114800f001c045811f0022015402f800b008215bc2d7813f0db1002e020801100aa03442d7856f0dbe175c005801308b2093406c8ec907a206fc3b0905e802716bc0828f1b00de321c06c40118b5e000400580210a4200a40e18011010e3f8c2eb814d049615241e881ec8023004c2eb800b0022064c860818b0a8601ba009c65b0052070c2d786df0ade02040b4861c802308fc00586350bae0804764807107a20592005c00b00f1001e00080da800b159c0ad8ecf057900060458005000e01bc020814120ce000424c916701ed001e02a8007041a004a003c007019e010408f81c30b5e00140a08010802700142e281fb0552435404e8ee902763de4749846b092100463c58074800b00440028013008100160038583000a0292019cbe51ca208ec72e401381a2031406185fd00ad001e01c8007009a059c00980210a7204fc01e804f007201340038167002600848c58032809f013400381670026148c0278aff06b6384a027c007009a059c009813f0a6e013a01cc537009a001c0b380130042) (ReplayFast.packedGroup 6 0x1345e68c81047a0022011c003018a021c01180e900b62dd2011c0030036031401180cb009200cc0288adb1346100403e80351902010a026c00300fa01d2021c10b0ca9008e00180c50092010c1f580790046073c03b4043807a006c02480032352073c03e9083009a1a4410b811f066d008e0df8033044626dc553401b8046000c02480c50036025c0e7833b15b6024410d8073022a04343478691008612e40688f0c8037008c0248adb0006031462880590672086c039811507e20f0c00d810c8047000c02480c500d6015456d8c510da20244845811f0d1e04340398023172d024600180c518a21b4419a821b00e60454347810c80d72b6c02cc9130391014625280bb1ea90126038800280473d0c11880788037045c09740038036012400180a3020a047c02880a901ca033c0e78059004637d202ccafd08422b62028c01b0006012408f811d014600f4059805908d201444f38091160e2bf428a8177042611c459840518092016400d8003046e00f4035805113be008407f809f87ae26fa035c059009202cc57b802101fe0f5c55940518342145476086b90d66197c31386d503c2152402881091bc1016602480b3014600f406d8119014a073c2af8077013e06ec4c88a2b034201ac8cc401b809239cc05980a3007a006c08c8059013f2c1c5168b0f2086279a02cc0030092028c00d8119039e041473a811f024a027a024c0ed0005010611180788007000c06580e10172029406d8048800700f4001809100b209040208e2480b3016400189e7012200f40598b0704821454594821302ee0f4407d8afc80b302a406780cd0079000e00180c7039e3ccc0678119015204ac6da829101660122028c08507ae008406140038a6e00f4305868f0d2201dc0dd819f022e000c5e6804101660d6429780791c3a0ec419e805103de0162073c9df01ce2bda02cc3cb078a389c710847102ae06ac220810718a634f40648c9c800700f400180cf023202942dc854100f20d6402c411780ee04b40cf40ff807a01e408a83eb014614e407f8051018e01dc08b8359033e049c096c1950992426a093cab513ce2c1c04885170425045e08a83eb014600f407f8051018e1a4207fc0a3016602a406780cd839e1a42028c1af05220142063d01d039e3ccc0678fe70149028e05c80e080930124063801b18360332024c0cb014a16e4070801b009213540298079014608244494049819a006a019c1d107d601e200dc01b0196038405280b90b72012407f90db00f2014c01940ff8036038405c80ec8093006c07080b909aa39747a280ff00f1006e00d8e711e020a4c05e8e751c223c0482e8eef1256058408b81cf0e62070200dc01b009203b4093811500f1049e1e8812701660d9a093c03d165e2bf423789e71fa62c1a076c115018f031c03c4049807a182c799883a803714dc0938e5d013e39d473980ed003616e405280cf039d006e024901d025a02942af85610036473a076c0b303fe03b2096c5bb00923ccc04041279cea39cc09680cf014a16e42dd812706760cf409280b30a5e0204024412d9cea39cc0e78125024f047c1df8e10824b0cec19e80b30a5e1d6c10f4059877e3f9402c40ff848608e45f240ed8a562b72066c0cd17be08bc72540cd843208cc5ee40c7818e2f941188e50818f03b41048bdc8157028409040a380f208245e6409b8136028c096823b024d028e10c822f17a1026e5e78e2d046638c2046c45b005901860468011026a02ac063806100f2049406f807b080603fc26a84db1dea03340458d050142026c09081010145026e8d4803680c301e4008808f011a049406380ad0802018412f8ef51ffe449c2b48f85013602840458cdf220a01a2063c011018e01e4008813706720c2418380f9011d04de03c80ad00c104d603880fa81ff01ec20183cb0ace449a063d1df00f502ae008807901ba00e46068eb5045e3a2a008c011011a00840558b7d01fe2e82055c0791e9a031c14086e70ff23dac09280a1171a022c055815506ed03fe06280ff1811008e709833c8007000c011404d80060132004c0030011000611280008267000c3d94131832e0002097c003029d04b609c8000814f029c000403b800600ea093c1270001006600180188257000c09941258006243a08fc0031ee904760018f5882371fc4000411990ca000208bc7b5000104560018fa68223000c7d1410f80063ec2086c003117d042e0018678820b000c29a41039e220002080c003106903f60018dca81f738d400040158006005207cd0f7000103de610800081eb41fc00040eb9e620002072c5ab00010386232800081bf168c00040dd8b3a000206dc5c1000103662cc800081ab165c00040d18b2a0002067c5810001032e2bf8000818b10d400040c380062902060c003114902f60018250817713bc00040b989e6000205bc003049502ce27a8000815b168400040a98b520002052c5a7000102760018a588123000c52d40858006295203ec59b000100e62cf800080230044000843506cd0046000809100f21684279809d010a00e4143807d00063dd40e58027002101f671e810119ed00e6000800300f213cc2cb85a11bc63dd403e8567007101f6000807d00f10276048808d007a075400084f5013a000c12581af1b710276000807909ea16742d0809d0e0e1b4477582111096)) (q (ReplayFast.packedGroup 5 0x2020c0a7000100e61418000806b0374000403381b20002018c0d5000100b6056800080570a14000402780720002012c0cf0011002e005812a80470d840024019889a113c556400f8e4615040324009811e0002002c00100f602b40364003956a14ac55c40018012046c00180c50046002406780050002158c05880a12396010a002c027000300140008009019e00f402d8b97021e00640d080351755001600280bb094a008c00780328047001400490bb0002001401180bb0172136c0018adb0da21954039810f0032068408640238002008c10e400f814200048e583cf001d00060128009000a00ac011802d0082472c018803309a600042dd87ae808300240678079008202840ac81610116010c14b84ed1dea020a021c009019e0a3c893821a808300c401984d309ba003a019c009019e02c2018c009019e00c2016c023004a00140048299052a2b6c4d18009019e000c03e80bb09b63c1410d8073008a0fac64081328057000c01580c51f5900ae0048025019e00b414b802b052900b6002800309ae00b2018c297016100b626f80c5001d009600180c5000a00240018025075a16e403e8eed005a071c01885630066014c07b40339f5a0092018c00920da1c2a016c005004a0eb42dd8033001100960048005004a000400785bb005a00c4019d0bb02be1eba018c28b09c100b6004802500023bb42dd800f000a000c2b18027060e071c2008fb3029202fa012c005004a009c26d821a804b1024002821b09b60094013c7330011009600180bb0436134426d807d00f200240678f05051a009464081d100821a3a012c2230065006e04380fd0ffd001600180c5003612bc00284fb001e0cec19c811f004e072c0184005800600248e5801b095e033c20d80af09f60bb400085b90b76097c07c829b0ce24074040807f0009006e0018025003600b4011822300f21e541f591cb015e3bbc021810120ee0024067868d132a3fa4799864b0ce2245c7e88262808735dc6be8413198500b600180c50059006e0128acf010e05c400180c50036148440a8042804b000c062809d005a05c401e805b172d002600480f30006008c01280712395009600480f1004a03cc0508023066a3a547fe837d00c6022a021c0730005006e00d802c8013000c0628049001200b2020c0b7059607bc03c805b009a01d45ba8b970096052c05a821b17ba136c26a80771a160ec411a813d0bc63eac7d08b44806706bc094865480370fac02040098046002400d8241044601e408a805b1799006e02480230066006c00189a300fa46a2011c0c50005002600d80490006008c06280c1044601e408a83eb00b6) (ReplayFast.packedGroup 4 0x159c01880010042004c0758009122601ec00382d707de072c113829e800f00b403d8001002603ac05781150396024c01e4005805a100c1fe80d70002004c0758359067a034c00880a1023e02bc0074001805a002c00380950026005401a86e71e02022c0028403075a04541ff86a300020fac4e891bd007600a43a7808d02663682005c02d081600b48ef800904be3bf41ff8031224e0284077811f1e82237406b800f00c1001e004802d0026002c0028403075a001c02b400b800a002c00e801512260034004825f0026009c3db8ecf007e0fac3e689d10b7a447a00ec02d0026019a005c02d017a0014000800b23950056016840a801b00b400e8099002a03bc0068888806b00b404a809708d6015a00dc4610346006c0468ea31d1e08ec60a400787fe004c23083c108d6058c7b5800701321dfc25f81c7030246f407a4027805a100a009c0270026384c010803501b601bc0ed4013808a004c01a80db004e00dc0238085018610841eb8eb5167a022c22d8ebc808f00f401a80db004e090402389bf13be10841eb8eb5022a390a023c03d0a2a00d4013821307a20d9a022c013010e145406d803d159e2a744e683d70425004e0098ad501b62acc57b809d13ca0dc41eb8171008d004e01a80db004e022400981868087255455640018136))) (q (q (ReplayFast.packedGroup 3 0xeb404580010035002e0018402800f00040628013004a037a002c4090007004c000855f01be0314081808b000600140d4801a800b000c000855f0206118400980df018a0ffc2b380231dea449c055805e800700042af801301be10041628d4511750006016840b01ae0004010801301d6022401684030116001484282c501c60dc40049031008200e43db805d000e064c0c281130006004400080210b5e0064386809f13bd000e0008009002603ac29b802d01160b14020805d00560224010837107ea0f44032802f0006013c227812701ce3fbc3588f1b22e1001e0008021011247642934005805a100c1ff86a3000a) (ReplayFast.packedGroup 2 0xc12f80088007001c06582c52062000c0cc4007800e0004098400780060004009808b000e002c019800d1ab2306c77a90111f2e0cec133825f00d20284088863d02420ad409191a90812032405f81ef09ce003c7058e190a0231b460a822d003d003e00b808d00862b540dc82be801b000401180070026)) (q (ReplayFast.packedGroup 1 0x1c075800318a20cd405091048013000c0098001000e032c0758c51020600247a1801b01150026009800701d6000c0008c5100463bd47c2805e8007) (ReplayFast.packedGroup 0 0x140018009220a0004009800701d6032c00580230206472a005c0090026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26322 : (runProg 6 (evenMask 217) (s26322,get4 s26322 0) p26322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h87 h90 h93 h98 h106 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26322 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4928 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1102 u30 30),(R Z5455 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u106 Z2166 106),(R (R Z6867 u52 52) u68 68),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3437,Z7614,Z3437,Z3437⟩⟩,⟨⟨Z292,(R (R Z5064 u84 84) u107 107),Z292,Z292⟩,⟨Z1370,Z5688,Z1370,Z1370⟩,⟨(R Z2477 u64 64),Z7054,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3666,(R Z7800 u98 98),Z3666,Z3666⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5183 u84 84) u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u1 Z1675 1),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2735,(R Z7251 u28 28),Z2735,Z2735⟩,Z3876⟩,⟨⟨(R u65 Z840 65),(R Z5314 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,(R Z6761 u68 68),Z1925,Z1925⟩,⟨(R u121 Z3048 121),(R (R Z7452 u28 28) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4957 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1126,Z5489,Z1126,Z1126⟩,⟨(R u12 Z2249 12),(R Z6909 u98 98),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3509,(R Z7691 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5086 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1427,(R (R Z5728 u109 109) u117 117),Z1427,Z1427⟩,⟨(R u57 Z2521 57),(R (R Z7129 u28 28) u98 98),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3741,Z7829,Z3741,Z3741⟩⟩,⟨⟨(R Z647 u109 109),Z5211,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1767,(R Z6335 u80 80),Z1767,Z1767⟩,⟨(R u126 Z2815 126),Z7279,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4130 u84 84)⟩,⟨⟨Z879,(R Z5352 u90 90),Z879,Z879⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z6788 u68 68) u80 80),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z3117,(R Z7483 u80 80),Z3117,Z3117⟩,(R (R Z4549 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4998 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 Z1200 56),(R (R Z5607 u63 63) u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2310,Z6954,Z2310,Z2310⟩,⟨Z3564,Z7727,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z392 1),(R Z5121 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z7191 u80 80),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3789,(R Z7851 u52 52),Z3789,Z3789⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5250 u109 109),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1819,(R (R Z6716 u68 68) u80 80),Z1819,Z1819⟩,⟨(R u56 Z2888 56),(R Z7355 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨Z938,(R (R (R Z5382 u90 90) u107 107) u109 109),Z938,Z938⟩,⟨(R u71 Z2012 71),(R Z6815 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3302 126),(R (R Z7523 u28 28) u98 98),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5034 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5654 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R Z6999 u28 28) u52 52),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3620,(R (R Z7752 u28 28) u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z5163 u84 84) u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5817 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2659,(R Z7217 u28 28),Z2659,Z2659⟩,Z3835⟩,⟨⟨(R u71 Z749 71),(R Z5285 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1867 u68 68) u98 98),(R Z6741 u68 68),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u121 Z2957 121),(R Z7419 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5404 u90 90) u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2061,(R (R Z6842 u28 28) u68 68),Z2061,Z2061⟩,⟨Z3359,Z7581,Z3359,Z3359⟩,(R (R Z4731 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4936 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,Z5462,Z1108,Z1108⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R Z6874 u68 68),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨Z3446,(R Z7628 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z296,(R Z5068 u84 84),Z296,Z296⟩,⟨Z1377,(R (R Z5697 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2497,(R (R Z7072 u28 28) u80 80),Z2497,Z2497⟩,⟨Z3690,(R Z7809 u98 98),Z3690,Z3690⟩⟩,⟨⟨(R u12 Z564 12),(R Z5193 u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1701 65),(R Z5858 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2744,(R (R Z7255 u28 28) u52 52),Z2744,Z2744⟩,Z3881⟩,⟨⟨(R u65 Z849 65),(R Z5321 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1935,(R (R Z6769 u28 28) u68 68),Z1935,Z1935⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7465 u80 80) u98 98),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4483 u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4965 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1135 7),(R Z5495 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2259,Z6918,Z2259,Z2259⟩,⟨Z3519,(R (R Z7695 u28 28) u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z337 7),(R Z5091 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5734 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2542 121),(R Z7147 u98 98),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3760,(R Z7835 u52 52),Z3760,Z3760⟩⟩,⟨⟨Z657,(R Z5218 u117 117),Z657,Z657⟩,⟨Z1782,(R Z6495 u28 28),Z1782,Z1782⟩,⟨Z2825,Z7287,Z2825,Z2825⟩,(R Z4146 u84 84)⟩,⟨⟨Z897,(R Z5357 u90 90),Z897,Z897⟩,⟨Z1977,(R (R Z6792 u68 68) u80 80),Z1977,Z1977⟩,⟨(R Z3121 u122 122),Z7494,(R Z3121 u122 122),(R Z3121 u122 122)⟩,(R (R Z4591 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5005,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5625 u109 109),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2319,Z6968,Z2319,Z2319⟩,⟨Z3572,(R (R Z7739 u28 28) u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1542 126),(R Z5797 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2632,(R Z7197 u80 80),Z2632,Z2632⟩,Z3806⟩,⟨⟨(R u7 Z707 7),(R Z5260 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1825,(R Z6725 u68 68),Z1825,Z1825⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z7390 u52 52),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,Z4206⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5386 u90 90) u107 107) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2019 71),(R Z6823 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3317,(R (R Z7529 u28 28) u52 52),Z3317,Z3317⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5038 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5658,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7019,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3635,(R (R Z7757 u28 28) u52 52),Z3635,Z3635⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5167 u84 84) u109 109),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1639,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1639,Z1639⟩,⟨Z2663,Z7224,Z2663,Z2663⟩,Z3858⟩,⟨⟨(R u12 Z770 12),Z5292,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1871,(R (R Z6746 u52 52) u68 68),Z1871,Z1871⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7431 u80 80),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨Z1046,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1046,Z1046⟩,⟨Z2074,(R (R (R Z6846 u28 28) u52 52) u68 68),Z2074,Z2074⟩,⟨Z3376,(R (R Z7589 u28 28) u98 98),Z3376,Z3376⟩,(R Z4908 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4943 u90 90) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1115,(R Z5475 u107 107),Z1115,Z1115⟩,⟨Z2198,(R (R Z6879 u52 52) u68 68),Z2198,Z2198⟩,⟨Z3454,(R Z7648 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5075 u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1385,(R (R Z5707 u63 63) u127 127),Z1385,Z1385⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z7078 u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3719,(R (R Z7817 u52 52) u98 98),Z3719,Z3719⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5199 u90 90) u107 107),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1715,(R (R Z5868 u63 63) u127 127),Z1715,Z1715⟩,⟨(R u62 Z2780 62),(R Z7267 u98 98),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4063⟩,⟨⟨Z859,(R (R (R Z5326 u63 63) u90 90) u127 127),Z859,Z859⟩,⟨Z1942,(R (R Z6779 u68 68) u80 80),Z1942,Z1942⟩,⟨Z3102,(R Z7471 u80 80),Z3102,Z3102⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4985,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u106 Z2279 106),(R Z6933 u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3528,(R Z7708 u98 98),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z341 7),(R Z5097 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u93 Z1485 93),Z5741,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2570,Z7155,Z2570,Z2570⟩,⟨Z3775,(R Z7842 u52 52),Z3775,Z3775⟩⟩,⟨⟨Z670,Z5236,Z670,Z670⟩,⟨Z1794,(R Z6559 u28 28),Z1794,Z1794⟩,⟨Z2837,Z7291,Z2837,Z2837⟩,(R Z4162 u84 84)⟩,⟨⟨(R Z913 u84 84),(R (R Z5364 u90 90) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1987 7),(R Z6801 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z3181 62),(R Z7502 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4604 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5021 u107 107) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5632,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u62 Z2358 62),(R Z6980 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3610,(R (R Z7744 u28 28) u98 98),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z427 65),(R Z5142 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1580 93),(R Z5802 u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2642,(R Z7201 u80 80),Z2642,Z2642⟩,Z3825⟩,⟨⟨(R u7 Z716 7),Z5266,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1833,(R Z6731 u68 68),Z1833,Z1833⟩,⟨(R u57 Z2942 57),(R (R Z7401 u28 28) u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4223 u109 109)⟩,⟨⟨(R Z969 u87 87),(R (R (R Z5393 u90 90) u109 109) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2030,(R Z6832 u68 68),Z2030,Z2030⟩,⟨Z3326,Z7557,Z3326,Z3326⟩,(R (R Z4672 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z5050 u63 63) u127 127),Z247,Z247⟩,⟨Z1341,(R (R Z5672 u107 107) u109 109),Z1341,Z1341⟩,⟨Z2459,(R Z7036 u52 52),Z2459,Z2459⟩,⟨Z3644,(R Z7763 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5173 u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1654,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1654,Z1654⟩,⟨Z2695,(R Z7238 u28 28),Z2695,Z2695⟩,Z3862⟩,⟨⟨(R u12 Z777 12),Z5298,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1893,(R Z6751 u68 68),Z1893,Z1893⟩,⟨Z3018,(R (R Z7442 u52 52) u80 80),Z3018,Z3018⟩,(R Z4339 u109 109)⟩,⟨⟨Z1077,Z5437,Z1077,Z1077⟩,⟨(R Z2081 u120 120),(R (R Z6858 u68 68) u98 98),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3384,(R Z7593 u28 28),Z3384,Z3384⟩,(R Z4914 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4950 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1121,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1121,Z1121⟩,⟨Z2213,Z6887,Z2213,Z2213⟩,⟨Z3498,(R Z7685 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1390,(R Z5720 u107 107),Z1390,Z1390⟩,⟨(R u57 Z2512 57),Z7096,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3735,Z7824,Z3735,Z3735⟩⟩,⟨⟨(R Z625 u29 29),(R Z5206 u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1735,(R (R Z6021 u52 52) u68 68),Z1735,Z1735⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7273,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z871,(R Z5345 u90 90),Z871,Z871⟩,⟨Z1954,(R (R Z6784 u68 68) u80 80),Z1954,Z1954⟩,⟨Z3107,(R Z7476 u80 80),Z3107,Z3107⟩,(R Z4523 u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4993 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u56 Z1189 56),(R (R Z5597 u63 63) u127 127),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6942 u80 80),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3545,Z7715,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z364 71),(R Z5115 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2590,(R Z7168 u52 52),Z2590,Z2590⟩,⟨Z3783,Z7847,Z3783,Z3783⟩⟩,⟨⟨Z683,Z5245,Z683,Z683⟩,⟨(R Z1815 u107 107),(R Z6709 u52 52),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z7302 u80 80),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,(R (R Z4174 u84 84) u117 117)⟩,⟨⟨Z917,(R Z5368 u90 90),Z917,Z917⟩,⟨(R u7 Z1995 7),(R (R Z6810 u68 68) u98 98),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3201 126),Z7517,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u57 Z1245 57),(R (R Z5642 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2401,(R Z6990 u52 52),Z2401,Z2401⟩,⟨Z3616,(R Z7748 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u12 Z443 12),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5810 u63 63) u107 107) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2647,Z7211,Z2647,Z2647⟩,Z3829⟩,⟨⟨(R u71 Z742 71),(R Z5280 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1850,(R Z6735 u68 68),Z1850,Z1850⟩,⟨(R u57 Z2947 57),(R Z7412 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z982,(R Z5398 u90 90),Z982,Z982⟩,⟨(R u56 Z2047 56),(R (R Z6837 u52 52) u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3337,Z7563,Z3337,Z3337⟩,(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,(R Z5058 u84 84),Z270,Z270⟩,⟨(R Z1364 u28 28),(R (R (R Z5679 u63 63) u107 107) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2467,Z7046,Z2467,Z2467⟩,⟨Z3658,(R Z7767 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u12 Z548 12),(R Z5178 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1658 u80 80),(R Z5843 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7244,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3868⟩,⟨⟨(R u1 Z817 1),(R (R Z5306 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6757 u68 68),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z3032 57),(R (R Z7448 u28 28) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4422⟩,⟨⟨Z1089,(R Z5445 u107 107),Z1089,Z1089⟩,⟨(R u57 Z2097 57),(R Z6863 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3390,(R Z7607 u98 98),Z3390,Z3390⟩,(R Z4921 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4929 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,(R Z5456 u109 109),Z1103,Z1103⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R Z6869 u68 68),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,⟨Z3439,Z7623,Z3439,Z3439⟩⟩,⟨⟨Z293,(R (R Z5065 u84 84) u109 109),Z293,Z293⟩,⟨Z1372,(R Z5689 u117 117),Z1372,Z1372⟩,⟨(R Z2478 u64 64),Z7055,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3672,(R (R Z7801 u52 52) u98 98),Z3672,Z3672⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1680,(R (R Z5852 u63 63) u127 127),Z1680,Z1680⟩,⟨Z2740,(R Z7252 u28 28),Z2740,Z2740⟩,Z3877⟩,⟨⟨(R u65 Z843 65),(R Z5316 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1926,(R (R Z6762 u52 52) u68 68),Z1926,Z1926⟩,⟨(R u121 Z3059 121),(R (R Z7461 u80 80) u98 98),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4958 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,(R Z5490 u117 117),Z1127,Z1127⟩,⟨Z2250,Z6913,Z2250,Z2250⟩,⟨Z3510,(R Z7692 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5731 u63 63) u109 109) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2524 57),(R Z7130 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3756,(R Z7830 u52 52),Z3756,Z3756⟩⟩,⟨⟨Z652,(R Z5213 u107 107),Z652,Z652⟩,⟨Z1770,Z6359,Z1770,Z1770⟩,⟨(R u126 Z2816 126),Z7283,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4138 u84 84)⟩,⟨⟨Z882,(R (R Z5354 u90 90) u107 107),Z882,Z882⟩,⟨(R Z1974 u110 110),(R (R Z6789 u68 68) u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z3118 u122 122),(R Z7485 u80 80),(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5001 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 Z1202 56),(R Z5618 u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2313,(R Z6957 u52 52),Z2313,Z2313⟩,⟨Z3566,(R Z7728 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5123 u84 84) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5794 u107 107) u109 109),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2611 u98 98) u122 122),(R (R Z7192 u28 28) u80 80),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3801,(R Z7852 u52 52),Z3801,Z3801⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z5251,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1820,(R Z6719 u68 68),Z1820,Z1820⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z7357 u28 28),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨Z940,(R (R Z5383 u90 90) u107 107),Z940,Z940⟩,⟨(R u71 Z2013 71),(R (R Z6816 u52 52) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3303 126),(R Z7524 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R (R Z4647 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5655 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2449 u107 107) u109 109),Z7003,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3621,(R Z7753 u28 28),Z3621,Z3621⟩⟩,⟨⟨(R u106 Z484 106),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5821 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2660,(R Z7219 u98 98),Z2660,Z2660⟩,Z3837⟩,⟨⟨(R u71 Z751 71),(R (R Z5288 u109 109) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1868 u68 68) u98 98),(R Z6743 u68 68),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u121 Z2961 121),(R Z7420 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z1023,(R Z5406 u90 90),Z1023,Z1023⟩,⟨Z2067,(R (R Z6843 u28 28) u68 68),Z2067,Z2067⟩,⟨Z3372,Z7583,Z3372,Z3372⟩,(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4937 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1109,(R (R Z5463 u63 63) u127 127),Z1109,Z1109⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R Z6875 u68 68),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,⟨Z3447,(R Z7630 u52 52),Z3447,Z3447⟩⟩,⟨⟨Z297,(R Z5071 u84 84),Z297,Z297⟩,⟨Z1378,(R Z5698 u117 117),Z1378,Z1378⟩,⟨(R Z2501 u110 110),(R (R Z7074 u80 80) u98 98),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3696,(R (R Z7810 u52 52) u98 98),Z3696,Z3696⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5195 u90 90),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u65 Z1703 65),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2772,(R Z7256 u28 28),Z2772,Z2772⟩,(R (R Z3971 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),(R Z5322 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1936,(R Z6773 u68 68),Z1936,Z1936⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z7466 u52 52) u80 80) u98 98),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4486⟩⟩,⟨⟨⟨Z35,Z4980,Z35,Z35⟩,⟨(R u7 Z1137 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u12 Z2260 12),Z6919,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3521,(R Z7696 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5094 u84 84) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5736,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2547 121),(R Z7149 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3762,Z7837,Z3762,Z3762⟩⟩,⟨⟨Z663,Z5220,Z663,Z663⟩,⟨Z1787,Z6515,Z1787,Z1787⟩,⟨(R u56 Z2826 56),(R Z7288 u52 52),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4147 u84 84)⟩,⟨⟨Z909,(R (R Z5359 u90 90) u117 117),Z909,Z909⟩,⟨(R u7 Z1981 7),(R (R Z6796 u28 28) u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3123 u122 122),Z7496,(R Z3123 u122 122),(R Z3123 u122 122)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5007,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5626 u109 109),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2320,(R Z6972 u28 28),Z2320,Z2320⟩,⟨Z3579,(R (R Z7741 u28 28) u98 98),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5139 u84 84) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1546 126),(R (R Z5798 u107 107) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2634 u52 52),(R Z7198 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3808⟩,⟨⟨(R u7 Z710 7),Z5261,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1827,(R Z6727 u68 68),Z1827,Z1827⟩,⟨(R u57 Z2938 57),Z7396,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4210⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5388 u90 90) u107 107),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2021 71),(R Z6826 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3318,(R Z7530 u28 28),Z3318,Z3318⟩,Z4666⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5040,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5659 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z7021,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3639,(R Z7759 u28 28),Z3639,Z3639⟩⟩,⟨⟨Z519,(R (R (R Z5168 u84 84) u109 109) u117 117),Z519,Z519⟩,⟨Z1643,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1643,Z1643⟩,⟨Z2664,(R Z7225 u52 52),Z2664,Z2664⟩,Z3859⟩,⟨⟨(R u12 Z771 12),(R Z5294 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1873,(R Z6748 u68 68),Z1873,Z1873⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7434 u28 28) u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4318⟩,⟨⟨(R u93 Z1054 93),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2077 u120 120),(R (R Z6847 u28 28) u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3378,(R Z7590 u28 28),Z3378,Z3378⟩,(R Z4910 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4944 u90 90) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1116,(R Z5476 u107 107),Z1116,Z1116⟩,⟨Z2207,(R Z6880 u68 68),Z2207,Z2207⟩,⟨Z3458,(R (R Z7650 u28 28) u52 52),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5076 u84 84) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1386,(R (R Z5717 u107 107) u109 109),Z1386,Z1386⟩,⟨(R (R Z2506 u80 80) u110 110),(R (R Z7080 u52 52) u80 80),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3722,Z7818,Z3722,Z3722⟩⟩,⟨⟨Z599,(R (R Z5200 u90 90) u109 109),Z599,Z599⟩,⟨Z1718,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1718,Z1718⟩,⟨(R u62 Z2781 62),(R Z7268 u98 98),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4087 u107 107)⟩,⟨⟨Z864,(R Z5340 u90 90),Z864,Z864⟩,⟨Z1945,(R (R Z6780 u68 68) u80 80),Z1945,Z1945⟩,⟨Z3104,(R (R Z7472 u52 52) u80 80),Z3104,Z3104⟩,(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4986,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1146 7),(R (R Z5508 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u106 Z2280 106),(R Z6934 u80 80),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3530,(R Z7709 u98 98),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5098 u84 84) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1487 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2581 u52 52),(R Z7156 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3776,Z7843,Z3776,Z3776⟩⟩,⟨⟨(R Z675 u30 30),(R Z5238 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1797,Z6673,Z1797,Z1797⟩,⟨Z2838,(R Z7292 u52 52),Z2838,Z2838⟩,(R Z4166 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5365 u90 90) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z6802 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3182 62),(R Z7510 u52 52),(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5022 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,Z5633,Z1235,Z1235⟩,⟨(R u62 Z2362 62),(R Z6982 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3611,(R (R Z7745 u28 28) u98 98),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z428 65),(R Z5143 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1582 93),(R (R Z5803 u107 107) u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2643,Z7202,Z2643,Z2643⟩,Z3826⟩,⟨⟨(R u7 Z719 7),(R (R Z5267 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1836,(R Z6732 u68 68),Z1836,Z1836⟩,⟨(R u57 Z2944 57),(R Z7406 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4231⟩,⟨⟨Z971,(R (R Z5395 u90 90) u109 109),Z971,Z971⟩,⟨Z2041,(R Z6834 u68 68),Z2041,Z2041⟩,⟨Z3327,(R Z7559 u52 52),Z3327,Z3327⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5053 u63 63) u117 117) u127 127),Z267,Z267⟩,⟨Z1355,(R Z5673 u107 107),Z1355,Z1355⟩,⟨Z2461,(R Z7038 u80 80),Z2461,Z2461⟩,⟨Z3645,(R (R Z7764 u28 28) u52 52),Z3645,Z3645⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5174 u84 84) u117 117),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1655 u80 80),Z5838,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2700,(R Z7240 u98 98),Z2700,Z2700⟩,Z3863⟩,⟨⟨Z782,(R Z5299 u117 117),Z782,Z782⟩,⟨Z1894,(R Z6753 u68 68),Z1894,Z1894⟩,⟨(R u57 Z3020 57),(R (R Z7444 u28 28) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4342⟩,⟨⟨Z1079,Z5438,Z1079,Z1079⟩,⟨(R Z2082 u120 120),(R (R Z6859 u68 68) u98 98),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3385,(R Z7594 u28 28),Z3385,Z3385⟩,(R Z4915 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1123,(R (R Z5484 u109 109) u117 117),Z1123,Z1123⟩,⟨Z2242,Z6888,Z2242,Z2242⟩,⟨Z3500,(R Z7687 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5081 u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1391,(R (R Z5721 u107 107) u117 117),Z1391,Z1391⟩,⟨(R u57 Z2515 57),(R Z7097 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3737,(R Z7825 u52 52),Z3737,Z3737⟩⟩,⟨⟨(R u93 Z628 93),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1736 u42 42),(R (R Z6023 u52 52) u68 68),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u62 Z2789 62),Z7274,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4122 u84 84)⟩,⟨⟨Z873,(R Z5346 u90 90),Z873,Z873⟩,⟨Z1960,(R (R (R Z6785 u68 68) u80 80) u98 98),Z1960,Z1960⟩,⟨Z3114,(R Z7479 u80 80),Z3114,Z3114⟩,(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4994 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1193,(R Z5600 u109 109),Z1193,Z1193⟩,⟨Z2297,(R Z6943 u80 80),Z2297,Z2297⟩,⟨Z3546,(R Z7716 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z370 71),(R Z5116 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5752 u63 63) u127 127),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2599,(R Z7180 u98 98),Z2599,Z2599⟩,⟨Z3784,(R Z7848 u52 52),Z3784,Z3784⟩⟩,⟨⟨Z684,(R (R Z5246 u63 63) u127 127),Z684,Z684⟩,⟨(R Z1816 u107 107),(R Z6713 u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z7322 u28 28),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,(R (R Z4175 u84 84) u117 117)⟩,⟨⟨Z926,(R (R Z5369 u90 90) u117 117),Z926,Z926⟩,⟨(R u7 Z1997 7),(R Z6811 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3203 126),Z7518,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R (R Z4620 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5029 u109 109),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u57 Z1250 57),(R (R Z5646 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2402,Z6991,Z2402,Z2402⟩,⟨Z3617,(R Z7749 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z446,(R (R (R Z5157 u84 84) u107 107) u109 109),Z446,Z446⟩,⟨Z1606,(R (R Z5812 u107 107) u117 117),Z1606,Z1606⟩,⟨Z2649,(R Z7213 u52 52),Z2649,Z2649⟩,Z3830⟩,⟨⟨(R u71 Z745 71),(R (R Z5281 u107 107) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1852,(R Z6737 u68 68),Z1852,Z1852⟩,⟨(R u57 Z2948 57),(R (R Z7413 u28 28) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4266 u90 90)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5399 u90 90) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2052,(R (R Z6839 u28 28) u68 68),Z2052,Z2052⟩,⟨Z3339,Z7565,Z3339,Z3339⟩,(R (R (R Z4717 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨Z288,(R Z5060 u84 84),Z288,Z288⟩,⟨(R Z1365 u28 28),(R Z5682 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2469,Z7048,Z2469,Z2469⟩,⟨Z3661,(R (R Z7768 u28 28) u52 52),Z3661,Z3661⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5179 u84 84) u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u1 Z1663 1),Z5845,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7245,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3873⟩,⟨⟨(R u1 Z823 1),(R Z5308 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6758 u68 68),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3033 57),(R (R Z7449 u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4426⟩,⟨⟨(R Z1098 u30 30),(R Z5446 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2099 57),(R Z6864 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3425,(R Z7608 u98 98),Z3425,Z3425⟩,Z4922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4930,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,Z5457,Z1105,Z1105⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6871 u68 68),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3443,Z7624,Z3443,Z3443⟩⟩,⟨⟨Z294,(R Z5066 u84 84),Z294,Z294⟩,⟨Z1373,Z5691,Z1373,Z1373⟩,⟨(R Z2480 u64 64),(R Z7068 u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3675,(R (R Z7806 u52 52) u98 98),Z3675,Z3675⟩⟩,⟨⟨(R u12 Z559 12),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1698 65),(R Z5853 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2741,(R Z7253 u28 28),Z2741,Z2741⟩,Z3878⟩,⟨⟨(R u65 Z845 65),(R (R Z5318 u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1929,(R Z6763 u68 68),Z1929,Z1929⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7463 u80 80) u98 98),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4959,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,Z5492,Z1128,Z1128⟩,⟨(R u12 Z2251 12),Z6914,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3512,(R Z7693 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z335 7),(R Z5089 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5732,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2535 121),(R Z7132 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3758,(R Z7832 u52 52),Z3758,Z3758⟩⟩,⟨⟨Z653,Z5215,Z653,Z653⟩,⟨Z1773,(R Z6395 u52 52),Z1773,Z1773⟩,⟨(R u126 Z2818 126),Z7284,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4139 u84 84)⟩,⟨⟨Z884,(R (R Z5355 u90 90) u109 109),Z884,Z884⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R Z6790 u68 68) u80 80),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R Z3119 u122 122),(R (R Z7486 u52 52) u80 80),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R (R Z4589 u107 107) u109 109)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z5003 u107 107),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1203,(R Z5619 u107 107),Z1203,Z1203⟩,⟨Z2316,Z6958,Z2316,Z2316⟩,⟨Z3568,(R Z7732 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z404 1),(R Z5125 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2612 u98 98) u122 122),(R (R Z7194 u80 80) u98 98),(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,Z3803⟩,⟨⟨(R Z703 u110 110),(R Z5254 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1822,(R (R Z6721 u28 28) u68 68),Z1822,Z1822⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z7375 u52 52) u98 98),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,(R Z4191 u90 90)⟩,⟨⟨Z943,(R (R Z5384 u90 90) u107 107),Z943,Z943⟩,⟨(R u71 Z2016 71),(R (R Z6819 u28 28) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3306 126),(R Z7525 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R (R Z4648 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5036,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5656,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z7015 u98 98),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3632,(R Z7754 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5165 u84 84) u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1633,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1633,Z1633⟩,⟨Z2661,Z7220,Z2661,Z2661⟩,Z3840⟩,⟨⟨(R u12 Z759 12),(R Z5290 u109 109),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R Z1869 u68 68),(R Z6744 u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u121 Z2962 121),(R (R Z7421 u52 52) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4283 u90 90) u109 109)⟩,⟨⟨Z1030,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1030,Z1030⟩,⟨Z2069,(R (R Z6844 u28 28) u68 68),Z2069,Z2069⟩,⟨Z3373,Z7584,Z3373,Z3373⟩,(R (R Z4905 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4939 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1112,(R (R Z5473 u107 107) u109 109),Z1112,Z1112⟩,⟨Z2194,(R (R Z6876 u52 52) u68 68),Z2194,Z2194⟩,⟨Z3451,(R Z7641 u52 52),Z3451,Z3451⟩⟩,⟨⟨Z298,(R (R (R Z5072 u63 63) u84 84) u127 127),Z298,Z298⟩,⟨Z1379,(R (R Z5701 u63 63) u127 127),Z1379,Z1379⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z7075 u80 80),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3716,(R (R Z7813 u52 52) u98 98),Z3716,Z3716⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5196 u90 90),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u65 Z1704 65),(R (R Z5862 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7261,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R Z4050 u84 84)⟩,⟨⟨(R u65 Z853 65),(R (R Z5323 u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,(R Z6774 u68 68),Z1937,Z1937⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7469 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4490⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4982 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1141 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2261 12),Z6926,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3524,(R Z7705 u98 98),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z339 7),(R Z5095 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5737 u63 63) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2548 121),Z7153,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3763,(R Z7840 u52 52),Z3763,Z3763⟩⟩,⟨⟨Z665,(R (R Z5221 u63 63) u127 127),Z665,Z665⟩,⟨Z1788,(R Z6551 u28 28),Z1788,Z1788⟩,⟨(R u56 Z2828 56),Z7289,(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5361 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R (R Z6798 u68 68) u98 98),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7497,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5008 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5628 u109 109) u117 117),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u62 Z2351 62),Z6976,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3608,(R (R Z7742 u28 28) u98 98),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5140 u84 84) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R Z5800 u107 107),Z1553,Z1553⟩,⟨(R Z2635 u52 52),(R Z7199 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3809⟩,⟨⟨(R u7 Z713 7),Z5262,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1829,(R Z6728 u68 68),Z1829,Z1829⟩,⟨(R u57 Z2939 57),(R Z7398 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4211⟩,⟨⟨(R Z967 u84 84),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),(R (R Z6829 u28 28) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3319,(R Z7545 u98 98),Z3319,Z3319⟩,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5041 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1312 u28 28),Z5661,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2454,(R Z7034 u52 52),Z2454,Z2454⟩,⟨Z3641,(R Z7760 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1650,(R (R Z5833 u109 109) u117 117),Z1650,Z1650⟩,⟨Z2665,Z7234,Z2665,Z2665⟩,Z3860⟩,⟨⟨Z774,Z5296,Z774,Z774⟩,⟨Z1874,(R (R Z6749 u68 68) u80 80),Z1874,Z1874⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7436 u80 80) u98 98),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4322⟩,⟨⟨(R (R Z1072 u87 87) u117 117),Z5431,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2079 u120 120),(R (R Z6854 u52 52) u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3380,(R Z7591 u28 28),Z3380,Z3380⟩,(R (R Z4912 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4945 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1118,(R (R Z5477 u107 107) u117 117),Z1118,Z1118⟩,⟨Z2210,(R (R Z6881 u52 52) u68 68),Z2210,Z2210⟩,⟨Z3472,Z7659,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5077 u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1388,(R Z5718 u107 107),Z1388,Z1388⟩,⟨Z2507,Z7082,Z2507,Z2507⟩,⟨Z3724,Z7820,Z3724,Z3724⟩⟩,⟨⟨(R Z620 u29 29),(R Z5201 u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1724,(R Z5963 u68 68),Z1724,Z1724⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7269 u98 98),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R Z4091 u109 109)⟩,⟨⟨Z868,(R Z5341 u90 90),Z868,Z868⟩,⟨Z1948,(R (R Z6782 u68 68) u80 80),Z1948,Z1948⟩,⟨Z3105,(R Z7474 u80 80),Z3105,Z3105⟩,Z4506⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4990 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1148 7),(R Z5589 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u106 Z2282 106),(R Z6939 u80 80),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3531,Z7713,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z343 7),(R Z5100 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1490 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2582 u52 52),Z7163,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3778,(R Z7844 u52 52),Z3778,Z3778⟩⟩,⟨⟨(R Z676 u30 30),Z5241,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1813 u107 107),Z6675,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2851 u63 63),(R Z7293 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4167 u84 84)⟩,⟨⟨(R Z915 u90 90),(R Z5366 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1992 7),(R (R Z6804 u52 52) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z3191 62),(R Z7512 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R (R Z4617 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5023 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1239 57),(R (R Z5637 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2364 62),Z6986,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3613,(R (R (R Z7746 u28 28) u52 52) u98 98),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5144 u84 84) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1585,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1585,Z1585⟩,⟨Z2645,Z7204,Z2645,Z2645⟩,Z3827⟩,⟨⟨(R u7 Z722 7),(R Z5278 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1839 u52 52),(R (R Z6733 u68 68) u80 80),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2945 57),(R Z7407 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4239 u117 117)⟩,⟨⟨Z973,(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),Z973,Z973⟩,⟨(R u56 Z2042 56),(R Z6835 u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3333,Z7560,Z3333,Z3333⟩,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z5056 u63 63) u127 127),Z268,Z268⟩,⟨Z1358,(R (R Z5676 u107 107) u117 117),Z1358,Z1358⟩,⟨Z2463,(R Z7043 u28 28),Z2463,Z2463⟩,⟨Z3649,(R Z7765 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z545 u107 107),(R Z5176 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1656 u80 80),(R Z5839 u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2706,Z7241,Z2706,Z2706⟩,Z3864⟩,⟨⟨Z811,Z5301,Z811,Z811⟩,⟨(R Z1919 u109 109),(R (R Z6754 u28 28) u68 68),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z3021 57),(R (R (R Z7445 u28 28) u80 80) u98 98),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4355 u117 117)⟩,⟨⟨Z1082,(R (R Z5442 u63 63) u127 127),Z1082,Z1082⟩,⟨Z2083,(R (R Z6860 u68 68) u98 98),Z2083,Z2083⟩,⟨Z3386,(R (R Z7595 u28 28) u52 52),Z3386,Z3386⟩,(R (R Z4917 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4953,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1124,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1124,Z1124⟩,⟨Z2247,(R Z6902 u80 80),Z2247,Z2247⟩,⟨Z3501,(R (R Z7689 u28 28) u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5082 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1392,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1392,Z1392⟩,⟨(R u57 Z2516 57),(R Z7118 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3738,Z7827,Z3738,Z3738⟩⟩,⟨⟨(R u93 Z631 93),Z5209,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1737 u42 42),(R Z6175 u80 80),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u62 Z2790 62),Z7275,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4123 u84 84)⟩,⟨⟨Z875,(R (R Z5348 u90 90) u117 117),Z875,Z875⟩,⟨Z1966,(R (R Z6786 u68 68) u80 80),Z1966,Z1966⟩,⟨Z3115,(R Z7480 u80 80),Z3115,Z3115⟩,Z4528⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4995,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u56 Z1195 56),Z5601,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2299,(R Z6949 u28 28),Z2299,Z2299⟩,⟨Z3548,Z7723,Z3548,Z3548⟩⟩,⟨⟨Z387,(R (R Z5118 u84 84) u107 107),Z387,Z387⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5789 u107 107) u109 109),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R Z2607 u98 98) u122 122),(R Z7188 u80 80),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3786,(R Z7849 u52 52),Z3786,Z3786⟩⟩,⟨⟨Z686,Z5247,Z686,Z686⟩,⟨(R Z1817 u107 107),(R Z6714 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z7343 u28 28),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,(R Z4182 u84 84)⟩,⟨⟨Z932,(R Z5371 u90 90),Z932,Z932⟩,⟨(R u71 Z2007 71),(R Z6813 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3208 126),(R Z7520 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4624 u109 109)⟩⟩,⟨⟨⟨Z164,(R Z5030 u109 109),Z164,Z164⟩,⟨(R u57 Z1251 57),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2406,(R (R Z6993 u28 28) u98 98),Z2406,Z2406⟩,⟨Z3618,(R Z7750 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5158 u84 84) u107 107),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1614,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1614,Z1614⟩,⟨Z2655,Z7214,Z2655,Z2655⟩,Z3832⟩,⟨⟨(R u71 Z746 71),(R Z5283 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1861,(R (R Z6738 u28 28) u68 68),Z1861,Z1861⟩,⟨(R u121 Z2955 121),(R Z7416 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4267 u90 90)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5401 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2057,(R (R (R Z6840 u28 28) u68 68) u98 98),Z2057,Z2057⟩,⟨Z3351,(R Z7566 u52 52),Z3351,Z3351⟩,(R (R (R Z4719 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨Z290,(R Z5061 u84 84),Z290,Z290⟩,⟨Z1368,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1368,Z1368⟩,⟨Z2472,Z7049,Z2472,Z2472⟩,⟨Z3663,(R Z7798 u98 98),Z3663,Z3663⟩⟩,⟨⟨(R u12 Z551 12),(R Z5181 u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u1 Z1666 1),(R (R Z5846 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7249 u28 28) u98 98),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3874⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6759 u68 68),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3034 57),(R (R Z7450 u28 28) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4427⟩,⟨⟨(R Z1100 u30 30),Z5447,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6865 u68 68),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3433,(R Z7609 u98 98),Z3433,Z3433⟩,Z4925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4931,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1106,(R Z5460 u117 117),Z1106,Z1106⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R Z6872 u52 52) u68 68),(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,⟨Z3445,Z7627,Z3445,Z3445⟩⟩,⟨⟨Z295,(R Z5067 u84 84),Z295,Z295⟩,⟨Z1375,(R (R Z5692 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2485,(R Z7069 u80 80),Z2485,Z2485⟩,⟨Z3677,(R Z7808 u98 98),Z3677,Z3677⟩⟩,⟨⟨(R u12 Z561 12),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1700 65),(R (R Z5856 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2743,(R Z7254 u28 28),Z2743,Z2743⟩,Z3879⟩,⟨⟨(R u65 Z847 65),(R Z5320 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R (R Z6764 u68 68) u80 80),Z1931,Z1931⟩,⟨Z3071,(R (R Z7464 u80 80) u98 98),Z3071,Z3071⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4960,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2252 12),Z6916,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3515,(R Z7694 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z336 7),(R Z5090 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5733,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u121 Z2541 121),(R Z7145 u98 98),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3759,Z7834,Z3759,Z3759⟩⟩,⟨⟨Z654,Z5216,Z654,Z654⟩,⟨Z1779,Z6397,Z1779,Z1779⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7285 u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4142 u84 84)⟩,⟨⟨Z887,(R Z5356 u90 90),Z887,Z887⟩,⟨(R (R Z1976 u98 98) u110 110),(R (R (R Z6791 u52 52) u68 68) u80 80),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R Z3120 u122 122),(R Z7491 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R (R Z4590 u107 107) u109 109)⟩⟩,⟨⟨⟨Z88,(R Z5004 u109 109),Z88,Z88⟩,⟨Z1222,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1222,Z1222⟩,⟨Z2318,(R Z6961 u28 28),Z2318,Z2318⟩,⟨Z3570,(R Z7737 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1541 126),(R Z5796 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2613,(R Z7195 u80 80),Z2613,Z2613⟩,Z3805⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5257 u63 63) u127 127),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1823,(R Z6724 u68 68),Z1823,Z1823⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7387,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,Z4195⟩,⟨⟨Z958,(R (R Z5385 u90 90) u107 107),Z958,Z958⟩,⟨(R u71 Z2018 71),(R Z6822 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7527 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5037,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5657,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7018,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3633,(R Z7755 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z5166 u84 84) u109 109),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1637,(R (R Z5824 u109 109) u117 117),Z1637,Z1637⟩,⟨Z2662,Z7223,Z2662,Z2662⟩,Z3854⟩,⟨⟨(R u12 Z764 12),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R (R Z1870 u68 68) u98 98),(R Z6745 u68 68),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u121 Z2963 121),(R Z7428 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩,⟨⟨(R Z1044 u29 29),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2071,(R (R Z6845 u28 28) u68 68),Z2071,Z2071⟩,⟨Z3375,(R Z7586 u52 52),Z3375,Z3375⟩,(R Z4906 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4941 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z5474 u107 107),Z1114,Z1114⟩,⟨Z2196,(R Z6878 u68 68),Z2196,Z2196⟩,⟨Z3452,(R Z7645 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5073 u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1381,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1381,Z1381⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7077 u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3718,(R (R Z7815 u52 52) u98 98),Z3718,Z3718⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5197 u90 90),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R Z1706 u98 98),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u62 Z2777 62),(R Z7265 u98 98),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4051 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5325 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1939,(R (R Z6777 u52 52) u68 68),Z1939,Z1939⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7470 u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,Z4494⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4983 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1143 7),(R Z5504 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u12 Z2262 12),(R Z6932 u80 80),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3527,(R Z7707 u98 98),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z340 7),(R Z5096 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1481 93),(R Z5739 u117 117),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2560,Z7154,Z2560,Z2560⟩,⟨Z3764,Z7841,Z3764,Z3764⟩⟩,⟨⟨Z667,Z5235,Z667,Z667⟩,⟨Z1791,(R Z6555 u28 28),Z1791,Z1791⟩,⟨(R u56 Z2829 56),(R Z7290 u52 52),(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R (R Z4159 u84 84) u109 109)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5362 u63 63) u90 90) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R Z6799 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7499 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5011 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R (R Z5631 u63 63) u109 109) u127 127),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u62 Z2356 62),Z6978,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3609,(R (R Z7743 u28 28) u98 98),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z424 65),(R Z5141 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R (R Z5801 u63 63) u107 107) u127 127),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2640,(R (R Z7200 u52 52) u80 80),Z2640,Z2640⟩,Z3823⟩,⟨⟨(R u7 Z714 7),(R Z5264 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1831,(R (R Z6729 u52 52) u68 68),Z1831,Z1831⟩,⟨(R u57 Z2941 57),(R Z7400 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4218 u107 107)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5390 u90 90) u109 109),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u71 Z2023 71),(R (R Z6831 u68 68) u98 98),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3321,Z7551,Z3321,Z3321⟩,(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5046 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5662 u63 63) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2456,Z7035,Z2456,Z2456⟩,⟨Z3642,(R (R Z7761 u28 28) u52 52),Z3642,Z3642⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5172 u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1653 u80 80),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2694,Z7237,Z2694,Z2694⟩,Z3861⟩,⟨⟨(R u12 Z776 12),(R (R Z5297 u63 63) u127 127),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1879,(R Z6750 u68 68),Z1879,Z1879⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7440 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4334 u107 107)⟩,⟨⟨Z1076,Z5432,Z1076,Z1076⟩,⟨(R Z2080 u120 120),(R (R Z6856 u68 68) u98 98),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3382,(R Z7592 u28 28),Z3382,Z3382⟩,(R (R Z4913 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4946 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1119,(R Z5479 u107 107),Z1119,Z1119⟩,⟨Z2212,(R (R Z6883 u52 52) u68 68),Z2212,Z2212⟩,⟨Z3491,Z7674,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1389,(R Z5719 u107 107),Z1389,Z1389⟩,⟨(R u57 Z2509 57),Z7084,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3733,Z7823,Z3733,Z3733⟩⟩,⟨⟨Z621,(R (R Z5204 u90 90) u117 117),Z621,Z621⟩,⟨(R Z1734 u42 42),(R (R Z5991 u28 28) u68 68),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z7270 u52 52) u98 98),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z4107 u117 117)⟩,⟨⟨Z869,(R (R Z5343 u90 90) u107 107),Z869,Z869⟩,⟨Z1953,(R (R (R Z6783 u28 28) u68 68) u80 80),Z1953,Z1953⟩,⟨Z3106,(R Z7475 u80 80),Z3106,Z3106⟩,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4991,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1182,(R Z5594 u117 117),Z1182,Z1182⟩,⟨Z2285,(R Z6940 u80 80),Z2285,Z2285⟩,⟨Z3534,Z7714,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5748 u117 117),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2586 u52 52),(R Z7165 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3780,(R Z7846 u52 52),Z3780,Z3780⟩⟩,⟨⟨(R Z678 u30 30),(R Z5243 u117 117),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1814,Z6689,Z1814,Z1814⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z7294 u80 80),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,(R Z4170 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5367 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z6808 u28 28) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7515,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5024 u107 107),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u57 Z1244 57),(R Z5639 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 Z2368 62),Z6989,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3615,(R (R Z7747 u28 28) u98 98),Z3615,Z3615⟩⟩,⟨⟨Z440,(R Z5146 u84 84),Z440,Z440⟩,⟨(R u93 Z1591 93),(R (R Z5807 u107 107) u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2646,(R Z7205 u28 28),Z2646,Z2646⟩,Z3828⟩,⟨⟨(R u7 Z723 7),(R Z5279 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1849,(R Z6734 u68 68),Z1849,Z1849⟩,⟨(R u57 Z2946 57),(R (R Z7409 u52 52) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4248⟩,⟨⟨Z976,(R Z5397 u90 90),Z976,Z976⟩,⟨(R u56 Z2044 56),(R Z6836 u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3335,Z7561,Z3335,Z3335⟩,(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,(R (R Z5057 u84 84) u90 90),Z269,Z269⟩,⟨Z1361,(R Z5678 u107 107),Z1361,Z1361⟩,⟨Z2465,(R Z7045 u98 98),Z2465,Z2465⟩,⟨Z3651,(R (R Z7766 u28 28) u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1657 u80 80),(R (R Z5842 u63 63) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2713 u120 120),Z7243,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3866⟩,⟨⟨(R u1 Z814 1),(R (R Z5302 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1920 u117 117),(R (R Z6756 u68 68) u98 98),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3022 57),(R (R Z7446 u28 28) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z1088,Z5443,Z1088,Z1088⟩,⟨(R u57 Z2095 57),(R (R (R Z6861 u52 52) u68 68) u98 98),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,(R Z7605 u98 98),Z3388,Z3388⟩,(R (R (R Z4920 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4955,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1125,Z5488,Z1125,Z1125⟩,⟨Z2248,Z6905,Z2248,Z2248⟩,⟨Z3505,(R Z7690 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5083 u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1393,(R Z5725 u109 109),Z1393,Z1393⟩,⟨(R u57 Z2518 57),Z7124,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3739,(R Z7828 u52 52),Z3739,Z3739⟩⟩,⟨⟨(R u93 Z637 93),Z5210,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1765,Z6219,Z1765,Z1765⟩,⟨(R u62 Z2792 62),(R Z7276 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z877,(R (R (R Z5351 u63 63) u90 90) u127 127),Z877,Z877⟩,⟨(R (R Z1971 u98 98) u110 110),(R (R Z6787 u68 68) u80 80),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z3116,(R (R Z7481 u52 52) u80 80),Z3116,Z3116⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4997,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u56 Z1197 56),(R Z5604 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2304,Z6953,Z2304,Z2304⟩,⟨Z3563,Z7724,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z389 1),(R Z5120 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5790 u107 107) u109 109),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2608 u122 122),(R Z7189 u80 80),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3787,Z7850,Z3787,Z3787⟩⟩,⟨⟨Z695,(R Z5249 u107 107),Z695,Z695⟩,⟨Z1818,(R Z6715 u68 68),Z1818,Z1818⟩,⟨(R u56 Z2882 56),(R (R Z7354 u28 28) u98 98),(R u56 Z2882 56),(R u56 Z2882 56)⟩,(R (R (R Z4185 u63 63) u84 84) u127 127)⟩,⟨⟨Z935,(R (R (R Z5372 u63 63) u90 90) u127 127),Z935,Z935⟩,⟨(R u71 Z2010 71),(R Z6814 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7521,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨⟨Z194,(R (R Z5032 u109 109) u117 117),Z194,Z194⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5652 u63 63) u127 127),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2408,(R Z6994 u28 28),Z2408,Z2408⟩,⟨Z3619,(R Z7751 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u12 Z454 12),(R (R Z5159 u84 84) u107 107),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2658,Z7216,Z2658,Z2658⟩,Z3833⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R Z6740 u68 68) u98 98),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u121 Z2956 121),(R Z7418 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4277 u90 90) u107 107)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2058,(R (R Z6841 u28 28) u68 68),Z2058,Z2058⟩,⟨Z3353,(R Z7578 u28 28),Z3353,Z3353⟩,(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨Z291,(R Z5062 u84 84),Z291,Z291⟩,⟨Z1369,Z5687,Z1369,Z1369⟩,⟨(R Z2475 u64 64),(R Z7051 u52 52),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3665,(R Z7799 u98 98),Z3665,Z3665⟩⟩,⟨⟨(R u12 Z553 12),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u1 Z1674 1),(R Z5848 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7250 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3875⟩,⟨⟨(R u1 Z827 1),(R (R Z5312 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1924,(R Z6760 u68 68),Z1924,Z1924⟩,⟨(R u121 Z3046 121),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4434 u107 107)⟩,⟨⟨(R Z1101 u30 30),(R (R Z5453 u63 63) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6866 u68 68),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3434,Z7613,Z3434,Z3434⟩,Z4926⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26322 ok26322)
