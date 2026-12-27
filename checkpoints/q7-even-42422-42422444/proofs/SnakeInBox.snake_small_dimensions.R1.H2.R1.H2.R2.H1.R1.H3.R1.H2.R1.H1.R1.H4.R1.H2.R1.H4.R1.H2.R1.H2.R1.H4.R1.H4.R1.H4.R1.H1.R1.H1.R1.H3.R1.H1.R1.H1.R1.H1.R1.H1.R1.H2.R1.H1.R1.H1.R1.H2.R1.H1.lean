import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s31657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12482723894) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 8486457135990288580660) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 9371981937213971415130) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 6494019607249497178132) (lf 811091) (lf 811091))) (node (node (lf 42334217707533) (lf 126459138850916) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719399) (lf 981901273039798326) (lf 3288719399) (lf 3288719399)) (node (lf 981901281160872082) (lf 1130507969470382092) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3318163) (lf 8191327237512327004198) (lf 3318163) (lf 3318163))) (node (node (lf 1728659) (lf 8486457122796149047324) (lf 1728659) (lf 1728659)) (node (lf 101716973625493) (lf 102262635315258) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202699612367) (lf 1130512369261789222) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162443) (lf 8781650096957661364312) (lf 3162443) (lf 3162443))) (node (node (lf 14966595743) (lf 954857686116761644) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 109959216709704) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642343) (lf 74772159954952) (lf 66528037642343) (lf 66528037642343)) (lf 105560230330375))) (node (node (node (lf 1335429) (lf 12483117114) (lf 1335429) (lf 1335429)) (node (lf 11879620745) (lf 8486529193584326639668) (lf 11879620745) (lf 11879620745)) (node (lf 130305886871693) (lf 1144037459111002208) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859763) (lf 909828289865531414) (lf 1859763) (lf 1859763))) (node (node (lf 918828892453732493) (lf 774704901438930972) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819226791) (lf 123152416636982) (lf 12819226791) (lf 12819226791)) (node (lf 5973270551) (lf 1130507970007253012) (lf 5973270551) (lf 5973270551)) (node (lf 3244303) (lf 972881985465417790) (lf 3244303) (lf 3244303))) (node (node (lf 117110136283269) (lf 1035913683316555804) (lf 117110136283269) (lf 117110136283269)) (node (lf 4161232946) (lf 954868682172563520) (lf 4161232946) (lf 4161232946)) (node (lf 123710025179297) (lf 138001058758704) (lf 123710025179297) (lf 123710025179297)) (lf 3309929)) (node (node (lf 106113677893777) (lf 1035922480349102124) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 9371954907919625748556) (lf 1630279) (lf 1630279)) (node (lf 16175177901) (lf 828743704692031500) (lf 16175177901) (lf 16175177901)) (lf 119854821228555))) (node (node (node (lf 4630618117) (lf 125357748158536) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 981886979388424246) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1080990362460094566) (lf 7449862223) (lf 7449862223)) (node (lf 17114783975) (lf 8191210140623480274976) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433759) (lf 8264952078723155656732) (lf 1433759) (lf 1433759)) (node (lf 16174686383) (lf 1144046255204073526) (lf 16174686383) (lf 16174686383)) (node (lf 123159866671304) (lf 1130512368188047382) (lf 123159866671304) (lf 123159866671304)) (node (lf 3277089) (lf 118759604682840) (lf 3277089) (lf 3277089))) (node (node (lf 14698127507) (lf 9371756731943835041836) (lf 14698127507) (lf 14698127507)) (node (lf 96114251527134608856825886) (lf 1144019866924957760) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1876069) (lf 138001460625470) (lf 1876069) (lf 1876069)) (lf 15301640203)) (node (node (lf 12013838499) (lf 98963160481844) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874311) (lf 8412724220483030745172) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438291535) (lf 7969732107153134878732) (lf 69826438291535) (lf 69826438291535)) (lf 10469425180))) (node (node (node (lf 1368199) (lf 14227947604) (lf 1368199) (lf 1368199)) (node (lf 24741830492172) (lf 918844280247222326) (lf 24741830492172) (lf 24741830492172)) (node (lf 101553901350691461298487312) (lf 1130507969201946632) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 69826908110910) (lf 1071957877390688292) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 10805715085) (lf 8264979100320919928860) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 9371900854828492554298) (lf 3959873587) (lf 3959873587)) (node (lf 1126021967331868874) (lf 137999447556128) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244337) (lf 108857020432452) (lf 3244337) (lf 3244337))) (node (node (lf 17594132365324) (lf 8412580083304722071596) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362584112) (lf 981894677983346760) (lf 4362584112) (lf 4362584112)) (node (lf 131407143526599) (lf 138004682096720) (lf 131407143526599) (lf 131407143526599)) (lf 1026919677798285319)) (node (node (lf 11611185315) (lf 8265042163909842763828) (lf 11611185315) (lf 11611185315)) (node (lf 14497161414) (lf 1080980466855444564) (lf 14497161414) (lf 14497161414)) (node (lf 1974385) (lf 76972793823244) (lf 1974385) (lf 1974385)) (lf 123156845821996)))) (node (node (node (node (lf 548869) (lf 14227767350) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 9371900851529957670964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860593524939) (lf 1080983765390327898) (lf 119860593524939) (lf 119860593524939)) (node (lf 2023669) (lf 7453277320681902964756) (lf 2023669) (lf 2023669))) (node (node (lf 81000833945388945089052676) (lf 139653278580836) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 116555346772022) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 1130534357749841932) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 909820588586516522) (lf 3227913) (lf 3227913))) (node (node (lf 29139004465157) (lf 9371900838335818137628) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098979476296204436) (lf 7822320312737077985344) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1144037465621479582) (lf 137999850209318) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3178833)) (node (node (lf 12819095703) (lf 981879284820557868) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 8265096220299510841420) (lf 14161633475) (lf 14161633475)) (node (lf 62129454227529) (lf 7969885227341442498568) (lf 62129454227529) (lf 62129454227529)) (lf 112159246712908))) (node (node (node (lf 1597575) (lf 109964048269376) (lf 1597575) (lf 1597575)) (node (lf 101166882275492) (lf 9371972909123995729972) (lf 101166882275492) (lf 101166882275492)) (node (lf 129756131049612) (lf 1035953265735155812) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007253) (lf 101165136936982) (lf 2007253) (lf 2007253))) (node (node (lf 385035) (lf 8264916049926136627228) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 125351439925302) (lf 1450033) (lf 1450033)) (node (lf 6510288981) (lf 137998642053140) (lf 6510288981) (lf 6510288981)) (node (lf 3178773) (lf 111063023042628) (lf 3178773) (lf 3178773))) (node (node (lf 954862087049461892) (lf 1080949680529866780) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325107) (lf 9371927879724791709760) (lf 12819325107) (lf 12819325107)) (node (lf 123709958062240) (lf 138000521101360) (lf 123709958062240) (lf 123709958062240)) (lf 3285391)) (node (node (lf 864779649745649808) (lf 1144008871808679980) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127007083520195) (lf 1026932873280389196) (lf 127007083520195) (lf 127007083520195)) (node (lf 1080994217999302828) (lf 7453151215494289850380) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1080989263955099748))) (node (node (node (lf 9463472261) (lf 13422755912) (lf 9463472261) (lf 9463472261)) (node (lf 837765199746654370) (lf 102261695397942) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14966972615) (lf 1144046255204073578) (lf 14966972615) (lf 14966972615)) (node (lf 8121139304) (lf 8191327234213792120864) (lf 8121139304) (lf 8121139304))) (node (node (lf 1187857) (lf 810733702887145500) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 8265006138411358617658) (lf 16174686381) (lf 16174686381)) (node (lf 15034163400) (lf 137998776467478) (lf 15034163400) (lf 15034163400)) (node (lf 3162407) (lf 130854232637544) (lf 3162407) (lf 3162407))) (node (node (lf 14698373279) (lf 981879282806997036) (lf 14698373279) (lf 14698373279)) (node (lf 140200686117039) (lf 7822338331533634011208) (lf 140200686117039) (lf 140200686117039)) (node (lf 57181383442468) (lf 138002265882692) (lf 57181383442468) (lf 57181383442468)) (lf 954848891969896476)) (node (node (lf 15235080355) (lf 8264979113515059462196) (lf 15235080355) (lf 15235080355)) (node (lf 57729259986953) (lf 9371954912317672259668) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192058063) (lf 7969759128750899150860) (lf 132507192058063) (lf 132507192058063)) (lf 116558702215196))) (node (node (node (lf 9740205138888510980100) (lf 123159932829786) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577771) (lf 1026930672914726966) (lf 130304007577771) (lf 130304007577771)) (node (lf 696403) (lf 1130525561388253192) (lf 696403) (lf 696403)) (node (lf 140203773386943) (lf 828755801064947750) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11879587985) (lf 837755300651417628) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 8412724206189379584058) (lf 12148170899) (lf 12148170899)) (node (lf 53332690034719) (lf 138001058660388) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162431) (lf 122052099571780) (lf 3162431) (lf 3162431))) (node (node (lf 88521223348365) (lf 7527172396562072010796) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 8855446071655795523656) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941351) (lf 138004682096744) (lf 135805726941351) (lf 135805726941351)) (lf 98963160465419)) (node (node (lf 125906229436579) (lf 900818889574252596) (lf 125906229436579) (lf 125906229436579)) (node (lf 118760746303624) (lf 1008926170412744794) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129454063665) (lf 7969903243938975268876) (lf 62129454063665) (lf 62129454063665)) (lf 11543707692)))) (node (node (node (node (lf 286731) (lf 15435874358) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 981883682867068980) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 1026943867457142880) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007219) (lf 999900282278887444) (lf 2007219) (lf 2007219))) (node (node (lf 112710479126669) (lf 139653412798566) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449600047) (lf 1008926169741606966) (lf 7449600047) (lf 7449600047)) (node (lf 48384216432660) (lf 1103473178103300116) (lf 48384216432660) (lf 48384216432660)) (node (lf 3178765) (lf 1071957878195994672) (lf 3178765) (lf 3178765))) (node (node (lf 10182836931262867980292) (lf 8412724189696705167388) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638307581975) (lf 918839884214009920) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 1130507971483648042) (lf 1843297) (lf 1843297)) (lf 3293521)) (node (node (lf 53330676293661) (lf 1008900881645305900) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412161093) (lf 954875279242330188) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196226605860044872) (lf 8191327221019652587528) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 1026937269984591879))) (node (node (node (lf 873787397950718084) (lf 12885770304) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101166882259080) (lf 9371981916323250487348) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436465223) (lf 1080989262411546724) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 828753601639006240) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 774704905868115996) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124826914795126800) (lf 126450951569462) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8120967257) (lf 1130491477466808342) (lf 8120967257) (lf 8120967257)) (node (lf 3162391) (lf 108863999836230) (lf 3162391) (lf 3162391))) (node (node (lf 10256632915856606773254) (lf 7527082324569524437036) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 1026926276210622528) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 138001461477438) (lf 7181475939) (lf 7181475939)) (lf 3187075)) (node (node (lf 1008911880453079184) (lf 864790088797044788) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1035937878814244998) (lf 112158239965260) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129856929871) (lf 666609717644263436) (lf 62129856929871) (lf 62129856929871)) (lf 131950455947370))) (node (node (node (lf 11074117765) (lf 125358016593996) (lf 11074117765) (lf 11074117765)) (node (lf 102266259726498) (lf 954868679756480566) (lf 102266259726498) (lf 102266259726498)) (node (lf 62127843434569) (lf 1130484879457419272) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056411) (lf 7453250307880231714852) (lf 2056411) (lf 2056411))) (node (node (lf 5435957261) (lf 981870486713974812) (lf 5435957261) (lf 5435957261)) (node (lf 12953460881) (lf 864793391090106426) (lf 12953460881) (lf 12953460881)) (node (lf 6308978770) (lf 1130496975696117792) (lf 6308978770) (lf 6308978770)) (node (lf 3309863) (lf 909831585313407038) (lf 3309863) (lf 3309863))) (node (node (lf 119859250970780) (lf 94565113970732) (lf 119859250970780) (lf 119859250970780)) (node (lf 864796144299262110) (lf 8265096218100487585864) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 134155788370084) (lf 138001997692998) (lf 134155788370084) (lf 134155788370084)) (lf 85770967531548)) (node (node (lf 1351717) (lf 7527136372163099492404) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 1026937271326900308) (lf 57730333745221) (lf 57730333745221)) (node (lf 140203773452495) (lf 855785093665898508) (lf 140203773452495) (lf 140203773452495)) (lf 10469851164))) (node (node (node (lf 9731907717) (lf 14630715482) (lf 9731907717) (lf 9731907717)) (node (lf 130303739076749) (lf 954875276826345526) (lf 130303739076749) (lf 130303739076749)) (node (lf 745555) (lf 1130484879725854732) (lf 745555) (lf 745555)) (node (lf 1148555359906676926) (lf 891813892429758502) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10134659219) (lf 864776898415689756) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 8486529196882861523002) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825498701855) (lf 1130525563267301412) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227973) (lf 1071975465952673860) (lf 3227973) (lf 3227973))) (node (node (lf 4228128799) (lf 8043699245025388494892) (lf 4228128799) (lf 4228128799)) (node (lf 106115624272048) (lf 1026930673317609544) (lf 106115624272048) (lf 106115624272048)) (node (lf 1108016365720846502) (lf 828753600028393480) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 109960223064118)) (node (node (lf 12148056197) (lf 8412634130898297126964) (lf 12148056197) (lf 12148056197)) (node (lf 58829174300739) (lf 8486529214475047567450) (lf 58829174300739) (lf 58829174300739)) (node (lf 132507192107185) (lf 828750302298767380) (lf 132507192107185) (lf 132507192107185)) (lf 116560312827956)))) (node (node (node (node (lf 548899) (lf 17046683702) (lf 548899) (lf 548899)) (node (lf 12416589991) (lf 1008905279691817012) (lf 12416589991) (lf 12416589991)) (node (lf 43985633099844) (lf 1035951066711900256) (lf 43985633099844) (lf 43985633099844)) (node (lf 2023603) (lf 8191327227616722354196) (lf 2023603) (lf 2023603))) (node (node (lf 112711552966797) (lf 16107110512) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 119854821228598) (lf 16040468655) (lf 16040468655)) (node (lf 134154714497172) (lf 1130500273425743892) (lf 134154714497172) (lf 134154714497172)) (node (lf 3293453) (lf 8781623053369664536624) (lf 3293453) (lf 3293453))) (node (node (lf 117110136283283) (lf 8486529180390187106332) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 8265096213702441074752) (lf 12953526453) (lf 12953526453)) (node (lf 53332287299617) (lf 138000118448170) (lf 53332287299617) (lf 53332287299617)) (lf 3162463)) (node (node (lf 10625756967207516225552) (lf 1026915281094344748) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97926090784102505085681668) (lf 8412724216084984234060) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 60480320782378) (lf 6051198665889813790732) (lf 60480320782378) (lf 60480320782378)) (lf 116555346771979))) (node (node (node (lf 2483101701) (lf 112163608428616) (lf 2483101701) (lf 2483101701)) (node (lf 58826892337187) (lf 1080962874669400116) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989323) (lf 9372026978707803340900) (lf 6375989323) (lf 6375989323)) (node (lf 1040503) (lf 972878685319921696) (lf 1040503) (lf 1040503))) (node (node (lf 1695889) (lf 7379508363183486566428) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 131948912394294) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865737) (lf 1130500273559961622) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326231) (lf 111063023091786) (lf 3326231) (lf 3326231))) (node (node (lf 10604437638) (lf 8412526040109193527340) (lf 10604437638) (lf 10604437638)) (node (lf 69823350956087) (lf 1035933475465379904) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 16845832296) (lf 15369789603) (lf 15369789603)) (lf 10470088732)) (node (node (lf 2885984291) (lf 981883680853508148) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 8265123246295321624660) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574767) (lf 675616915288408076) (lf 69826572574767) (lf 69826572574767)) (lf 139647037456490))) (node (node (node (lf 319495) (lf 119860995244116) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 1035933474257109046) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 1130494775062216712) (lf 62128917192781) (lf 62128917192781)) (node (lf 16779215084) (lf 855785095276511268) (lf 16779215084) (lf 16779215084))) (node (node (lf 3288604689) (lf 85769020948508) (lf 3288604689) (lf 3288604689)) (node (lf 8855301943827497320592) (lf 8265096210403906191418) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245066955) (lf 1130512368859136032) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244331) (lf 8191327250706466537534) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 837764095804915756) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287591070) (lf 8855392028460266979400) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 61029942616135) (lf 138002266128458) (lf 61029942616135) (lf 61029942616135)) (lf 94567060668460)) (node (node (lf 55528894341157) (lf 8412580087702768582708) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852041) (lf 9371981933915436531796) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080995317645164718) (lf 101164465651724) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 11543167020))) (node (node (node (lf 106507) (lf 15033253984) (lf 106507) (lf 106507)) (node (lf 1062944631225090188) (lf 112157300195382) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916739) (lf 1130494775330652172) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 999900283486847014) (lf 3227907) (lf 3227907))) (node (node (lf 1237139) (lf 918820093004709916) (lf 1237139) (lf 1237139)) (node (lf 3557064724) (lf 9371972912422530613306) (lf 3557064724) (lf 3557064724)) (node (lf 140202833862875) (lf 1130500274633703462) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211591) (lf 8191327257303536304202) (lf 3211591) (lf 3211591))) (node (node (lf 6375858207) (lf 9371864818334892130348) (lf 6375858207) (lf 6375858207)) (node (lf 106115221553312) (lf 1035937872572366920) (lf 106115221553312) (lf 106115221553312)) (node (lf 9076870067985174806694) (lf 972878683709308936) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9060679734)) (node (node (lf 125906229502117) (lf 9371864822732938641460) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291179273090748661770) (lf 9371972930014716657754) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175186096) (lf 6272631656766815633428) (lf 16175186096) (lf 16175186096)) (lf 12080463924))))) (node (node (node (node (node (lf 90117) (lf 12885426230) (lf 90117) (lf 90117)) (node (lf 10846928735012479320070) (lf 954862084163272756) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416439491) (lf 1080983764853407834) (lf 120410416439491) (lf 120410416439491)) (node (lf 811059) (lf 828755799856988180) (lf 811059) (lf 811059))) (node (node (lf 42333143932933) (lf 15301689444) (lf 42333143932933) (lf 42333143932933)) (node (lf 4228259887) (lf 1008922871206674486) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 1130514566540247052) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 7969786166841337839658) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 954848890023739420) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319140) (lf 1144016568390074426) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202699612319) (lf 1130514568285077542) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195211) (lf 1071975465952804952) (lf 3195211) (lf 3195211))) (node (node (lf 1302679) (lf 954857687056285740) (lf 1302679) (lf 1302679)) (node (lf 13624729795) (lf 1080973869785677896) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 972852292208853000) (lf 62129454243913) (lf 62129454243913)) (lf 105562176946240))) (node (node (node (lf 1597573) (lf 131953878499386) (lf 1597573) (lf 1597573)) (node (lf 12416491657) (lf 1026919678201331764) (lf 12416491657) (lf 12416491657)) (node (lf 15839371466) (lf 1080987063925211232) (lf 15839371466) (lf 15839371466)) (node (lf 1728691) (lf 101165136740374) (lf 1728691) (lf 1728691))) (node (node (lf 918828892453707908) (lf 7084324429206577840156) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040452263) (lf 1080987063388209206) (lf 16040452263) (lf 16040452263)) (node (lf 6375923735) (lf 1130512368053829652) (lf 6375923735) (lf 6375923735)) (node (lf 3260687) (lf 999903583229689918) (lf 3260687) (lf 3260687))) (node (node (lf 810733704834072708) (lf 1080949679992946716) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4161232938) (lf 9371900858127027437632) (lf 4161232938) (lf 4161232938)) (node (lf 15101313240) (lf 1130507971886301232) (lf 15101313240) (lf 15101313240)) (lf 3342697)) (node (node (lf 123705863938193) (lf 9371981911925203976236) (lf 123705863938193) (lf 123705863938193)) (node (lf 6912811079) (lf 8486529206778466173004) (lf 6912811079) (lf 6912811079)) (node (lf 15906676941) (lf 7010429357724455305228) (lf 15906676941) (lf 15906676941)) (lf 123154362876000))) (node (node (node (lf 2483200005) (lf 126457259802696) (lf 2483200005) (lf 2483200005)) (node (lf 102816082665643) (lf 1008908577555300406) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 9372026979807314968678) (lf 13893198023) (lf 13893198023)) (node (lf 17047675110) (lf 87966299488288) (lf 17047675110) (lf 17047675110))) (node (node (lf 1695903) (lf 8412526031313100505116) (lf 1695903) (lf 1695903)) (node (lf 132504104607919) (lf 139646433427510) (lf 132504104607919) (lf 132504104607919)) (node (lf 123159866671304) (lf 1130514567211335702) (lf 123159866671304) (lf 123159866671304)) (node (lf 3326241) (lf 1071975470918910040) (lf 3326241) (lf 3326241))) (node (node (lf 14698373277) (lf 864785690750533676) (lf 14698373277) (lf 14698373277)) (node (lf 106115691405487) (lf 1080969471739166784) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731139264549) (lf 1130525565012131902) (lf 57731139264549) (lf 57731139264549)) (lf 1106040)) (node (node (lf 15235063971) (lf 1080962874132054068) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 8486511196778003169364) (lf 44535120453641) (lf 44535120453641)) (node (lf 110620845065368920025317422) (lf 828753600296828940) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 105563585773596))) (node (node (node (lf 1630343) (lf 131955623329876) (lf 1630343) (lf 1630343)) (node (lf 26391299260428) (lf 954873077803057206) (lf 26391299260428) (lf 26391299260428)) (node (lf 101553901350691461298454544) (lf 1130512367248523272) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826907979838) (lf 7969849213937586257956) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 11879456909) (lf 8412553052910864777244) (lf 11879456909) (lf 11879456909)) (node (lf 3959840787) (lf 8265123232001670463546) (lf 3959840787) (lf 3959840787)) (node (lf 1826911) (lf 1130534359092019232) (lf 1826911) (lf 1826911)) (node (lf 3260721) (lf 108858631045188) (lf 3260721) (lf 3260721))) (node (node (lf 10805813397) (lf 864785693569187884) (lf 10805813397) (lf 10805813397)) (node (lf 4362584096) (lf 8412724213885960978504) (lf 4362584096) (lf 4362584096)) (node (lf 131407143526567) (lf 138003608305758) (lf 131407143526567) (lf 131407143526567)) (lf 1026919680147488820)) (node (node (lf 12148056227) (lf 8412616116499787612212) (lf 12148056227) (lf 12148056227)) (node (lf 118760746303624) (lf 1144030862041350228) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129856913489) (lf 7453376395475658784780) (lf 62129856913489) (lf 62129856913489)) (lf 125355869110316)))) (node (node (node (node (lf 155655) (lf 14630469686) (lf 155655) (lf 155655)) (node (lf 11745419427) (lf 8265123228703135580212) (lf 11745419427) (lf 11745419427)) (node (lf 119860459299010) (lf 9372026973210245202010) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056437) (lf 891813891221798932) (lf 2056437) (lf 2056437))) (node (node (lf 81000834017446539126980612) (lf 15435907174) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 1080980466318344246) (lf 7449468971) (lf 7449468971)) (node (lf 48384216547396) (lf 1130485979774369812) (lf 48384216547396) (lf 48384216547396)) (node (lf 3260681) (lf 855785096081817648) (lf 3260681) (lf 3260681))) (node (node (lf 46731190509573) (lf 981870487788011548) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638307680295) (lf 7822338327135587500096) (lf 34638307680295) (lf 34638307680295)) (node (lf 9371954918371161129118) (lf 1130534359494672422) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211601)) (node (node (lf 14966579351) (lf 9371927868729675431980) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 8412670172889455689804) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738633) (lf 891787499989942280) (lf 66527500738633) (lf 66527500738633)) (lf 1008922871206674439))) (node (node (node (lf 1335443) (lf 116561118134336) (lf 1335443) (lf 1335443)) (node (lf 96768164659336) (lf 1035926877456089140) (lf 96768164659336) (lf 96768164659336)) (node (lf 15839371404) (lf 8855473108646722584676) (lf 15839371404) (lf 15839371404)) (node (lf 2007221) (lf 1071957876451164182) (lf 2007221) (lf 2007221))) (node (node (lf 647179) (lf 8412490002516081475612) (lf 647179) (lf 647179)) (node (lf 35737416605713) (lf 1080989262411497526) (lf 35737416605713) (lf 35737416605713)) (node (lf 5973385289) (lf 1103503964429336596) (lf 5973385289) (lf 5973385289)) (node (lf 3195157) (lf 12348686404) (lf 3195157) (lf 3195157))) (node (node (lf 7822230220957683957892) (lf 810742494550982700) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819325099) (lf 8412724209487914467392) (lf 12819325099) (lf 12819325099)) (node (lf 15101264032) (lf 1130525564072607792) (lf 15101264032) (lf 15101264032)) (lf 3309935)) (node (node (lf 1008894837821505680) (lf 1080958476622889004) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127007486189767) (lf 9371972922318135263308) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 666609716033650700) (lf 1957999) (lf 1957999)) (lf 1144039658738401380))) (node (node (node (lf 10000343173) (lf 139651399532616) (lf 10000343173) (lf 10000343173)) (node (lf 95669055742114) (lf 102262634922038) (lf 95669055742114) (lf 95669055742114)) (node (lf 16040714439) (lf 139646433427562) (lf 16040714439) (lf 16040714439)) (node (lf 8121139288) (lf 972865487422292000) (lf 8121139288) (lf 8121139288))) (node (node (lf 1140957193) (lf 9371756723147742019612) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 8412580091001303466042) (lf 106114751766673) (lf 106114751766673)) (node (lf 123159866671304) (lf 1130534358420930582) (lf 123159866671304) (lf 123159866671304)) (node (lf 3211559) (lf 972881979022803006) (lf 3211559) (lf 3211559))) (node (node (lf 14698373267) (lf 1008900880973873196) (lf 14698373267) (lf 14698373267)) (node (lf 140200686117023) (lf 8265060189303468556360) (lf 140200686117023) (lf 140200686117023)) (node (lf 55531914428452) (lf 1130514570432561222) (lf 55531914428452) (lf 55531914428452)) (lf 1008892087498440732)) (node (node (lf 12013887651) (lf 8412553066105004310580) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852101) (lf 8486529211176512684116) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192058031) (lf 828759097855049740) (lf 132507192058031) (lf 132507192058031)) (lf 123155772080156))) (node (node (node (lf 9740205138888510980100) (lf 125358956118106) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 1035937872303685686) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 137997836943368) (lf 6107603027) (lf 6107603027)) (node (lf 1148555360443678942) (lf 828759099599880230) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 792721505079361672) (lf 9371783744745506291740) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12550824099) (lf 8486511182484352008250) (lf 12550824099) (lf 12550824099)) (node (lf 8523620447) (lf 1130507971080994852) (lf 8523620447) (lf 8523620447)) (node (lf 3350935) (lf 6979977284) (lf 3350935) (lf 3350935))) (node (node (lf 87971467526284) (lf 8043681230626878980140) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115691389089) (lf 1008916275747618888) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143297191) (lf 5460866824533992112136) (lf 131407143297191) (lf 131407143297191)) (lf 1080962874132037643)) (node (node (lf 12148121765) (lf 7822338320538517733428) (lf 12148121765) (lf 12148121765)) (node (lf 14497161352) (lf 8855446081551400173658) (lf 14497161352) (lf 14497161352)) (node (lf 62129789796432) (lf 999876089399083020) (lf 62129789796432) (lf 62129789796432)) (lf 105565196386356)))) (node (node (node (node (lf 548875) (lf 868406) (lf 548875) (lf 548875)) (node (lf 11879637157) (lf 9371927873127721943092) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921869) (lf 8855464099248444571744) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056439) (lf 909808493958610964) (lf 2056439) (lf 2056439))) (node (node (lf 112711552868493) (lf 16107044970) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 1035947767908483126) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530389) (lf 1130494775867523092) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195149) (lf 855780693203468336) (lf 3195149) (lf 3195149))) (node (node (lf 10182981046450943836164) (lf 1008892085552283676) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65425170161687) (lf 918839885153534016) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332690018385) (lf 138000118349866) (lf 53332690018385) (lf 53332690018385)) (lf 3342673)) (node (node (lf 10625612834976808796176) (lf 8855446056262632734764) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55530505183301) (lf 9371900864724097204300) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 972852293282758664) (lf 61030076604459) (lf 61030076604459)) (lf 1026937272333533268))) (node (node (node (lf 1089541) (lf 131954281152576) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1080962874132480052) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 125352379498596) (lf 6376005711) (lf 6376005711)) (node (lf 991351) (lf 747685504442744864) (lf 991351) (lf 991351))) (node (node (lf 1187975) (lf 9371720694350722990108) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491191824) (lf 1080990361923141686) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8120901705) (lf 1130493676490096662) (lf 8120901705) (lf 8120901705)) (node (lf 3227927) (lf 972886383511928902) (lf 3227927) (lf 3227927))) (node (node (lf 86871553228934) (lf 7822230229749414133804) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356244535) (lf 9371972915721065496640) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 138001998348358) (lf 7181492323) (lf 7181492323)) (lf 3219847)) (node (node (lf 1008911880453062800) (lf 900818886352879668) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1035941177416278150) (lf 1144026463994724428) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129856929839) (lf 8781316788803793485836) (lf 62129856929839) (lf 62129856929839)) (lf 131948912394251))) (node (node (node (lf 11074183301) (lf 126457528238156) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 981890277923356726) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 1130485978969063432) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056379) (lf 7969759141945038684196) (lf 2056379) (lf 2056379))) (node (node (lf 2214731785) (lf 1008892084880850972) (lf 2214731785) (lf 2214731785)) (node (lf 16174817457) (lf 9371810782835944980538) (lf 16174817457) (lf 16174817457)) (node (lf 6308978762) (lf 1130500274231050272) (lf 6308978762) (lf 6308978762)) (node (lf 3326247) (lf 972881979022901310) (lf 3326247) (lf 3326247))) (node (node (lf 119859250954386) (lf 94566053494828) (lf 119859250954386) (lf 119859250954386)) (node (lf 1144019871287689390) (lf 8412670170690432434248) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1099008066820260004) (lf 1130534361642156102) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 85769020735499)) (node (node (lf 29140078338083) (lf 7822284277342989189172) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166948361) (lf 9371972926716181774420) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203773452463) (lf 101164465553420) (lf 140203773452463) (lf 140203773452463)) (lf 10469965852))) (node (node (node (lf 13490004101) (lf 139652607492186) (lf 13490004101) (lf 13490004101)) (node (lf 792728653582860428) (lf 1008918473160097846) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586627) (lf 1130485979237498892) (lf 6107586627) (lf 6107586627)) (node (lf 3162371) (lf 909828290939273254) (lf 3162371) (lf 3162371))) (node (node (lf 1220755) (lf 9371810766343270563868) (lf 1220755) (lf 1220755)) (node (lf 3557179428) (lf 1026922976736215098) (lf 3557179428) (lf 3557179428)) (node (lf 8523604059) (lf 137999715991588) (lf 8523604059) (lf 8523604059)) (node (lf 3260741) (lf 972886377069412422) (lf 3260741) (lf 3260741))) (node (node (lf 6375612447) (lf 8265060173910305767468) (lf 6375612447) (lf 6375612447)) (node (lf 106115624272032) (lf 8855464086054305038408) (lf 106115624272032) (lf 106115624272032)) (node (lf 1071983720075411622) (lf 101164197117960) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 116557292929078)) (node (node (lf 15369412773) (lf 8486421107193269551156) (lf 15369412773) (lf 15369412773)) (node (lf 58829979639883) (lf 1026940568922259546) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175186156) (lf 720657309608706068) (lf 16175186156) (lf 16175186156)) (lf 123157382692916)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105565599039546) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 8855446060660679245876) (lf 11879637129) (lf 11879637129)) (node (lf 43985633099788) (lf 1035951067651424352) (lf 43985633099788) (lf 43985633099788)) (node (lf 2056419) (lf 828752501456273430) (lf 2056419) (lf 2056419))) (node (node (lf 774704907479523460) (lf 139654083887216) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11745452199) (lf 1144034160575987766) (lf 11745452199) (lf 11745452199)) (node (lf 134154915848340) (lf 134702523645972) (lf 134154915848340) (lf 134154915848340)) (node (lf 3326221) (lf 891817192172601406) (lf 3326221) (lf 3326221))) (node (node (lf 99516339626117) (lf 1026906484061798428) (lf 99516339626117) (lf 99516339626117)) (node (lf 12886417588) (lf 8412670166292385923136) (lf 12886417588) (lf 12886417588)) (node (lf 53332622901328) (lf 1130525563669954602) (lf 53332622901328) (lf 53332622901328)) (lf 3277151)) (node (node (lf 106113677910173) (lf 9371972904725949218860) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681079912863791333380) (lf 8486511192379956658252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 58830449360938) (lf 6124985642184786214924) (lf 58830449360938) (lf 58830449360938)) (lf 116556286296071))) (node (node (node (lf 4630585349) (lf 116561655005256) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 1144013269855305780) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 1144039658134372452) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 1071957877122252832) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302663) (lf 7527082315773431414812) (lf 1302663) (lf 1302663)) (node (lf 106114751783085) (lf 8053932086) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769417) (lf 138001058545686) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178785) (lf 118759604551760) (lf 3178785) (lf 3178785))) (node (node (lf 12550660253) (lf 8486313016404165951532) (lf 12550660253) (lf 12550660253)) (node (lf 69823350956079) (lf 9371981922920320254016) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504007363) (lf 138004682702958) (lf 15504007363) (lf 15504007363)) (lf 12080701492)) (node (node (lf 2886000675) (lf 1008905279020384308) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 981901274113589332) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324327) (lf 6272631652368769122316) (lf 69826438324327) (lf 69826438324327)) (lf 131950456012912))) (node (node (node (lf 581639) (lf 123159530176596) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 105560230330422) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 1130496974085505032) (lf 62128917192777) (lf 62128917192777)) (node (lf 2089087) (lf 101166076166180) (lf 2089087) (lf 2089087))) (node (node (lf 5436088337) (lf 1080949679992520732) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 954865382698156090) (lf 1466419) (lf 1466419)) (node (lf 14967070931) (lf 1130514567882424352) (lf 14967070931) (lf 14967070931)) (node (lf 3309867) (lf 972881980096708670) (lf 3309867) (lf 3309867))) (node (node (lf 2147721236) (lf 9371783753541599313964) (lf 2147721236) (lf 2147721236)) (node (lf 1144019321196232862) (lf 954873080219074632) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 61029942616103) (lf 1130534361910591562) (lf 61029942616103) (lf 61029942616103)) (lf 1144008871808172039)) (node (node (lf 55528894275589) (lf 8486367063997741006900) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729796874249) (lf 1080980466318524500) (lf 57729796874249) (lf 57729796874249)) (node (lf 1144046262788145326) (lf 1071957875780075532) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 105564659515436))) (node (node (node (lf 352267) (lf 131956428636256) (lf 352267) (lf 352267)) (node (lf 1062946280693858444) (lf 1080976068271767606) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916691) (lf 1130496974353940492) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 101166210678822) (lf 3252619) (lf 3252619))) (node (node (lf 12013723795) (lf 918820093944234012) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 1035930175990972474) (lf 101716973740197) (lf 101716973740197)) (node (lf 123710025195679) (lf 134702523793446) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227975) (lf 118754235842640) (lf 3227975) (lf 3227975))) (node (node (lf 1319071) (lf 8265096202707324796972) (lf 1319071) (lf 1319071)) (node (lf 1597507) (lf 8855473093253559795784) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 101164197412872) (lf 62129454243941) (lf 62129454243941)) (lf 139646432886795)) (node (node (lf 125905692565637) (lf 8043735278220454035508) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 1035947768177016922) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175169712) (lf 6493992585651732906004) (lf 16175169712) (lf 16175169712)) (lf 131953475846196))))) (node (node (node (node (node (lf 155653) (lf 13422362678) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 8855392017465150701620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982156300482) (lf 119854821359706) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 679987) (lf 7453250299084138692628) (lf 679987) (lf 679987))) (node (node (lf 42334217805837) (lf 131956697071716) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 1026937269984591926) (lf 7449485359) (lf 7449485359)) (node (lf 48933972369429) (lf 137998105182220) (lf 48933972369429) (lf 48933972369429)) (node (lf 3178761) (lf 855777394668585002) (lf 3178761) (lf 3178761))) (node (node (lf 29139004465171) (lf 8855392004271011168284) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098979476296319124) (lf 1080966173204283450) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1144037465621479630) (lf 137999850012710) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244363) (lf 1071978764487688286) (lf 3244363) (lf 3244363))) (node (node (lf 1564831) (lf 9371900847131911159852) (lf 1564831) (lf 1564831)) (node (lf 14161600707) (lf 9372026963314640552008) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 74773770567688) (lf 66527500755017) (lf 66527500755017)) (lf 1144019866924613643))) (node (node (node (lf 1204359) (lf 12483231802) (lf 1204359) (lf 1204359)) (node (lf 12416589961) (lf 8855464075059188760628) (lf 12416589961) (lf 12416589961)) (node (lf 13758972044) (lf 9372026976508780085344) (lf 13758972044) (lf 13758972044)) (node (lf 9224480056518695862450) (lf 972878684648833046) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 253969) (lf 7527046286976412385308) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 123153356161078) (lf 16040583343) (lf 16040583343)) (node (lf 531476438579724310) (lf 1130514567077117972) (lf 531476438579724310) (lf 531476438579724310)) (node (lf 3293455) (lf 104465953521726) (lf 3293455) (lf 3293455))) (node (node (lf 954848892909928580) (lf 85769960898588) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959832618) (lf 8412697187890150195264) (lf 3959832618) (lf 3959832618)) (node (lf 123709958062240) (lf 1130512369932877872) (lf 123709958062240) (lf 123709958062240)) (lf 3162479)) (node (node (lf 123708011454621) (lf 1080958476085968940) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 1026932872340865100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676909) (lf 666609715228344332) (lf 15906676909) (lf 15906676909)) (lf 123154362990688))) (node (node (node (lf 4630683653) (lf 13422641224) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431523) (lf 1026922976333217846) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 1144040757646000230) (lf 14966972619) (lf 14966972619)) (node (lf 66528440295513) (lf 972865486348386336) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1695919) (lf 8486313007608072929308) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 7822284280641524072506) (lf 12953460909) (lf 12953460909)) (node (lf 15034163412) (lf 137998776270870) (lf 15034163412) (lf 15034163412)) (node (lf 3195173) (lf 122058139566174) (lf 3195173) (lf 3195173))) (node (node (lf 12550660243) (lf 918828887084285996) (lf 12550660243) (lf 12550660243)) (node (lf 106115691405471) (lf 9372026958916594040896) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731139018789) (lf 138001460822078) (lf 57731139018789) (lf 57731139018789)) (lf 983051)) (node (node (lf 11476983971) (lf 98964100005940) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745223) (lf 1008922871877861460) (lf 57730333745223) (lf 57730333745223)) (node (lf 110621361578709332299202606) (lf 7453250294686092181516) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 109961632350236))) (node (node (node (lf 1122313) (lf 14228062292) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 981894675969933366) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461164236816) (lf 1130514566271811592) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 140204310388959) (lf 8191327236412815376420) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805715081) (lf 837755299711893532) (lf 10805715081) (lf 10805715081)) (node (lf 12550840499) (lf 981886980462428218) (lf 12550840499) (lf 12550840499)) (node (lf 6510338139) (lf 1130496975964553252) (lf 6510338139) (lf 6510338139)) (node (lf 3309873) (lf 972888576092618820) (lf 3309873) (lf 3309873))) (node (node (lf 10805813389) (lf 864785694508711980) (lf 10805813389) (lf 10805813389)) (node (lf 35738289045536) (lf 8486511190180933402696) (lf 35738289045536) (lf 35738289045536)) (node (lf 127008828350631) (lf 1103512765488545886) (lf 127008828350631) (lf 127008828350631)) (lf 1026919677798285323)) (node (node (lf 15369281699) (lf 8486403092794760036404) (lf 15369281699) (lf 15369281699)) (node (lf 13490503816) (lf 8412724223781565628506) (lf 13490503816) (lf 13490503816)) (node (lf 62129856913457) (lf 891789697402585100) (lf 62129856913457) (lf 62129856913457)) (lf 126455380754476)))) (node (node (node (node (lf 286727) (lf 15033172022) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 8412697181293080428596) (lf 15503515811) (lf 15503515811)) (node (lf 119860593516738) (lf 1144034160576233562) (lf 119860593516738) (lf 119860593516738)) (node (lf 2007267) (lf 909828289731313684) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017453136398098442) (lf 131956831289446) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243495) (lf 116556286296118) (lf 4228243495) (lf 4228243495)) (node (lf 48384216547348) (lf 1103469879568367636) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293449) (lf 909828291610361904) (lf 3293449) (lf 3293449))) (node (node (lf 46732801187861) (lf 981870488727535644) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307680279) (lf 8265060184905422045248) (lf 34638307680279) (lf 34638307680279)) (node (lf 1144037465621381278) (lf 1130500274902138922) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3244369)) (node (node (lf 14966841503) (lf 8412724198492798189612) (lf 14966841503) (lf 14966841503)) (node (lf 1017928978064261315) (lf 8486457149184428113996) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 66528037642313) (lf 972852292208951304) (lf 66528037642313) (lf 66528037642313)) (lf 1008922873824018516))) (node (node (node (lf 1597587) (lf 125357211287616) (lf 1597587) (lf 1597587)) (node (lf 101166211170440) (lf 8855473082258443518004) (lf 101166211170440) (lf 101166211170440)) (node (lf 1695823) (lf 1035953266674679908) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 8191327228716233981974) (lf 2023543) (lf 2023543))) (node (node (lf 385055) (lf 8486276978811053899804) (lf 385055) (lf 385055)) (node (lf 62126769446957) (lf 125352379449398) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120901717) (lf 1103512760522489876) (lf 8120901717) (lf 8120901717)) (node (lf 3227925) (lf 118759604551748) (lf 3227925) (lf 3227925))) (node (node (lf 954862087519248516) (lf 7084360466799689891884) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12550824107) (lf 1008911876761583680) (lf 12550824107) (lf 12550824107)) (node (lf 1859683) (lf 138000521297968) (lf 1859683) (lf 1859683)) (lf 3342703)) (node (node (lf 1008911880453079196) (lf 9372026947921477763116) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 927851487757353094) (lf 8855473095452583051340) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129856929895) (lf 7969660049559096819724) (lf 62129856929895) (lf 62129856929895)) (lf 126452897759334))) (node (node (node (lf 11074084997) (lf 119860458373196) (lf 11074084997) (lf 11074084997)) (node (lf 102266259734699) (lf 1144016568389681206) (lf 102266259734699) (lf 102266259734699)) (node (lf 16040845519) (lf 1144046255204139120) (lf 16040845519) (lf 16040845519)) (node (lf 8121024600) (lf 828753601907441700) (lf 8121024600) (lf 8121024600))) (node (node (lf 2214731789) (lf 918820090991263772) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607917) (lf 8486367067296275890234) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 1130493677161185312) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 999903577189679166) (lf 3227943) (lf 3227943))) (node (node (lf 102265185861778) (lf 1026915279751790636) (lf 102265185861778) (lf 102265185861778)) (node (lf 140200551866543) (lf 918844283200045128) (lf 140200551866543) (lf 140200551866543)) (node (lf 134156258156770) (lf 138001997496390) (lf 134156258156770) (lf 134156258156770)) (lf 1026906486007955484)) (node (node (lf 15235113123) (lf 837768493851426868) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874309) (lf 1026937270387376212) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203907735759) (lf 7010555458514021908492) (lf 140203907735759) (lf 140203907735759)) (lf 125354795368476))) (node (node (node (lf 1188989884648439812) (lf 14630600794) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 130303739125901) (lf 109958276907062) (lf 130303739125901) (lf 130303739125901)) (node (lf 5704933443) (lf 1130534357481406472) (lf 5704933443) (lf 5704933443)) (node (lf 1148555360443678910) (lf 855785095410728998) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1204243) (lf 7822284264148849655836) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 1008908578226700346) (lf 12550824083) (lf 12550824083)) (node (lf 6510338079) (lf 1130512369127571492) (lf 6510338079) (lf 6510338079)) (node (lf 3178821) (lf 999917870841004100) (lf 3178821) (lf 3178821))) (node (node (lf 1302559) (lf 8486403088396713525292) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 9371954905720602493000) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805189808295) (lf 828743704423596040) (lf 135805189808295) (lf 135805189808295)) (lf 98965107179572)) (node (node (lf 11611185285) (lf 8043699249423435006004) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 1008926171352268890) (lf 1663051) (lf 1663051)) (node (lf 62129789796400) (lf 972854492306014220) (lf 62129789796400) (lf 62129789796400)) (lf 109963242962996)))) (node (node (node (node (lf 286739) (lf 16107044918) (lf 286739) (lf 286739)) (node (lf 12416508069) (lf 8412724202890844700724) (lf 12416508069) (lf 12416508069)) (node (lf 42336231399437) (lf 1026943868396666976) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 972858889278717972) (lf 2023651) (lf 2023651))) (node (node (lf 112710479093893) (lf 983146) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 119853881704502) (lf 11879702695) (lf 11879702695)) (node (lf 134154915848402) (lf 1130496974890811412) (lf 134154915848402) (lf 134154915848402)) (node (lf 3244301) (lf 972874282441506864) (lf 3244301) (lf 3244301))) (node (node (lf 99516339626131) (lf 1008892086491807772) (lf 99516339626131) (lf 99516339626131)) (node (lf 531458844581576742) (lf 9371864829330008408128) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 53332690018337) (lf 1130512369530224682) (lf 53332690018337) (lf 53332690018337)) (lf 3227993)) (node (node (lf 10625756950164884652048) (lf 1008900882584829996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042054213) (lf 981896877006602316) (lf 55531042054213) (lf 55531042054213)) (node (lf 60480320979018) (lf 5534689831825006821388) (lf 60480320979018) (lf 60480320979018)) (lf 1026937269984591883))) (node (node (node (lf 872488965) (lf 12885884992) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 98964100431924) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449747535) (lf 1144039658134257764) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 855785095008075808) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302673) (lf 810733698457960476) (lf 1302673) (lf 1302673)) (node (lf 11216124835161333678096) (lf 126451891093558) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332287332425) (lf 1130494776001740822) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277079) (lf 108864000032838) (lf 3277079) (lf 3277079))) (node (node (lf 86871553228934) (lf 8043591158634331406380) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956091) (lf 1035933474525855808) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 138002266783818) (lf 15504023779) (lf 15504023779)) (lf 125353386082315)) (node (node (lf 1335331) (lf 918833285130797108) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 1080976068808933452) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826572574823) (lf 6124994649384040972300) (lf 69826572574823) (lf 69826572574823)) (lf 9060679786))) (node (node (node (lf 73735) (lf 13691076684) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 1008911876090232886) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 1130491476527284232) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056429) (lf 828759099465662500) (lf 2056429) (lf 2056429))) (node (node (lf 3288473609) (lf 1026906483658768412) (lf 3288473609) (lf 3288473609)) (node (lf 16174686353) (lf 900822188109135930) (lf 16174686353) (lf 16174686353)) (node (lf 6107578442) (lf 138001058627616) (lf 6107578442) (lf 6107578442)) (node (lf 3162411) (lf 999903577189777470) (lf 3162411) (lf 3162411))) (node (node (lf 119859250970770) (lf 1144008871808253996) (lf 119859250970770) (lf 119859250970770)) (node (lf 1144019871287689374) (lf 8486457146985404858440) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 134156258156708) (lf 138002265931850) (lf 134156258156708) (lf 134156258156708)) (lf 954857684640038923)) (node (node (lf 55528894275619) (lf 8043645206227906461748) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259970569) (lf 1035944469642133588) (lf 57729259970569) (lf 57729259970569)) (node (lf 1144046262788341966) (lf 891813890684928012) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 139648446742556))) (node (node (node (lf 13490069641) (lf 125359358771296) (lf 13490069641) (lf 13490069641)) (node (lf 1062946280693907620) (lf 1026932871938015286) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107586579) (lf 1130491476795719692) (lf 6107586579) (lf 6107586579)) (node (lf 3187075) (lf 101166210482214) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 7822320292945868685340) (lf 12013707411) (lf 12013707411)) (node (lf 3557179412) (lf 8855464078357723643962) (lf 3557179412) (lf 3557179412)) (node (lf 105785658228184424664121374) (lf 1130534359360454692) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3342661) (lf 108858631127110) (lf 3342661) (lf 3342661))) (node (node (lf 4228112407) (lf 918828889097732140) (lf 4228112407) (lf 4228112407)) (node (lf 106115624206496) (lf 1026930674257133640) (lf 106115624206496) (lf 106115624206496)) (node (lf 1108012517094375590) (lf 891813890416492552) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 119855827861558)) (node (node (lf 15369281669) (lf 918833287144243252) (lf 15369281669) (lf 15369281669)) (node (lf 58829979607107) (lf 8855464095949909688410) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507124990128) (lf 7969714097152671875092) (lf 132507124990128) (lf 132507124990128)) (lf 125356405981236)))) (node (node (node (node (lf 1106053) (lf 109963645616186) (lf 1106053) (lf 1106053)) (node (lf 12416508041) (lf 1008905280631341108) (lf 12416508041) (lf 12416508041)) (node (lf 42336164282380) (lf 1080987063388291168) (lf 42336164282380) (lf 42336164282380)) (node (lf 2056371) (lf 828753600967917590) (lf 2056371) (lf 2056371))) (node (node (lf 918820095555379332) (lf 17046683768) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819226795) (lf 1026943867054456886) (lf 12819226795) (lf 12819226795)) (node (lf 6376071239) (lf 138001058529300) (lf 6376071239) (lf 6376071239)) (node (lf 3162383) (lf 909831590682116158) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670533) (lf 1026906485001322524) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 8486457142587358347328) (lf 1531963) (lf 1531963)) (node (lf 53332622901280) (lf 138000118644778) (lf 53332622901280) (lf 53332622901280)) (lf 3318163)) (node (node (lf 123705863954589) (lf 1035922479409578028) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926681115941660810297348) (lf 1008918473831350348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175177957) (lf 6272559594774731063308) (lf 16175177957) (lf 16175177957)) (lf 116557293224020))) (node (node (node (lf 1409392645) (lf 119860189937736) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 864793387331960886) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 1080990361923174502) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 855771895499833376) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433735) (lf 7822230220953321111580) (lf 1433735) (lf 1433735)) (node (lf 132503030849709) (lf 139646433312822) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691900407449987481672) (lf 1130507970141470742) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3211553) (lf 12348883024) (lf 3211553) (lf 3211553))) (node (node (lf 14698143901) (lf 810742498040643628) (lf 14698143901) (lf 14698143901)) (node (lf 69823350956063) (lf 1080969471202246720) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504007331) (lf 1130512370872401982) (lf 15504007331) (lf 15504007331)) (lf 13422878792)) (node (node (lf 11208532131) (lf 1026919677798301748) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 981901275053113428) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324303) (lf 828752500785184780) (lf 69826438324303) (lf 69826438324303)) (lf 94568469331996))) (node (node (node (lf 1122439) (lf 125358553464916) (lf 1122439) (lf 1122439)) (node (lf 26391299309604) (lf 105561169854518) (lf 26391299309604) (lf 26391299309604)) (node (lf 101553310987325458780586000) (lf 1130500272620437512) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438225983) (lf 909828290805055524) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5436219409) (lf 85769960472604) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 8855392020763685584954) (lf 3691421747) (lf 3691421747)) (node (lf 14967070923) (lf 137999447359520) (lf 14967070923) (lf 14967070923)) (node (lf 3178801) (lf 8781623061066245931070) (lf 3178801) (lf 3178801))) (node (node (lf 2147721228) (lf 7822284272944942678060) (lf 2147721228) (lf 2147721228)) (node (lf 1581121) (lf 9371900862525073948744) (lf 1581121) (lf 1581121)) (node (lf 57731273252903) (lf 138003608223824) (lf 57731273252903) (lf 57731273252903)) (lf 954862086109429812)) (node (node (lf 10773132750418740527108) (lf 864790092555223092) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745161) (lf 116556286476372) (lf 57730333745161) (lf 57730333745161)) (node (lf 9372026984762097385646) (lf 855760901994168332) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 109962706092076))) (node (node (node (lf 614411) (lf 15033368672) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 112158239719478) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 1130500272888872972) (lf 14698569923) (lf 14698569923)) (node (lf 3285391) (lf 1071957877524906022) (lf 3285391) (lf 3285391))) (node (node (lf 14161207443) (lf 8265096193911231774748) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 8855473085556978401338) (lf 101716973740181) (lf 101716973740181)) (node (lf 140202833862863) (lf 138001058676774) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293511) (lf 1071975465952673872) (lf 3293511) (lf 3293511))) (node (node (lf 10805829783) (lf 8412670155297269645356) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 1035937873511891016) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 8191210127429340741640) (lf 66527500755045) (lf 66527500755045)) (lf 864793387331960843)) (node (node (lf 125906229436549) (lf 8265096207105371308084) (lf 125906229436549) (lf 125906229436549)) (node (lf 113813212455107) (lf 8855473103149164445786) (lf 113813212455107) (lf 113813212455107)) (node (lf 974931) (lf 7453223277486374420500) (lf 974931) (lf 974931)) (lf 12080578612))))) (node (node (node (node (node (lf 286725) (lf 13690830902) (lf 286725) (lf 286725)) (node (lf 10847144912193109417990) (lf 954862085102796852) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 113263389532354) (lf 1144034160576118874) (lf 113263389532354) (lf 113263389532354)) (node (lf 64877763379250) (lf 828759098391920660) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 80999653353768227677749252) (lf 15301804132) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 1035944469373550646) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 137998105378828) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211529) (lf 972870983906525226) (lf 3211529) (lf 3211529))) (node (node (lf 46731190509587) (lf 954848890963263516) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098977826827436180) (lf 1144016568390189114) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008928926708908190) (lf 1130525563401519142) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342667)) (node (node (lf 1826975) (lf 981879283881033772) (lf 1826975) (lf 1826975)) (node (lf 15235342531) (lf 1144024264971583560) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642341) (lf 891787498379329544) (lf 66528037642341) (lf 66528037642341)) (lf 109960223457352))) (node (node (node (lf 1335431) (lf 139650460008506) (lf 1335431) (lf 1335431)) (node (lf 828759099600830600) (lf 1026919679140855860) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129756131049612) (lf 1144037459111116896) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007269) (lf 999900282413105174) (lf 2007269) (lf 2007269))) (node (node (lf 647185) (lf 7822194192156302082076) (lf 647185) (lf 647185)) (node (lf 8781505959783715651750) (lf 1035953265466703926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 134700107169812) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 1071961177267748926) (lf 3326223) (lf 3326223))) (node (node (lf 954862087519248530) (lf 1144000075715657756) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015911276715) (lf 981890279936835648) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101313184) (lf 1130514568956166192) (lf 15101313184) (lf 15101313184)) (lf 3244399)) (node (node (lf 123708011454609) (lf 94566053920812) (lf 123708011454609) (lf 123708011454609)) (node (lf 113812943986883) (lf 8855464088253328293964) (lf 113812943986883) (lf 113812943986883)) (node (lf 15906480301) (lf 7305577262904345001996) (lf 15906480301) (lf 15906480301)) (lf 125351439925259))) (node (node (node (lf 4630814725) (lf 131954818023496) (lf 4630814725) (lf 4630814725)) (node (lf 102816082649251) (lf 1035930175722176566) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 131949449314410) (lf 16040714443) (lf 16040714443)) (node (lf 66528373178456) (lf 999887084515262496) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 927837191354318982) (lf 810733701947621404) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686289) (lf 8043645209526441345082) (lf 11879686289) (lf 11879686289)) (node (lf 14564360392) (lf 1130525562327777302) (lf 14564360392) (lf 14564360392)) (node (lf 3227941) (lf 1071978769453793374) (lf 3227941) (lf 3227941))) (node (node (lf 14698143891) (lf 954857684640120876) (lf 14698143891) (lf 14698143891)) (node (lf 140200686117051) (lf 1144019866925072448) (lf 140200686117051) (lf 140200686117051)) (node (lf 57181383442500) (lf 1130534361105285182) (lf 57181383442500) (lf 57181383442500)) (lf 837755296490422283)) (node (node (lf 12013854883) (lf 1144013269854765108) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 1008922872817385556) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203907735783) (lf 765688907835981836) (lf 140203907735783) (lf 140203907735783)) (lf 112160655638556))) (node (node (node (lf 1188959098322862084) (lf 139652204838996) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390292621) (lf 1008916274136809526) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 137997836746760) (lf 1728595) (lf 1728595)) (node (lf 140204310257855) (lf 972867686445547556) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11879456905) (lf 8855274910680699322396) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 9371927876426256826426) (lf 12148170915) (lf 12148170915)) (node (lf 69825498701915) (lf 1130500274499485732) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326257) (lf 118753162035268) (lf 3326257) (lf 3326257))) (node (node (lf 10537312397) (lf 9371810775139363586092) (lf 10537312397) (lf 10537312397)) (node (lf 4362469408) (lf 1008916274808094792) (lf 4362469408) (lf 4362469408)) (node (lf 135805726941383) (lf 1130534363252768862) (lf 135805726941383) (lf 135805726941383)) (lf 98965107064884)) (node (node (lf 125905692565667) (lf 900818888634728500) (lf 125905692565667) (lf 125905692565667)) (node (lf 118760746303624) (lf 8486511200076538052698) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129856716849) (lf 909804095912099852) (lf 62129856716849) (lf 62129856716849)) (lf 11543593004)))) (node (node (node (node (lf 155659) (lf 15301640246) (lf 155659) (lf 155659)) (node (lf 15503581351) (lf 981883681927544884) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 8486529217773582450784) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 101165002522644) (lf 2007251) (lf 2007251))) (node (node (lf 81000834017453136196747268) (lf 15436021862) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7449468967) (lf 1144030862041055286) (lf 7449468967) (lf 7449468967)) (node (lf 46734747664404) (lf 1130491477332590612) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326217) (lf 101166881570864) (lf 3326217) (lf 3326217))) (node (node (lf 46732801122309) (lf 9371927859933582409756) (lf 46732801122309) (lf 46732801122309)) (node (lf 30239992635415) (lf 8412634137495366893632) (lf 30239992635415) (lf 30239992635415)) (node (lf 1144036915530023070) (lf 138001058709546) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3260753)) (node (node (lf 1318945) (lf 8486511174787770613804) (lf 1318945) (lf 1318945)) (node (lf 46734412128323) (lf 954875278302806092) (lf 46734412128323) (lf 46734412128323)) (node (lf 13282160193960349040712) (lf 74773770665992) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 1008922871206674443))) (node (node (node (lf 1597603) (lf 126456722931776) (lf 1597603) (lf 1597603)) (node (lf 101166882275464) (lf 1035926878395613236) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436465227) (lf 9371981942711529554020) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 828752502127362080) (lf 8523817079) (lf 8523817079))) (node (node (lf 647199) (lf 774704904928591900) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 1144039658134208566) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510288969) (lf 1130534358286712852) (lf 6510288969) (lf 6510288969)) (node (lf 3277077) (lf 12348883012) (lf 3277077) (lf 3277077))) (node (node (lf 3691175955) (lf 7379508371979579588652) (lf 3691175955) (lf 3691175955)) (node (lf 1126004372998078634) (lf 1026926275271098432) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6913040483) (lf 1130534360165761072) (lf 6913040483) (lf 6913040483)) (lf 3252619)) (node (node (lf 8265006124671624773776) (lf 1144008871808794668) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8486430125394151096454) (lf 1035940072535146572) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826572574827) (lf 8191020978444014092300) (lf 69826572574827) (lf 69826572574827)) (lf 126452897874022))) (node (node (node (lf 10000375941) (lf 123158993305676) (lf 10000375941) (lf 10000375941)) (node (lf 102266125508770) (lf 918839882200645686) (lf 102266125508770) (lf 102266125508770)) (node (lf 1071978770998051014) (lf 1130480481410842632) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2089211) (lf 828755800930730020) (lf 2089211) (lf 2089211))) (node (node (lf 3288473613) (lf 954848888547098652) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 864793390150582330) (lf 132503030833297) (lf 132503030833297)) (node (lf 51683154083914) (lf 1130494776672829472) (lf 51683154083914) (lf 51683154083914)) (node (lf 3260711) (lf 104460584517694) (lf 3260711) (lf 3260711))) (node (node (lf 119857371906194) (lf 1035922479140749356) (lf 119857371906194) (lf 119857371906194)) (node (lf 140200551866527) (lf 8043735289215570313288) (lf 140200551866527) (lf 140200551866527)) (node (lf 1099008066820260004) (lf 1130525565549002822) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1026906483658555403)) (node (node (lf 8338730055520019054755) (lf 9371783757939645825076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 8855464092651374805076) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735727) (lf 7969786150348663422988) (lf 140203907735727) (lf 140203907735727)) (lf 126454307012636))) (node (node (node (lf 1188989885118226438) (lf 131956025983066) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 97318390243469) (lf 1144024264971190326) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 1103463281961631756) (lf 5704933395) (lf 5704933395)) (node (lf 1148555360443547838) (lf 101166210383910) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1543675923) (lf 8412580074508629049372) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 9371954898024021098554) (lf 1482805) (lf 1482805)) (node (lf 69825498701903) (lf 1130514568150859812) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195205) (lf 118754235842628) (lf 3195205) (lf 3195205))) (node (node (lf 2214846487) (lf 900814490588217388) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 8486529204579442917448) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720846534) (lf 828752500516749320) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 105557411676171)) (node (node (lf 15369347237) (lf 8265060178308352278580) (lf 15369347237) (lf 15369347237)) (node (lf 58829979623499) (lf 9371954915616207143002) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129386946608) (lf 828744804740546580) (lf 62129386946608) (lf 62129386946608)) (lf 112162266251316)))) (node (node (node (node (lf 548883) (lf 983094) (lf 548883) (lf 548883)) (node (lf 11208532105) (lf 8486511179185817124916) (lf 11208532105) (lf 11208532105)) (node (lf 44535388872717) (lf 9371972933313251541088) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 999880487445594132) (lf 2023635) (lf 2023635))) (node (node (lf 112711552835717) (lf 17046683754) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 1080983764853276726) (lf 12819243183) (lf 12819243183)) (node (lf 1098997070630109332) (lf 1103478675661520916) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3260685) (lf 972874283515314224) (lf 3260685) (lf 3260685))) (node (node (lf 117108525670547) (lf 9371954881531346681884) (lf 117108525670547) (lf 117108525670547)) (node (lf 531454995955236886) (lf 8043735284817523802176) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 53332689952801) (lf 1130514568553513002) (lf 53332689952801) (lf 53332689952801)) (lf 3277145)) (node (node (lf 87046201075363972919820304) (lf 1026915280154820652) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042086981) (lf 9371927886321861476428) (lf 55531042086981) (lf 55531042086981)) (node (lf 60480320978986) (lf 5903624713299868942348) (lf 60480320978986) (lf 60480320978986)) (lf 116557293109332))) (node (node (node (lf 1409359877) (lf 139650862661696) (lf 1409359877) (lf 1409359877)) (node (lf 58827026571307) (lf 1144013269855191092) (lf 58827026571307) (lf 58827026571307)) (node (lf 5302214727) (lf 1080989262948466788) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 909828290536620064) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433745) (lf 7084360458003596869660) (lf 1433745) (lf 1433745)) (node (lf 11216124835161333661712) (lf 1144040757645852726) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 66526963769429) (lf 1130496975025029142) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293463) (lf 1071965575314260038) (lf 3293463) (lf 3293463))) (node (node (lf 10134634630) (lf 8264952087519248678956) (lf 10134634630) (lf 10134634630)) (node (lf 35738356211759) (lf 8855473088855513284672) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789635) (lf 138003608961118) (lf 15369789635) (lf 15369789635)) (lf 9060565003)) (node (node (lf 2617548835) (lf 954862082686631988) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 1144026463994839116) (lf 1646665) (lf 1646665)) (node (lf 62129856897071) (lf 828744804203675660) (lf 62129856897071) (lf 62129856897071)) (lf 8053932043))) (node (node (node (lf 188423) (lf 13691191372) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 1026926274868150326) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 1130493675550572552) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007277) (lf 7969786163542802956324) (lf 2007277) (lf 2007277))) (node (node (lf 5435957257) (lf 1035913683047727132) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607889) (lf 918836586618650682) (lf 132504104607889) (lf 132504104607889)) (node (lf 51683154083914) (lf 1130507970812559392) (lf 51683154083914) (lf 51683154083914)) (node (lf 3195179) (lf 104460584615998) (lf 3195179) (lf 3195179))) (node (node (lf 1286173) (lf 8043618180232095678508) (lf 1286173) (lf 1286173)) (node (lf 9371810785588751483038) (lf 954873079279550536) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892455) (lf 1130525565817438282) (lf 1892455) (lf 1892455)) (lf 981879282806915079)) (node (node (lf 29140078338053) (lf 8265006135112823734324) (lf 29140078338053) (lf 29140078338053)) (node (lf 57730333810761) (lf 1035944470581657684) (lf 57730333810761) (lf 57730333810761)) (node (lf 1144046262788341934) (lf 909828289194442764) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 98967589650476))) (node (node (node (lf 900799099506311300) (lf 126458870415456) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693907596) (lf 1035940071326974006) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698586323) (lf 1130493675819008012) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 972878685722574886) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 8486421093999130017820) (lf 14161191059) (lf 14161191059)) (node (lf 29140413874196) (lf 1026922977675739194) (lf 29140413874196) (lf 29140413874196)) (node (lf 123710025195727) (lf 1130496976098770982) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162439) (lf 972886378143219782) (lf 3162439) (lf 3162439))) (node (node (lf 6375596055) (lf 918828890037256236) (lf 6375596055) (lf 6375596055)) (node (lf 869299194036617376) (lf 9371972920119112007752) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1108016365720617126) (lf 101164197216264) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 126452897726518)) (node (node (lf 99517413499013) (lf 918833288083767348) (lf 99517413499013) (lf 99517413499013)) (node (lf 99739700883462732043010058) (lf 1026940569861783642) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507124990128) (lf 8191075026037589147668) (lf 132507124990128) (lf 132507124990128)) (lf 126455917625396)))) (node (node (node (node (lf 1204357) (lf 125356808634426) (lf 1204357) (lf 1204357)) (node (lf 12416589989) (lf 9371954894725486215220) (lf 12416589989) (lf 12416589989)) (node (lf 43985633050636) (lf 123153356243040) (lf 43985633050636) (lf 43985633050636)) (node (lf 1859795) (lf 855785094336987158) (lf 1859795) (lf 1859795))) (node (node (lf 918828891648401540) (lf 6641602571436743295004) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040452267) (lf 1035951066443415606) (lf 16040452267) (lf 16040452267)) (node (lf 6376071191) (lf 1103486372243030036) (lf 6376071191) (lf 6376071191)) (node (lf 3211535) (lf 104465953325118) (lf 3211535) (lf 3211535))) (node (node (lf 117110136348821) (lf 9371972895929856196636) (lf 117110136348821) (lf 117110136348821)) (node (lf 34088820293674) (lf 954868681233039424) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332220182560) (lf 1130534359763107882) (lf 53332220182560) (lf 53332220182560)) (lf 3228009)) (node (node (lf 123708011454623) (lf 8855473077860397006892) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681115943860034904068) (lf 1008918474770874444) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16175177933) (lf 6493920523659648335884) (lf 16175177933) (lf 16175177933)) (lf 119854821228551))) (node (node (node (lf 2483134469) (lf 123158724870216) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 918836583665713206) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 126451891126374) (lf 7449731143) (lf 7449731143)) (node (lf 974903) (lf 7969849211738563002400) (lf 974903) (lf 974903))) (node (node (lf 1695879) (lf 8043591149838238384156) (lf 1695879) (lf 1695879)) (node (lf 12953460911) (lf 131949449314358) (lf 12953460911) (lf 12953460911)) (node (lf 123709622493385) (lf 137998776172566) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244321) (lf 999917876880851032) (lf 3244321) (lf 3244321))) (node (node (lf 12550643859) (lf 810742498980167724) (lf 12550643859) (lf 12550643859)) (node (lf 69823216705591) (lf 105561170198592) (lf 69823216705591) (lf 69823216705591)) (node (lf 1035953273856082082) (lf 1130514569895690302) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 14228185172)) (node (node (lf 11476967587) (lf 1035926877187260468) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 9371927890719907987540) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324271) (lf 7453223273088327909388) (lf 69826438324271) (lf 69826438324271)) (lf 98966515908636))) (node (node (node (lf 1237127) (lf 126458065109076) (lf 1237127) (lf 1237127)) (node (lf 26391299309580) (lf 1144019866924613686) (lf 26391299309580) (lf 26391299309580)) (node (lf 101553901283135817486237712) (lf 138001058430984) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826908110942) (lf 101166076264484) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 9731940489) (lf 1144000075715231772) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 954865383637680186) (lf 3959857203) (lf 3959857203)) (node (lf 14698569931) (lf 1130525562998865952) (lf 14698569931) (lf 14698569931)) (node (lf 3211569) (lf 1071961172301643838) (lf 3211569) (lf 3211569))) (node (node (lf 1946320908) (lf 8265006130714777223212) (lf 1946320908) (lf 1946320908)) (node (lf 35738356162593) (lf 8265123239698251857992) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 16845176912) (lf 61029808136231) (lf 61029808136231)) (lf 1008905281637974068)) (node (node (lf 10773348923200854310916) (lf 7822320306140008218676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119310502125705) (lf 1144030862041235540) (lf 119310502125705) (lf 119310502125705)) (node (lf 1144045712428351662) (lf 972854491232108556) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 116559775957036))) (node (node (node (lf 1155085) (lf 139653010145376) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 1144026463994478646) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 138001058463756) (lf 14698569875) (lf 14698569875)) (node (lf 3293443) (lf 855775195645329446) (lf 3293443) (lf 3293443))) (node (node (lf 1466515) (lf 8412670146501176623132) (lf 1466515) (lf 1466515)) (node (lf 99517816152213) (lf 9371981919621785370682) (lf 99517816152213) (lf 99517816152213)) (node (lf 140202833862815) (lf 1130507971215212582) (lf 140202833862815) (lf 140202833862815)) (node (lf 3342663) (lf 999917871512141912) (lf 3342663) (lf 3342663))) (node (node (lf 12819112095) (lf 8486457131592242069548) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 1080973869248757832) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498697) (lf 891787497708224520) (lf 57731273498697) (lf 57731273498697)) (lf 954868683179196480)) (node (node (lf 8412526040113556504708) (lf 8412670159695316156468) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410416455883) (lf 1035947769116541018) (lf 120410416455883) (lf 120410416455883)) (node (lf 974899) (lf 828753600833699860) (lf 974899) (lf 974899)) (lf 139650057355316))))))
set_option maxRecDepth 524288 in
private def p31657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3433d87271a52178c4cf85c31ff308ec57e4ff79fe205fc66980db1a513f6e329864f1fb53fc60c28ff11f9a33e411e90011ff23fda7ffc6531ffd4006329807b1a1a3ffe7bb829d1ff700ac1284ff79fde0a3c02c86530c9e02c4350867b0d9a0d6c14e8d0d03763fda7f9c6530c9e3fcc1a94ff99ff63fd67cc8cd29fe308f47f78fcd19f20a3c02c86530ca2193c7e18c7d1f3a01e468683531fea3fe47f880b106b603147fd8cd31f2232e40bb8faf1a563ff60d2850a9ff705bc7c88cb89ff306ec14780590d4219ec3668ff7840a156c6964ff58ca6193c1a98c7d019a334c7f9c36b1a413fc603c816d02fe02c40668cd29fdf194421d843f1a4b349c6c48d249fdb1944327850e9fd7179c2f28d5e935b193c4cf89ad13493fa60bf835a935b16ec4d64fe780f6095c067800c9fcb36246a74fe38d6604c27f0c067000a04c27efc087055e1a4c7eec7330dbd3f6e1bc83529fb33f5c0584fd39fa602c25a2c72f0d652cde3278b45167a16ec59b4fd78d663f5639786a09fa71a8c7e8cf3d02611b9634086e49f9f00241d2400d850a19441578f8f0dba003402b805b0cea32dc66086d51b1209042c98cc29f9b0a847cd4fcb830a0d6a7e4cfc919d13e160b48f849f9309546874fc580ae00e40698fb180ce3e5e0588f8b9f161a121abc653038a094211ec23d1a5e194c3278fb106a508f61ab823d0caa194c15482751f130a747e2445185020164329864f1efe3e3a1abc45102da0d5c11e826b1a3e01ec1378d2f04fe06346b38f830312332c02b817f19c60364058869d0cea1b7412982af0ca6193c7bfc35d06a51146329864f08a20a841ad445188a2055c7bf8d3b1f12338c1b581a89f130d5c11e826f1a5e09ac68f8d0b00b209fc03d82530ca6193c7cb835306ba3e223abc7570d913e660b28fae88a33e642288fc918d911461ab823d04d6347c7d682a11a1609bc697827f00f6194c327835306ba11427e4c2231a753f1e39886c886af061411e8fc3052e194c3278fb106ad3f16128802b0dc53f0e32a865304ee09ec14e8fbe9f8309ec7dfc1bf04a13ef6222850e9f771cc437b4fb981621a7433a870909ca11727dbc7330d3d08f611e8d3a9f6b1aec0ca4fb3832602c47c586ba9f5f194c32881509f4719d43428066847b08f47cdc1851f591b8e0c28f76847b08f47ce8d1f00f6194c32780b704fa0a8414b8d0b1a5e095412b8cf51912014404d815706a60d741b58ce308a2088c636467d81e204ca228c0d91f2e01640c986bb0d7e1b0433a867b0cfa1a7434486e3016201bc15a84511ac13e1e101895b8d6a1ca436749578262019c3adc6b10eaf1cc4342423d8ca6193c0c283530ca6193c1ad835d1f3a347c32886530eb6255c4c3823d0eae3e6c03d8f868eb73e6c7ce8d1f00f6194c3278fa30eb6256c4d4823d030a3e7c1ae8faf1f0f031414b8d2f1f0e338c1b58d3a9f5f3e7468f8fa31f5e3ec61b48d3a9f5f0d747ce8d1f0ca6193c4ad89a9047a1d6c7cd807b1a5e3eb40c6817f1ace338c7c180d91f1d3e763298f9c9f4701ec7cf835d1f463e6c329864f06b609f415082971a1634bc02c8f899f1235827d6c6531f57193c1ad4fa98d6e06ec1018fa78d021b427d2c5310b293e8e0c684f31acd3e8636880b10d021a927cfc6530c9e0d4a7c8c6530ca23e427cec29d04993e6e7cb8f9999c634ec329864f06d60d4a7cbc16d0ca619440b78f9119953e560dd82029f27143c6b34f9181f205527c7c2af1f1b02c436e8f8b8e621a727c4c65101ba0abc36e86750d3a02c421784311f013e1e32986510c9e036415786dd0dc619d433e869d0d8202c47c18d670a1614440cb815702a13e16027809a9f07194421e84391f03354c6c48d5a9eff194c32780b51efb02dc1ad4f7b8c6e19827bcc1f317593dde329865102a93dd6224850e86ab18bc324435386aa03041a944958b8e19b20e4c6290929071e0e381c90c493dce03a83e49ee302442154f6f8c6216143234f6d8c5e198a7b5c2a906c13da6234848c9ecf070c0184f658c76198a7b1c19106c53d8608080ff0c493d7e0d2852a9ebb14fc31242c385ae0b0c063453f805600b429f4f5b839a0a7c1254f598c36183432c4f57853a09227aac29b04953d4e2d184229ea318ec19c83149e9f12ac7a6c46909153d2e2248f2e880b0e0c2024d8988860e0c2064bad8c560c641814ba7974e2eb42bd8587175d2eb65da857d17592e9e5d48ba70b022e8a1e2c3c51b1a0f046c443c59e82363c1e28d869e930ac436487310db93d1e05a80b90a0d1ba639886e89e8b193c32c4f438172030c0d54f4187ae0efc6c543ad80c60eb279fc05d01ca01da79ec7290d693cee17283029e7302fc01841c38382070c3124f3780c6110c1d64f35888a1032799c44d018d3cc607b84809e5f06042834f2d81ca05f40d547198e621c620d9c0b3017606ba0d6c1b3016a06b2795c64f0ca62c0a794c45d0dee3c9e39887089e4b0a642ee440588861012284c62b03e61552282c509018614120f4c1fd03d200c2791c3ef099d3c860e282489e3f169c32c4f1d87de135278dc56b1e193c66080814e9e2f18d43254f1588f211ec0184f138c9617fc17945b18b6216cc0584f11855a17ba787c2e106660c7a786c1c505360842785c4e508e2133a784c2ad04b93c1e22b845b173d) (ReplayFast.packedGroup 6 0xcfc4a84b3d8c9e2cf4199833f16812cf63278abd066a296a4d2d017055235141b0861b0c16087c32a854f134a0864309864f12c62cbc16482b9167a15ec7fe8b34934b0b1416989a5132e161c4d350179042193c80b82c5135240644a850179042193c80b8a5b1682406619f8d30a02f20843278d31066a0ccc55e4ffd8ae215d422585da9ff30ce45244feb834a0dd211ac2351043194c4104fe98c723f9e27586629eff10e421e84331efe34fa7edc653049e093401580c11eed08d611a8813067e1aa63278896864705ec7cc42e38afa192211ac32106460b8c17082df046a1aa2355cf8506f11aa63558f9b04a631847f38c811f2232f406f900902ca335c0b78fcd1942015c09886b10d6a1cc439486a90d9e3f6c7ca804319fe085c6754fe784b2095c67582211a451aae7cd8fe719ae05ec7cc8c8101961aaa7f3c0d30d553e460c18f908d573f4402a825300ce1a1434387310e661b243558f9519fe3f6c640825904ae33ac1098d229fb719443298fcd194204440ab815102a602d400f809a9f9b19443298fcc9fa319443298035006e32046508fcd81e6059c0a94f9b9f360036152829700193f0e170833f06413e160708f849f5b0b7c1904f9f8c36184c32785750bbd3e76154864f0caa00341528fad01863e262fd85da88a310f421c84509aa3037c804413380be062409945c19fa2016435186cf016217041044cf38e621b5263bccf318ee31ea6a4c6511a2e362468a4d138e5e1b32684c131196d341606a80cf189d33ce12d825719c9267e35f899d8e5e1a2233dc059204919d62c98d0288a3340c6c48d00861f1944327830e801b194c327800d06a50c3e251850f1a0d00362288fcd0cf6340c11e899f1fde19d46a48cf700f619446c48d01087e184c30d8579202e32d418786550ca60d741b58ccf02de00342fa8d09047617942ac8afc8ceb19446c48d01087e32d402b9017050a194c3278fdb06a605fc7f4835d018a0a748118cf700f602c434e8d050cea179c36e82b4911703740584451861e19ec11e899f1f9a195430d861308a217d42b8888b203e3562445c1d10ca619446c49019111626740f58feb15fa28b44d6c2df05e5222e3288d892032352444685e515fe08ec68e4451861e19ec4cf8fcd047a195430d86130bea15c42288cef19e635242f2855b04ea33947fc899c88a3186c30586550a9e222c2288d4904ea26b42f285ad1a3a09544ce49ad935a095468a8d1d0abe30ac2a28d129a93194c328864f1aa111460db8059050a195480e8d5908a208144ce85e50d9209d433a829d0dba3fa415880d919b5222e3288d891ab217942ad8c2b0a8a3522228c25304aa3e7468b430f8ca6193c1a9867b1fde194c328864f061e11446618d51196d1146187867b1f9a08f432986510c9e186c30984511b1215e44458cf71aa30a74128802f081a321e061835a911719446c48c87053a34542af888a990f19446c486530c9e0d6c061818d081a00bc1288d150dc7128c68d44518ca63e2468b430f8cf60c3c69a830f1fb63fa40628651081a00b4371430f80f619ec7f7899f1f9a08f432a86510c36184c1b585f50ae2321c8148ffd08a205bc6ac80d9061e362421f8d509eff1944670cd891a99321e3288d031a1236242f28d010ab230f259bc0d901aa315233dc99f1f9a08f48108fe71f86164c33d80d91f3e0dac228467b847a3f0c2c9902d1fce408421d807d133e0a147e6830f02da05bc33d825708a20dac32a861b0c2617d42b88b37055a30f42ad8f99190d2cde3278b35166e16d45a0467b8376194c32782410daa19d436e8f7f055d114632a861b0c2617d42b88ffd19c10c3e02c82850ca6193c22880b104aa1a7435086750cf61b743668ff11f2a0c3c1a9835d06320ad42da82f3146d3f0e11e899f20423f0c7ce8fcd0caa186c30985f50ae2347480fc5e50ab622327e1d02d1fce408402c823d087601f44cf82850caa094c7e1901f04ea088c68e8c5b0bca03547c6816d02de3e64668502da04208f47f7899f1f9a194c8168f89196d40b62c99028a0571b5c7eecfdd056140a632a861b0c2617d42b88cc91ffb17942ad8c3c9fcf3fbc65d8fdb1fd203140bf86530c9e0d4c7f381770ca2193c7fe8d369fcf3fbc7ed8fe9053a194c327835306ba05fc11e843b133e343c7f38f9918fd31de12a8c76a04f012c79f4ab98c9e2af455c85b51561409601b8066a047194432781771a0e3ff67fe8faea04308f47e6899f203e33dc2c986550bea34242f28892a03f194c7c44fe98ca6193c7f4501d9a06157c6a5501b8e661a4a7c6cf8d056140662af855b1aa1405e06e8d04a02b014404d501380f601640dd8ff104821b2c808c7330dad3f567ea86cca01f06941bc500d80b23fc27f6c4491fd93fe63298ff918792676327899d134616bc4d6500b8d3a1cc434850098092026a803c8ad118a076448c4aff8ca6193c57f85af15f5401621d843f1a951bfe37f868381621a0c35346818d921b4433a86810d0a1bf47e750038d4202c2800c0b10d3a1a8433a867b0d0a1bec7e7cfcf00d53ffe39786fa9fef1b4438e86fc9fe706d41284ff1837608127f7c1891a5b017c09c499f9fe2267c62e80d31fe6334a4cfcfcd047a3fdc7ff8d2119f234340dd8fef051e016432a86530c36184c11185f50ae234b413a855b040a)) (q (ReplayFast.packedGroup 6 0x352266cc6511a7e362457d4cbd80f61dbc344817b02da19441448fc519b636242518cd88edf3fe4344823502f606140b6807d0ede164c6888cd10522343c10a8fc519c91dbe344876f197a128c65f856b19da08546994cbf99ea085469d4cbd8186030405d864f0422177c0de8cf48edf01f47fc868902f606140b680c30182193c65e85df00fa3fe4251856b1a7a33643b78d14997b351c6718d1f0edf0a247e24689815208d40bd8187030a3e440b68055196a32c465e8cc71ff2034c81c8cb700f60a24058869d0d421cc439786850df61dbc66185930d12332a3b7c0c3018202ec02a86511b121034660802f06f6084465f8557077a0e92344c0c30182015432785df0ad6155c6608cc907923f3a2d8c51708c502a60bd8187030a3e440b680c100aa02a42d88cb1197a331c069828d20721a2481e80b10d421cbc36680c10ca63e541018ff3196d1a267c881850b6232f4146817b1962034c054823500aa0dd465c835f0ede2bca2d8c17b00ca16c434480d3166e334a344c0a902da1a244adc28d0ef5255e06086531f2a080c7f98cd08ef701543c2871d0da2080c00a800712ad16c6054818702da030402a86530d120a343bd85b10f0a1c743688f9504063fcc68d478580aa1a3435b8fe08ef71a2414680a902f605b4060805501a6032c63a8fcd2062323c66880ef1f2a256c09845b18d120a34054816d0186030402a864f0b621ca435186cf0406081c00885570162177c358c4411f0516c6344828d015208d40bd816d0186030402a864f0d6240ec279877b0f0a0b242ed8ac119c616b42d88fd59faa081a3c2c64f0ca629347ed895504763342358c6c10d6a1a24054817b01860304328864f153640fc32e8a530efa0b4c2ed8ce28d1302a40c2817b030e05b402a86510c9e194c7e88cd71a86034c03386850d121a2c398872f0e521ac435f903b02622a6c07684eb0f0940fe328864f0ca62a6c19a8a40a0771b0435a816d00aa1944329813101da13943c2c15302ae06523bec16d00aa19443298131032603b481d40a9815208d40bd81851f2201543278653196232f4069828d207e0dd481b835f15e61df419f878495e73e440bd8cb1030a32f41af8187198e40e40b680c10c9e194c0588f8f0d3a094c3988fdb0dba32dc15a823b0bc22bcc569503f9f2240fc6398035030e331c81c8185197a0a340bd8cb101a605b402a80c1207a3ec27d1cfa30d3940fe7c88187198e40e40c28cbd051a05ec65880d302da0154060903d01621a7439886851f9a4094645503d80f601e465b903118e540e63288439087a330c6c48cc0815305ec0c280c100aa194432983111fa2335c06980670d0a1a1c39887330d3a1a4c81c80a905020a1c6918d111fb640c41288253190200ac043903b82ae054a81cc18502f6335c06981871a8605b402a8651094634f46c48d3f00fa10e405850379a460c4465c4fcb8c9e194c14b8fca9f6f006c0588fb70ced40ce0789032a06b0a642ef5023837e408a819c05f031604d2378c72f0de140c632982670499402e80580b0a05f1a7c0584f278162118c793869ca05b0a642f9432381a6032c667832318f140a60778f911969408e3298265049d267e4cf81929ffb186c309864f1ff9408602a80cb010e01a480fc99d0d29406623884e509a1405e5f883ef174508fe03d823ea02b0a4c1284ff98ca63e2a5a2c05501a605bc0c98131168a1afa7eec7130dd61a6a36dc6db0e3a1a627cdc0e304de4052341c6830e253e2e0e2829b04a13cae430810d0fa13c1638e867e95e73e4432780c3030e176c663865d19952bb61e189a581623e2c0344821803e01240b581528daf1ca435146d58d4a02c2354cf9119790d5e16f82f4846b19443278653046a20847cd8f910d52348c65e80570daa335c06c816f0dae030406181871a862694688825106ae00bc67f840d050234fc03e84391f1a17842ed8aec934b0364327807b04fe26946a385db0bbe17842ab8f8d202610f467f856b1a79269622089a48daf3e443548cbd0daa335c0b780571a461944329815502a200ac01680f302d62bcc68886d71e0a351c4d2842d0876103469f49a584fe01ec06c89a49e0b32f45678b3d889a112c6a18afb894634f2567c64f0caa3e2236bcd231a2209fc03d80d90ca2193c062840d1a7e2b3c1518cff202606ec2ab82410baa1b5c2f08fdc959f348c688827f00f603645678d4695e73e4465e816f01b2015c32886531fb6094404c80c504fa0a7c2048d471a7e01f4567c43b134b2b3c7c646d58d52348c328865302f605540a88f99005603cc0ab8c81194201e4067803d010e1a4c34887330e621b7c36a89a504a209f414f82b115db351c567c5e71a81269664080791a46344413f8241037606e467f8ceb042a34c24accd230ca2194c1ae837502f605540a88f99005603cc0ab8c81194201e4067803d010e1a4c39986df055e09f413f82511a211aa6328861b0c26193c32a8653159e25644d2837106ea05ec0aa81511f3200ac0d2827704f6094410a81ef018a0a7c2b8850b0bea1aa45768651067e2a5455d8aa115522ac455c84e70afa3c12576c6510ca63cac5728b0115da2bcc57d84e70afa358a567c35d0ca62cf47fc8f2a934b194c4d249598c9e194c80b8958934b2cf45674821846a3e6c410864f134a2cf416290179352) (ReplayFast.packedGroup 6 0xe84309861b0af232fc02a864f1ace346c6838cc700f6157c0dd85c18622170455b46fb997e0f0c06b80550df634cc03d8fb89a67347c2af8cf68df70e84309861b0af232fc06b8055167a01ec37d4b3d8c9e347c67b8cb70cba0c4455b46fb81621a7435087310e5e1c2437d8f8295cf0014328865305322cf414c80050ca2194c831905f1a662b9a82fc44d20aa112c2168cdd0532015468a807b051202c434e87310d0a4182699c44d088e417c6998ff9089a415421680bf19ba0a6400286510ca63e440aa802b0422155c37f82891a7534ce226844720be113482a842d0532001432886531f22055401582511a660a2482ec28d19ed34ce66e8d330dfd2cf67d78155004a03cc82e8b3d0d51418e7d78155004a03cc82ed05d018d337600280d30196035c66e8f991909418600280550ca2194c0aa80f3204a328a82fcd571f22353a82ec0e301d205aa82dcfbb0d093fee00286510ca63fec6884ae795ce41667c884a31989345600286510ca63fec68a5057800a19443298d171ff73fec0aa505582ea05e47c88cc68dff015403e86ff2009414e2878d428def294c37b4b298ca22ca2828cd4d1b12355233ac6751a1534963288d24a09f194432785e70cba302a820c64f0caa4102695cd2b094632e2826c5fb0bad412e6b0844b1a992b9e2268d5c87f70e041fd4ae38ca2193c3298ae709d62b8a7eacfd5016141261438f948e071ccc38150478526031a035c05501621a74398868500d6001c57d42cf859e031a699cd330aba341c2518cb4a08b1944206412f806a104c04486930e661c2c0975043879e117219bc2a3066d3f8602a8fe09aa711242268d52a03b0f0c6aa4c79a03a31e2820c2a31f1140fe2268d60825f194432783c3025e11723bdc3110ef540f6141828d19f140c61499030a07718fc3034f8387861944814837b09ca3e0c2054fe581c610aa6a3cfe5081908f611e8d46a07300d4045431381aa10dc1895005885e01541c09004a0530154802c3c30749400606a80cb18f93fce384845e9fcb00a40634fe381c617ea7f0c55715f5358e6b18d669fb3128c6ae46a78d4e02c27e7c42f1ac13e8e65f8fa29f0319447c04fa39a220a2c6a34fa1878601a27c1c40f08b9358e2518cca9a9f128c66143fb8b260fea69dc6e3196d32fe1448cbe9a73145c7934d37933a1c3219bc64f066d34ce6b184a319910c4e1e4805520010c36189830d0c0d33d68028d53086e356a678c2551a2132f634e80b09927337c1418d1098f306ec57d4ac78182194c0da81bb158d2d165a2828f052233fa5a2cd0b051a351a594cfe51aad2bee7d0820492b70c444ad4ac784a23342529c6510c9e194c81f833306722b9a37bc6510c9e194c5298b29067e2b1a05dc05501751a264ce86e08647034c037c05500dd04be2888504817700e403340a981a60a043bd400582da030c06086510ca606140c3817b01521a2405d8005064633fc6838ccf0ede32f467b8fdb04a2094c015802f02a610340ab8d0300fa04bc1af903f19f240ec818872918f21a5c043412f8ede0c8c0c98b450d8240a43948c930d2e3f340438c78800b1a2406180c10c9e3fe4097877d0dee00123bec07b00fa33d2002c12f1ff202ec344817b030a05b402a877d1a2233440698cf101621a8457d872f000a3f8a678cff90186030432782911a3e177c2b584a31a292bee0bd8ff919a2034c66c477d8efa02ec344818502da015457d80051fa204c41448fd899db01547d84cdf851209fc6914afb825e1a240c2816d0186030402a864f0efa336405882890516351c2ef856b15f5336602a8fa298eb31d47e68c8e8efb05ec06980d719b904be7fc80bb0d1205ec0c3818502da01546a18cdf1a36034c03d8289025e02c434e86a10e621cbc35d86b30efa0d7c69b82191a5504be0c3865119b2355c6c48d4f0862357205dc689015205ec0c3818502da030c02a86510176341c6a18cdf1ff2034c68d8d3700f60a2410a8cf1007206e47e280670d0a1cc43398cd91aae10341bd812f0035336606180c10c9e10dc21d8d4f1ace0cde2b585de817702a40bd818502da030c06080550ca2194c05d832319fe333c228876f197a33dc7ed825104a600ac0178153081a055c681807d066e1ccc349808718f240c467c835f05063e3a19bc69f0d7a02c419b8192997b02a43b78451030a33fc191816d00aa01ec1448fb08edf00d401b8c791f9a324a228c65108a102ee06180c10c9e02ec37bc441086610f47c185df0ad6353205dc17b030a01543b786f70e621a1405d8039197a336466b4cbd817600e43b786f70e621a147fc817b00aa32f46688cd981a6019a65fc2911a3d32f63b786fb0e5e1a840bd816d00aa019403d82891a6602c40698b370432334a05dc76f0df61cbc350817b030a05b402a80bb042a33646758ccd00f60a2467640bb8ede1bec39786a11ff205ec0c2816d1a1e02ec03d8d3319d502ee7fc8d0f046a030c06080bb0c9e19540de8211042632f469a85931f1232fa699c05505123354676c0d3016133961af82b4997b030c06086510c36184c32786551b123e242b7476f8d12030c06080bb00aa19443b78cbd19ca06f410a82111a6a155c6c4840d1a7234cc1bd83c9074933963288cef1b12128c6764cd99ff2343c10a8ce4997b1a240c2876f19b23fe465e8cf58946))) (q (q (ReplayFast.packedGroup 6 0x140aa80f3089e2b9c65f80550c9e01f418780b1085a10e421d8f92861f08d47fc80550d3a1cc4342830f0b26409464a430f8d3a1cc43428055204a32ba097c12f000a19443278f91061e05d482a8f7519810c3e2278313168a2b9c7c88ca306262d14227830f08a210ec7e744519fb601f43288653000a05540768ae71f220154058869d0d421cc439786850d66342422886130ede019a309c07d00aa02c4350872f0d9a1a7439886dd0d22094c11a82b11f1e16b45298afb040e0fbc00381b70622022c659826b18e5114602a8cb90df633e2187c6510ca600140aa80ed1f2231ec367412f8626113c11a830f1ff23e44573845115c61944329800502aa03cc65f83a119ea0154309812f1a2e329403d803701621a743988685203a01a2097c651000a193c2878cbf00aa01f4058869d0e621aec34282350ca2194c002815501e63ebc0ab8d150d6a04bc2c98ce30ceb0d7c0c946139f2208d469985c10dc6164c6b145c18cea332a228cd271a1a164c697430f86260c3c82a8b3d011a3452187c44f06262d143288653000a0554076802b1f222b9c32784510a1e0c4c5a2844f1f222b9c3288653000a055401580ed08a20c3c189844f168a3e443c28ae7074233d42e08d2b1fb6094c309478580fa34ca33bc4a31aad184e1d086130c3615e402a8d1d1f1e3e342af8aff06663f522e0cf9115ce1944329800502aa00ac0768451074233d402a86770b82338403d8c7888a3194c062825118010c4e227831320820c4c59e8313000a1944327850f089e0c4c5738acf053e40f402a878519ee1dbc683807b08a23ec23c2c44f062629347c8800515ce19443298155004a2b3c14f802d207a334466e83b5192606ec03d80550aae3f847f884390da2331c38e83110f0933763bd8cc099a31dec65b4a4d8626113c82083131f222cf42278ae7207a293414f86771947340c649c77b19852cf600286510c9e143c82a4ae7800a034c06a8ff5200119de1c0843700fa40f40028f9100aa02c434e869f0d421cc4399872f0d0a19dc3668ae7167a0c3e1878cb4967b1944329800502aa03cc0768f9100aa06ec00d803719160c447ca4ae78ca2194c002815501e6325433d8cf6949b0e847cf4313889e001402a86510ca60314216844d0896337482a8155005603cc12886ff0626352c651807d006e3ec2189c44f0ca60314328800502aa00ac12886ff01e6113482a8a4d0aae0c4a37fccdf19263432189c6ff1abe34646aa8d2900f60c4a526c64f0caa413235accdd00aa325468c80371f41113e11a800500aa19443298ae7089e1aa411e81551fa200b435a807b0516164c69f8d89081a34f4216844519ba35046a183c302ee269235ac44f1ff60a4c688444f800a113c35a829516791ad622780050ca2194c35a840d005a055235acd3b15ce2d1422780050ca2193c59e850f0d691b3e02a8ccb1a3e342c0ba83111f52342235ac2930ca2194c002815501da3e4411a80550c9e41546708c7b1a922ca46818cc3037619741888a4d026208ec35a89550e520af43678ac10b5a082263dc6510ca600140aa80ed1f2208d402a807d0876164c67b8cb7062204c435a87290d4602c406980cb19a23e6463d4ce1a0aa1944329800502aa03b47c880551a3e359c684807b0d621ad439486a319c202c269dc44f000a1944327850f089e00143288d3b081a353e0168f769a772b9c2278235000a3e4459e82930b8234742c98d339a9e355a68ecf911ac5338606980cb19c52cf6328865320c5113e11a8651089e2cf47fc8ce1209634642c9905099c3031405f8ae70ca2194c00281550056084430d8613074215ba59ec44f1a2a41540628ae7000a19443298b45167a3e440aa802b01da09446708cdd180134560628235000a1944329903f088a35540aa85930056094468c4b3d889e41646ae45c18c26186c1d085791a3634cc59e444f818a02fc57380050ca2186c30986530b82345469d8155005603cc108844f1b1215ba227c5571ff232fc82a80d7085a08d402a844f0756347403d80b10d3a1a94398871d0d0a1cac6a985931652356432e85e30b89354e06b8055195e35a401b83db00d1347632a85f30c9e347c68d8d1d0cba178c1ed8b849a77170468a905515ce2d1469d4d15818a08d40028d531fda111468a85931a9534ee06b842d018a001402a86510ca63e440aa802b01da094460083ed1b1235246808cc100f60c447e94c01885a08d402a8c0100f602c4350872f0d6634242c98d030df6330a684c05519961bec6854c01885a031402a905719ee32dc03e831101623f5c68446ff8786035c21680c500aa1bfc82b8ca500f600dc4d245c18c262b9c04680bf0ca2194c00281550056186c1d080c50ade0842046c653018a19440028155005609440768f91046a023422285c115c705d46658cc30ceb164c65b45c1997e035c216823500aa1704699807b01621a8439786b30cea01542af8ccb0df70c4409845c18742184c30d857901ae10b406280550c9e1bfc6ad8d0320ae330c0dd807b0b8102367c886130742186c2bc8653018a194400281550056094465f80ed005a3ebc0ab83c301ae10b411a805520aa113c205840f1f061bec69d807b01621a7439886910e12117c22e85110a2e2b8c11d808d180216b4671cce31f323222600c6510c9e13ac6004f83a0aa) (ReplayFast.packedGroup 6 0x8f40bd8f991f5e09ec0ab81631fb60c1c1898205011e31dc18d835d034a256403e86510c9e05d41f88f8f085a10e41f9850b1a0e0c444a443f181ba033c642408f8626195413d8ae300fa194467c8c9918fa339c6869037008609640db820312921b441f7871d0d32023a102cae3196a32e46648cb318e6322c63b81b7019e00f404386950d261cbc39986c70d9a1b7c0ef82050af60ac211ecf9115c601f4327836f0d5233fc66b8d231a8a33ac0b7828101b206dc1f88f770182030c0c38d431efe2bec2ab855b0bbe08f21f8c1b7050201f411a80ed01e6328402183f515f608141f886a287eb01f42ad855d047a34f42258a531a810dbe1ba8f9115c6153c03e8235207a1bdc1f983f507de184c0ba869f018202d433b8cd3199e33341888ac712ae1b4438e86a50cfe02c40678c7501de0dba33bc175207a3e4457186af1f9a19dc06c835f01623e3c34e82530e62402435d815703251abe55c871b0d5e0d7c63b8f8e8d5f31f46738d0d04b200fc33d469f9f222b8c81e86130ca2194c0aa80ed01e61a7c6678ccd191e0c440db804304061a8e00d8f050da11a7e328865302aa03cc7d7815702ea40f47c88ae30cee03641af8fb28cef2b8c67c8c9919ce40dc0db8f87089d184e7c88cb1197232cc0b880d906be3e3c12982551fb632da2a7c00518c231742e0828306ea153a2e0c07d02f63ebc0b181571f323e440028c5d18a634146278c510506015c0ba803d0b82021c34987330d3e1dbc63345c1800a094c12b8fdb18b50cde7fc805b0f02330419b85c08a9f01f47c8800518ba2cdc6298c5500ae05d41af854f030e31a421c80b10d3a1cc435d819909ca1bda2a7c0051f22314c02b807d0ca2193c7d7815703261b0439486a3016210b421c850f18d1113e0778130861f001418782190436317a1b7c04300350c3e002844f0cee1944329817b02aa00ac59e80e91f3208d47c8836f15ce0c3c3098655084e2d12187c60b1f2208d40bd8f9906de2ca430d82210caa153c57382bf05a60c3c7fe8d350caa109c35786fa86df0dbc11286ce967b194c80a46138ca2194c0aa8025046a3e4432a8299018e109c226844b0c262bb657686f695cf2b9c65d4b29800a317a367c6f7000a195462c8c6518a60c441f784270d9d113e00286771f2208d4227822506e62cf48188655084e2ca257fcaff0ded2cf62278225167920860258820968b2d1469a48218ca2194c4104b458dee17041f786cf062233dc2c98d0a967b0dcc1898d350dee3e4457182350caa01f41f983ef1a1e32ec0ba8ae70d9e109c7e68cfd1f2a1b4438e86a50d6e02c409880ef191e036c654430f8c9e0c3a594c6f71a6a2bfe1f78cbb15ce1b3a576c3ef0d9d2b9e1888cfc8d9f1b3c5274ae380ae016465a444f846a3e4400286510c9e194c62c8c6518aa314c02c828d00fa05c4188844f18da10ec2c98c5b1fb6408c818829304a2094c62b8c4f0056033401f867b1eee0fbc0c38a9b0cba31a2227c07d00b20014329829918ce113c21780b10d421cbc3668ae3041206d40dd825118b52b8e14c80050c9e155c2ef844b18d615746314acf82fa031a55cc0d9019a31f219bc44b066d294e0db80dd085e0a0402c864f0ede2bec34e85570e6217542ef86dd0bc20a7c67882b0949b18ec3034a41853e177a51fc6390cc11b3e32786cf066a29fa445c05904091c6e32a86531f82093236bc4f501621b5c38d478586be3e3a3bec6a301611dbe217888a8df719542f98d61191235a42098ba68dc701641888fd48d9f19443298a4914820fbc51f46af8c9e1abc55c85bb0b5a2b0235ac4711e451abe3288a9315620fbc53b46138c26330a33dd00b011519de63082251a61184e33b8d4a88a30b04063444f800a315406d8c6686270c4c144828719fd0c4e82e8d10861f3ff42eb408d818a0d6a006c7290d5d0016046800d0ca600147d5808c825f0a5c1ad408d800a01543288653089e023469186a91f220554573802b005a04bc69f8d89081a102c69e80c5085a111c222840f1ff609447d1823d1a8601ec0bb8313016104be04686a9089e2b9c7e8823500fa04bc67f8ff91a221bfc2c9823d061e33b40bb8d43089a4102187c42d086e0cdc69e412f80fa023435486510ca600140aa80f319423ebc0ab844f15ce3f4433d86870e661a4c097816f19ae35047cc8c8108260222097c44f011a348c3288653000a05540798ca115ce19ec34287310d3a0a0403e80550c9e02c4216843920a5023622780050ca2193c097808d1ff21bfc228830f0ca236241f6800500aa195432986131f0234946a480d502aa01ec016840d081610b4222840f016235342fb8b290d3a179c82787310e12139423046138ca2001402a86531f220554573802d01e61034205842d088a103c6958613062602c403d8cb70efa346a189c69d0e621c2418983c30d63179c22f461380aa347c6578d6100f600dc5764451888e4102046c651025e0014327808d061f3ef482a408d889e40f4328812f1b120fb40468d251a0203547c88cdc811b04bc1878651000a194c7c88155005a1034046844506273f64662430f800a111c6a79044825f08d4189812f1ff23e445718313025e3fe43288653000a0554079844f15ce32fc02a864f061e329468b803700f63364058842d0d62143c6ab430f862604bc7fc86510ca6)) (q (ReplayFast.packedGroup 6 0x1522685c1eb060504b6079814c824f04b400f81269a1316bc3304d078c3e1532682c4770391340e1c183ae9a0316742fd4cff8c42154a67cc477092d135e27984d699ef11dc24c4cf585a617d2678c62f19a133be0f9830899db129c2914ceb895a1232674c5af0b31339e0d2837289a7139c2694ce58c5e192a671c2d306f133862468cdf8bfa192a66ec5390a6e00c2167c47709c10af615e82ce99b719c466cc5cf0b9a335e0ce852699ab173c063419d834606740634cd381d206a2668c4a70c95333e0c78526999b047c1834ccb821a057a664c18f02b9331e256864a998b07cc1814cc38b0e191a660c2df064932fe0df824a997b01f403d8cb4997718b43254cb988b2106a65bc19102b932d6298859a996711ac26a4cb180b21bf47ff8fa7200600444454caf80fa10ec3684ca981c2031a652c42b0811328e1c083c91929328614282911b993276224817b1912136c0d18506993300ec06a83d500d132561d2905b00d1324e024809c991f060c07c814c9917169c2144c8989b63c62642c0b9016e176a641c5e30ab2170a640c0ff05ca05320e1c625038600c429b81fe80cf0d7c0b8806698ff05d4188813098fb03cc0bd8163029931ee0a68151020213823b7c25503721dba63cc6090cb131de01680f501ee0c3c63ac5610ace1892639c6290cb131b614b82d898d70e1c1c2862498d31d5c4454205840a3a72633c5cd0cd531961ef807698c710cc3684c6182fe0d4262fc035079e105c034901f01112b3e02f8ace98bb03040d44c5b8a5e152a62cc59f0cb1315e1a280c6974f06345d34c55824a04b407a830298a70654044901b0d79314644580190749313e224830e98030a042ad85e50b852e9e1528f32968b11241d94b3d88920eb259bc2df063d2ca620b808895ff14640ca4afb85c20c82579c2810ab617947a4888a95db1b447da4ae78da23fca2eec2a50bb92b8e08a81e300612b1e244811292af255c1a846db8a3221ea043c6db010d2ae62ab830e84e309c432c4a53838607fa4cfc99d00d12566315831a8e3f157438f900c92af0a94335494986fa0e92410c2a50f03112c063476f84fe40ac12047338e121172398c669054a0d62397c02b01f60c140ff472d9eb21532395c33106c51b6618e835d06a11b1e16e82f283bb077436386d88e530a0438ec0cf007e096c38e472588ae1062391c46b0e430e4424543f3809e0fca38fcff707491c7603c8fde8cf701e433d471b80b22bea38bc0591fa91a0602d86808e2b05bc7e2471381ae410a2d8c4330b611c1e1418ce487f701f41fd470180f24082054c16f01511bfe21890288df701e481c46f7850e404a37ac3d91e8101b602a806c80d30154034420380b2080a045c0790115090603d8240874b016c1d2408780f2021a1fcc07d07f1082602c8208840f0164103413180ae04c21fbc07d07ed022603c80888cf31cbc33c46ef8e5e1c7a375c72f0e291b1e39786c68d5b1cbc35646d18e6232f2339c7310ce51b3e39887248d9b1cc438046c98dd61cb2362c6eb0e451b0637587128d671bac37a46af8e3a1caa354c71d0e411a9639487168d471ca436046a18e661bba33fc7330d89006e33f801a8cf319e400d46738ce6006a033c0d300aa019a34fc0592091125632784948d3b14847a543078c560c1a349c0611e35084603082108ce3193c338466d8c9e19b2335c64f0cd519be327866e89c3194427043af80c60eba03bc05d00ed04d602f81348a9b189c2a645558c4e15522a8c6270aa1154e3138552893718a424d44978c52125a24cc62909310c163158304861318ac18443038c560c0a197c653065d0ec603183b08767018c1d940b187da02c233ec62b1e7519de1c18f368c2701847864005800a3192305c00518b917060028c5a8a9f001463543f382d20fca227c5a30cb1019e4cf806682fb05f402f867c87eb03c409bc05f026d0fce070809d1e3e026a1f8c5a704e90ed614180d906be0aba09cc05f02fa04e21b7c5a708450cde02a80668627060429081aa861f018c1da423d8302143a11ac52103021432102ce7306223882058cfcb0085023e37587068087023c69a8043011e34c2021c0b102f63ebc0b18f9900fa3e440478235061e0dc42e086f707e60fbc1028ff90dfe32ec02b8175047a085c63b8ce9193a31fc02180cf0cf508f6187808f1a4108167c8808f046a0c3c1b880b102f63e6432a8ae7084e2bb2058c08f1a620c3c0478b2900fa08d41b886f707e602c47fc82170dfe081437f8d2119aa05d402b80d906be3f247c7420580fa3e446588cb90c260d7c19b40b19f22023c11a830f06e21bdc1f98b2900fa194c5718ae7207a2bfc1b78205018205b411e8d21062633547df865301b20d7c7c780b1147a1a8411d872f192a1acc22743138caa3f34213423d9f2232c465c80d915e508167c8823515fe208430586510c3a186c32a86531f5e055401580f302d60c1404c854d03fd023e1878f91000a023c6328d3f1a4e330c10e8223207a015c6818cef062206dc10186d10e3a1a64102817b1f323ebc641815700f2033c12d803f010d0816187808f000a319410e8d03044633bc0db8d3f207a3e4466180570622080c36487310dba349c11a865306ea336c06c835f147a0abc11d82531fb6345a047c2351f22182c30e865500fa153c10e822315c6) (ReplayFast.packedGroup 6 0x28d26f9c4891c2e14546f9508982f606aa815c1910a3d2b8e06b902a8e5f07c457140f181e21cba629c57d211103360668c529f9b19541f9470586fe1c12771c3931f99348606e8d209aaf01646ab4c83887e320a63bc44b18ed00fe01f8ee2a0c70f248314fd58b5e3f525bdc57d16f52ca60688b289a9b0a5c6a650cd88e2135a865c59f0bf5317e0688c5e8b63036c2d8470781b21c1a1fdc43707f51c0601a8700a11b10bc846450b830e142a864c187210141f601e907c9a1b15ec6864731831a1cc2863c31919dd054e328865302a600b40a880c3081a061402150c585ca0cba644c18719113c8614d8f208eab431403c807b04c21d52862c75503b21e52861c5a10b3e430c05c80a1013e050c011840aa18716842cf8409080e050c01180a2a18301440ff50bf84960a7c14985f8a17b33dc20450bb844a17e285cc55f0d0142de30084d4a16b42d404f80a30172050c20450b58046013c67b840aa16702dc05c824b216300bc20350af889a0a7c06350ad888a137420450ab8c320cba854c3970839429e08182f8a14b12fc29150a3834a149a850c1d904c1427e31c865ea13b18842ba509b8eb601a264ac447053e1762340cc950d0108260dd820895e3161c2c08af0a1330e5c69d509789e61ad284ac5890b0616346164ef387863b821e3c8490b02210a1e2c3c707891bd61e38d8f0dea364a1e3c3c71de52df65eb8397175d2dce2bd85890b0e2df25b7cb7516e62dba649c0df1925424e4c6839712f542460c3812ca11f14f4018508d86fe10441fb4f55838a3d52845c047079a15141cd450b888a137428545d7837a08422eac5d5018a175a793c5e91e4d42263188648a10f0b7430350318abe40c2842c1650139420e235848a98a700f4629508189ba053a83fc2ad06cd3b8677083cf07aa3bd283ec159019a022283dc5a70135314e0ac8c52a0f3187c24c50779a0e12626c3c3cd1b0d02a618880a89dc7096c0454ee19dc63b8283ac59d1f9d1a0e3418460a0e708ec78750698b6a419e19c8f7aa0c3419c8349061078d41c60dd871aa0df076417c5069a0c241a4833500d850e4032836c7bb055a1e0a834c0631de5419e830806300ba0f146c5806300ba0f146c9806300ba0f141df8d8e8dbf19fc36f50658b421962830d06520ce41a483083b900ba3612835c0b100094186832906720c241a602e90638782418a833d06500c601746c39067079a35fa833d06500ba018c6c55065894e41941ea87430c8f18cc323506580c6419477083c91dd5419603183c31dc70f6c771444f8c4e113a1e3c3c307920f1a77bc5ff05e93bce77983d907b63bda779cef307ba3bd2831c3bb1b01418602e8d8ea0bf14d42a943c7878e3bea2bbc3bd1dd515ce2bb86150ae54176317865ea0b7169c04c842aa0b302fc0149054a0af0e041fb50558b3e101a64ac019000e3252829c2dd1f5541462ce854ca09f00ec034839b209b1a84343504b8c72198a824c5a51e8941162d28658a087018c02e83e899ff0ce47b241f98b4a07e467f8302a07f0a0438d46818d02222a81ec61f0c46073a81cc4b1122140de0db9031851e222a815c45d133f267c38650298092037c03b4705885e10441fb83990de21c12812c44b075d408e06180b90361408605c80b70cd2177a80fc36b065d40760708165013540561c58624a02713742024209850e0822805c1c50495402607e8134a003069c2934ffd995232927fdc4470716101a7fcc3ed0b291cee3fa87cd021a217239cc7390e7e043439d4ff78fb202143e04ff5902215f44074ff38ca619627f8c5c71fdb19043354fe18c62191a7efc3951fb314c42a34fd78726162c2a34fd59f8a18042ca4fd18c5e191a243c601090e152a7e7c5350a993f362bf852f0a8d3f2e042841e9f930ba408c83069f8b139c2674fc18b5a3efe29985949f7b169c04c82769f730ce41b14fb583d609ca7d9c1eb061131a663480689f5f12ec3254fab8c7a14cc30344958c8212527d4c2e1067e0c7a7d1c4131d553e8629786069f3f116428d4f998b0e19227cac5ab0ce13e4e1cb85469f230e5c2454f878b3a19627c1c1d913593e061f78f0a9eff0b4c2fd4f778552097a7acc6351eaf12c43254f49896e3d06319864a9e7712dc3254f378c6a331a799c1031c8d3c7e25f81c89e370b7417a4f0d8876171435786d49e0b14c42a44e47896e3382722c3ef0b29388608182f49b9b14c411d83ef0b3535a62388f1c9acf08ec1924ca3886e328a6b1c62b0cb1358627384d08df700d4034901f0df5357e25b8f169abb11ac2464d5b8b763dea18fc23b063d072e0e581cd0c49356603e84390da1355e1468179200535566aa85130a32391a6aaceed0a2e39126a9c0e304ce027a6a7c185065605326a6c0e91a9705fc0634d4981d206040634d4588960eca6a1c29304ca06fc1244d4182fe0a5c1b68350809b013403b4b7b8b16161c5bd4b738b0216142be8b729a7f11ac2684d3b8a62152a69ac613045534ce20984111b4934c615683609a5f03846d5476f8b261dba695cd3708bd2b1e0228ac69a530a740634d278372096411f4d25812609da691c43f0ab20e92690c5e70569347e0c18d2c9a07110c6814d1d830a0cac14e83509a370cac7ab4d198b2e345e1988233065d3456071809e9a2302640b54d0f88d212a42464d0d8a5e)))) (q (q (q (ReplayFast.packedGroup 6 0x192a655c4bb1e2d327e3288c728f0f41843c34c8d824612625facc051e16307a5f8c02b02a92c0e16e82f6817f00a405f4ae5831e0d8a56dc2a906cd02f682d80bc939718ec19c8660921718d432440bf817e1032472c38b08191d3632c86090cd502f605e874d04660fb484488e51faa08cc1f6890b193e32d45fa8ce917f1242e6618f8b1b1208cc1f68c9f196a2fd42cc859b0b5a14b47748bf091cb02f43a689cb12164224472823307da330458184d715b52396572823311ca0cc46464ae58466330456d8cab1601242e05e874d13962b944858bbb021a0d5a844c5f31987111c14f8cc29fab42dc2cd49cb817a1d3464f89ca9dd319042bc4c9f993e0944062840d1c2b0e2c2a64ceb993e0944648c2931921327e0e68c9e939708cc1f68e15139632cc5074cc384a200bc2064b67896e12e45b34c1d86722aea3a6ca330e99304e0c180f9029d2b66320856e9467194c47049cf89ca1472487c34719191d363af80bd04660fb47ef874d0f57273c3d5474d9466304c56c874d0f5a422448747ad8b0e0d543d6490f921e2fca609ca37146a3ba45114a3394662f6c6018923188e243e2358cea8f63111c2ed474d9896301426bc46b09ad1d2e3a6874b0f56304c60e87b1121e3f5465a891e921f33a448747b1821a1ec42cd84b70c02123260eccb518723f145fa474b8e962f6c56ccbdf15b22f723a5cc1d21c21d2c49389251986246a3a5c10d21c612dc6ae8c070e962fca871cc4b1f8a3012870cc491f8a300a3a6c74d146e28d45118a331432280c661c62f096e330a7efc6530cb23234304834f1fbe19aa86fcd5f11693f7e2238fdf081a00a469450dd8322058286dc52f0af6151a86cc92715ba2f7a491c923021a2f6a86bc2c90bed43468688bc89f8b11ac7e250d589e633fa37ac447059217e21e2c3c50de931e663c8c66a1a32fbc6138cab122d1eb6603846b0f594226086891a9c8f194c1a781ec995711ac6554e4381ba2b9a656c469195507b663c866e828f111c2fb40bd828e050c1ff8401028204f404c81ed04f602f41639046817b009c05e825083db06fc0f68cac9c3312c47a04e178b5e41723a6ccb50e991eb6493810d0f5937de2558844995b094405e8030995704346754b37821a391a472cb3711c9327e0df855295b33ba45e649cf8f621ee62568f408f6332d461d8ce9186d1eb66758c4a8f5304342464793821a3c6a3a6c599145216bc51241fb83f6154a0a3c267028d1d2e2c38fd084cf099c3a58ad90f0a19441f6823307fe43444738e19211237dc3a686588ea3131c291474d8c4e1d3465a87510f521e4c0868ac48f53330457c474d9c861d343c9810d1c2d1e4e6558c9f0cba32b23a6ccc116051d2e3a585271fbe05240d4474b8656194432c86090cde099c1ff823307da40043a5801d0f0a273c6fb86270f260184306860900c615e431387a90e9a1ec43dc87ad021a16d465649cf859a432a192c59b0c0633a419289cea1a716d47bd50d191ce149c0bd814d005600941289047192142261ff8671053e09442938027139b05ec063426787da08cc328865907fe099c4738e190c1219bc31389cb1399099e1ff865104660fb432c82670e963f7e049842a9f13074417c4c13996a304c6748c16983b30846088c1f183a3ba62c383549beb16146074df38a5a166a6b2c10d05f12f3e0f7855291c707bc2aa47ab996a2f4c6748bce8f5332d43d58ce90f511d4666088e28e9b1d3465a87508f271e5c65a87928e731ce46b24ca78b123f7a64bc19102b5324614f85f4991b19c4337864119292b760868d0e95b3008400f825101820532473c0b7016a0944015814c91c3189c32c478581e604aa3b3c191168506be0bd81ae8ebf0b242fd4147828e10aa220c2c704f5099e3138763196a1d9a0a3c3ff080201fc13380970126051c328823307da094c32c862704d61d2c3af844119822b62220c26b0466239c220810d19822382220ce1915ba030413e829f053604b40d78cad192232ac6538c9f192e3234220805902f203743c24add9c320944063802b038a05b40bd812b192232346558ca7193e325c02c828d01b610cc3c248e79c3237ca3afca15196a28623a5c2430292031a135c75f0e96332c3c6414784ce09ac03f8651028e37d42aa823307da239c70a4ac599822b846748adc91cf386411983ed0cb2239c304866f1f1217ec7748cc1196e2b127c4c903196e2c7a70cc29d1a9e061401280c691cf08cc1ba818f02f605340158251053e17dc70b815d11cd385e6608ada9c2b27fc65a8a029beb08cc1f6814b048a00c43cb8cb50aaa1e4a0a3c26b0aaa051a6b2cdf51c2a145c70c49cd939a28dc7e189c0828f01fc70b814691cf19643388cc111ce23ac2d784eb1ac93ba666088e719d223aa721ccc111c9385e11983ed1c2e332c66088e5196a238a70bc23307da090c0a480c71c2e332c65a874c9c2f332c3a84df7853e176a6f9d08906e9051e133865104660fb47c4802b004a052c0a38d2904a20a7c70b4d55894e37cc28985191aaa12246fb4df39be63ba428a8e429397166c3018531064a272a70bc5f70ce2385a7c4c2671f12353c2fb867104660fb470bd0d11c2e3c5c86989bd0b0e270a869cfd11e2e271a868c4b71c2d3e26133829f1a9e1964304866f1f11433e25a84b713d1385e51d8a3919d2) (ReplayFast.packedGroup 6 0x3fc40d9831d07da042c49dc20111da020c04289bd083a3c5c1c884a707c2278a476c9f318a627c2100c93918a624ea083c143020e43bc48488bd120606cc1f682391202080447f8e15080e111c4b9420187da240c11c890103663e942d58573040233d44768f51119d43be1c790eea1ef192c889835507a22d5a877c75f020e43bc4c08b8f010a280c5e681d921ee098a889c62f2223192c25383e0a1df0e3c083875f21dd443602880a2a1df0fb40d990ef221907760ee8fa4a21b0fb4884d0fb17a143be87791090c5e4434882d111010a10748828b538c96192425383d107c22d4a888cb8b03b2443e17982dd14e1443611c897d12fe3e942d58573221633d44ae510b8402251c7a8c2dd1ea144265c9898517a6441e042910583b2440e7d282630b56440615485f8a1df27ac50489ff0a623e942d585bb14023f5c80ac9df0bf215cc10d83e4820f050c3af8107202a43bc47c88af21fe0e3c48d50ff83b20e5c492854b0c0212b424550ef871e43ba87cc6311e7543be3af8143020e40542fe90f921dd293616e8a4ca1f30fb447dc8fb166e2472877c3ed21f622aa2fec1430bf9424e0ec86c68bfb12b42fe501583660fb4465889f118e405470a8407088e25cc11c88c4a02b0fb446388bb11862cde1cb8cb5083a096484c4107871e1d7c0838b371f6f04340d983ed12ea3edc04290a9083a0e445b883e1094e3da27dbd0ef174932461c4901492eb25d43b28996966f0fb41c790aa820f0e3c0834973a0be15cc10985f88c1b074482f4107820e1d7c3068973021a27548378ba892e70fb487d89988c1b0fb430683ed12e618bc3b089d5810a332a3b0c7ab0ec125ce08688e1010a10740b08397031e149c59b8c1691c341bc5d54761821a2cdc17c81d917311836306862f0ec21eae676864a8ec31d8459b89728ec3043459b82f521262752306d0fb1335041e083838f9c2a1eaa11cc5330b761652083c10707da042e87d8a268107020c65a4107992206cc3af831d07da43e47f98611065e0cc4083860d0c12020c08541dd8b5633d2085c9f911c23e942d5856e820f01ec51489f112721d84317823704720214331815d02be107420d866102e6036c0858107071e10d47db4083872e3e94145841d2132021404181b903ba349a87ec3ed21f719347d250f9996a16644f889390b5602146f9825ea1ef0aa42fd50ef92ea29e4581c1d91605435e22380c699231d7c3d38407005e324412550d1810a0982855c93d144627d47fec397010a10727f0c05101391e5616e87949fbf3d8c4fe4df3855217d26aac2a904e9349678d8aa499d726f44df8bcf8afa3f82562c10d05ea2756302848e921b0aa41b2464d8b5617ca2fec64b0bfa18bc3268f130916151448f48e193e227cc45fc5bb1f491ede50c87b39abe27023d6c3630b560cc433847ab880e1e9e22385f28f3337cc2a9479583a20bca3c2c2310eff324c13d41ed8ca60d1c0f6476b98a62cd23b4c4a70962148c5e24765872e11a42474753895a12a460a474f98760ce45564749821a33823a3c58b1fa11cde2348f9083c313ac28e41b38706110c2034097888e177a00ec097003a06cc061840d07162f3a0e0c1ef04e904ae855866e812f02f400e80bf012e149c7f9817b0c220cbc39b8746812f02f400e809707da06cc723812b04ce07040f08bb917822f1c5e48a830a6218bc39cc2dd0e6b11c430341e18e6a07847858a8106722efa39acb1709a62c8a0e0cbbb17ba2f1458f8bdf03822a22133c9fb13a626dc4fe8a071412070627383391ed904ae0d9817b003a030c206842b00fe00b4011812b1c8e0fb41338735038243443178cc68e6b35546658cb311a23c5c48642718b563e92133c01d036602f4133426b9e2e26e2133ce47012e0fb4215807f04ce275c50f8a1d1376282c317833921dd099e65988bf196e27520d9c01d0366053a0f0c1e104ce3d8c48484eb1ed9099e7f48be283c32c5c5918b2109ce3db20e0cccb122906ce01686f50819025e32982cd04ea09dc0a38271081a1844016832f030a053a00ec0bd0292052c1ff8401064a1d4c00e80970f1a078204bc0970efe1d243a78738812f0af4133809704ea070439a832e803b02f41ff8149064a1d4c3b2801d0f0a1ce403f81b304d51ce61648276836712a40d984c50e711d9605e83ff0292052c20081e08ea7149c7f98611065e1d1c05981a88e9f01fc65b474b895233923a3c2bd04ce1cd615285f8812f0af4018809704ed078615e827504ee025c0f08030864b0b342fd4267857a349406340bda0b61cd405e826707da189c3a5823319d63d1419287470e9e2b12192c3250ed51d1e66087468e9f01e46654735817a1d2c03c823307da1cd465a879519961d3a3a5c0790ed21d4c66587988e6b32d43b2426794661cd413380bd04660fb43a58fdf0f561da43d987990f4e1eb43db474b8e6a099c05f82430a4e1bd40bd8ffc8e6b28cc3af873504660fb47ef874a8e6f111c86b47358ca623840a58401048a02f411983ed0e6a00c404b842a8e6b1cd465a8736a1eb064443a50f39e2a0722878c6291fe5273e0c889cea1df13cc33150ed9e2e2a82875c0c306b143a60c887d0a1cf314c60c50cd97d2433461050e58b0e16245c050e18046323285bc4a7039142260d485269dd331f42924ce9991a03cc24c4cc38966)) (q (ReplayFast.packedGroup 6 0x30cc7fe89a6840342ac46341db820e020c0a181db040222942cf859d07da23ec7f8859f07da22ac59b88f718b62332455cff10b3a050c88a48a58b4222940a188b0914b22947f885a118a6050c45648a58b3a16840a188aa8403167c7f8859d0b420fb410088a513ee2cdc51348a5914a2cdc47648a58286230a100c201127d07762cf90590b4219c409584470b9e42cc06341db820e020c2cf81b30b3a16841f681db021a07744ea906f13e5227e16e8a7c83bb043478d87d883b73fc42cf859d0b42076c0ee8b3711da27da3b9c3470255077618e893b144d076e2d0893f0b4216747f882008107041c2cf859d0b420fb40a1808303b6246c46388af21fe23e20edc59f0b3a16840ed90ab021a41bc086897483b72e945118997010a04340b0818f1a1e345a041c3ed03b6077459b81070b3a050c3b9808311aa1f1e16e873b05e91dce0ee808313aa076a3b0c6a90df90776083814303ba167c3e341dd8106076c083859f0b3a07746b28ba90c5e1d820eec59f0b3a043447041db8106041c2d0814303ba1dcc44f88b3063a0fb4043c3971f4a32d42df9099083a10640ed8d2701a2021a44fc1dd0ee6070c0414773820e16842cf8143010622940868f1b1289077608385a10286020c2ce88ab195a26620e1c3971589020e083859f028606cc2ce83ed0106070c0ee8b370ee51e6e1f687979f4a16ac3cac2d30bf11dce2cf8f3713ed07764f88a2911860214513863b083a0e4488889e28387020c083859f0b3a0fb44da8b371379020e0a181070b420fb418e859d0b3e227c49c80831261042e275865e820f041c1ff81c30bfa173c085879b02921e5c0ee87950aa907763b981dc8f2f041c0e18149021617f42e783ff12121e5c0ee49098bfa16ac7f883ed11e923f630b866e91eb3e947df8bca8f3b314c4bf479b8216070c2fe85ab1fe20fb45018fbf1401042e519810a8ebb3c6c55d410b8386050c3af810b0eba231c3c8c8af1236424c46c475d8bfa16ac0a183ed1fe23e943a6cfbf1231042e0e181070ebe042c1f68f510bfa16ac7d281ec8bfb194c3a641ed821a32b467a410b9fe2042c51181ed145507760ee80c683db314c51a41dd85aa17ea085c1ed1fe20fb40ee8523094e3fc41f6810b1e2e33aa0eec1dd13ba275c4ec89db096e2f3a0eed0cb0be60aa42d583671f4a064450a41c3820e052c3af85fd03ba1d740e1814311ea242448382ab11fa1da667885228ec71b1c467475d83ba17f41f68143120643ec47f47558b5617e20eec1dd020e15540ab85fb1f3610aa377c2f30c060b6c2cd8595046616ac19784ef8bf20d961988f6a855718bc7d741dd8bfa077429184a707da44a41b28ce5221108de4be88bf12fd07761f6875f020e17f4894823705560ffc1f681dd0eaa13bc3778bdc89df0fb427787688eab1d5488f8b1e8eab0ffc1f68ce50ddf2f443ce8763164116f6169837089df13bc0ec8fa50b56448c2fc44efa23e2c6a0eec97d130207744ae42ab87da1d7c08385fd225208dc1ff875d140627fc3b189d2846f243411b82ab0ed22f72155c2370b7a129c0ab875505562f440ec8f051a760f448928b5a855718bc32482ab09620cee5e0858b16a10aae3178649047217841db879b06c60d9c19d833d05520aac2fc85ab1f4a41743c88bc10b1e13bc37790028f37064442d45bd930612c44bd4237881e178411b451f95b617e211bc23706cb33945ee4237a2561d546728bd10f362f1c0ec8cb51f4a064428e8f051a7608dc2de851f09e219741e68ae705560d92895cce51305243650189ff13fa281c0c88fa5096216ac28e865d121a17e2894cbdf21f62f4a816d02d0bf540d62f990350bf5070e32981430385449e07485fa8bfb28cc2fe41c3885615346a8862107ca018c0e15125885635441f5464d89be18920e1c627085615342aa861f0c2a01440e145fd8bfa193489281431249449687e91248ec73e942d58762a24b050c48e512388560aa4890c07f04c52656552909313293fa619c8fe8a23f0b4c86548c185aa031a2fec8c10c9a17f2460c64d1182148c25390df9e2e050c45a48c18286437c4604d5f938e357c50f511d818e445e16a85f88f6f038c2fc464d820e1d7c32687b71ea304347a891171acb07646b251179e3625427a8cf1b1551345e2938c108f6f041c32683ed0f6e3d42247c2f905ea18142ff848f0a8a19223dbc107195a19363268a3513823c5c67687b69717063c1b3464da1fa19324b9c29f065d1d8e0a482c30bed19361f6864d07fe28a43b189bd13b218ec7f9861102920b0c2fa85ab0b32345c330464da1f628a44de864d1395114616a8450820f1d7c0a1838f12e6041c45388cf11fe424c45e41078ebe041c1c78973222e2e2c88dc98122332a248498bcc971707b41f68b8b21f62c6a5c5c1b307da2e2c6f9cbd1151a424c4c14b8b9fe22d4c7d285ab0ce20cc46f9836096a72e2c4be8bcb150a021431e8b530839445e083838f12e63fc47dbc9ff140226dc5038c5b8c7a0b8a4b9c75f020e050c7f889731f6e445c47c88af1242246c1cb81d918b5445e1f681431fe2445c87d891ca22f43ec88ac91911aa14cc31e82dd210e192c877c48505e93ede0a183ed118e43ec4614973820e1d7c4b98fb70ebe041c4b983ed195a3d4687d810d19eb3c6c55649f39e3629d24b9c3ed2156) (ReplayFast.packedGroup 6 0x149a453c477143e21b667881c8909b11dc43647698f4e1da4426886d8e9a325a426c9d10ec624b23d3c76b21c2101a3b5c0b921111da649b89ef0ec702143a9c15f0e9b040c24c473593e2021449c451d8b4243c400e42018322325c0818497094e1474275889c820f309c11c8c1a817b040c043c4a7092d020e23b8053093100760418107003a021c5e680bd14062f74041820117be3fc43b14201930207646c4862f05e6180c87b854a817b02f4041840b04021bbe2ce8e1484030074043820113024464501436586720d82094c3391ab5021e043911f010e020c20484470f29021e00e808702520d94590801d14a20b747f88b1d0a66020c31a8735162d0d960418107025200740418ff106ca0fb437785ab11e91bbe2cf87a70ea50d9620484470ce20cc42238271a2020d82094c083020e04a2133c4b1178504a6041801d04ce04a45918b2104e236241f68409088e22fc58e8b0b0a6217e42b98fd704360f94584412984ce020c00e812904e22f8c6c483ed0812102c06280c3088e0e2c65a8fa5046616ec47d8bd686770d641974129810600740438267025209c62cf90fc825314c46c483ed0812111c138823902522e348898fd716a909c60948c5317b1099e133801d17a61da45e84267803a020c13383ed04e22ef47858bc684e321641f68d8904e23e942d58f0b179233941aa84a706760af62fc857304360fa2138cc5317b207b45e14267803a2f4c5e88bc103db18bc7ab414785522e2a094c5f30dde15cc2d081d922162612043c01d0106281c0438147003a26dc7f88c5b1401021e00e8083028e020c09480870b3e149c15e80bd114d021e00e8a09010627ec6c4840913d60314061844709e6021a094c01d140e020c0948ff11402314c0a3c10713fd04a600e808304cd02f62d088f6810f28244e989b706b20ce47668ea3072642ec1f289de803b020c0838087010604a42cf801d1202021c05e81ed1fe2051c59f8b2d21f22cd20a3c083010e04a400e80bf0b3e051c20687530b9e2134011842b1fc6026a0a3c447028e0d943384129817a021c0f68ff1010610242238671066204a42938ae504e1135e78b81d912a109c659f876b165d04a60438ff1017a020c2048c670c5a0fb4094827119663012138c6490afa3cec60c40bd8106041c05e41ed81060d1c26b8671003a09c205ec08303da021c05e859f003a2402178c59f0be502f604181ed010e10241008c670c5a0fb429184a7017a192c178420181061bd20f6c20103d909c622384088403020c083c59d020d07b61388083010e080415e8ff1017e0fb43a985ab0b9e21347d281ed0e9921362cf8e471ee2031a3a9c59f017e19c41a6834f018e3f942fb44d7868e19c409584470b9e23b420642718106135c1f68271010e08042cf85fc857b167c3d3401d8b3e020c05f8653003a391c63c82bc89af0fb450a8f0b14190806043808307da1024633862d040216840948cc705e332cc48641298ea602f6659864b17ed021e04183ed010e32cc436408789ae020c17885a10b3a167c0948409017a102c01680c307da23fc18e814f02ae021c59b8cb31099021e659808691ff020c17885a10b3a167c09480bd0a46129c1f68cb319ca2fda26bc3ed01060bc42d0859f0b3a32cc47f40bd8a46129c1f689310a46129c49a84d708d624ec0ec8f13017924ee7c88978926b32cc5fc493193f228a45098919872e420a094c08305e2167c2058409088e008c01680c30172430c3ca814f036204a40b5490d972a2cdc4c44087810e25c247dc359065e18642b744d793162cdc5cb42f185e2135c44b87691129135e178808311f6041c1f6890d09ae30143a58be8921b30d451b89a91896243461042f191f60bc404189018a4e1e9c453c40d194a008c80e42f18106041c178448f8c62192a242c5bb0c6e197a178c8fb01060fb4480891919660fb41788989114e07643638a9885e318bc4988531091e3394242860709120bc469d49318e962f9248cccb314161d2c508490187da24046598bef181a2fe44c5890d896e24260ec8f129203357c51d48ff941a27b459b8934817b30ec4d78b37176d007600e80bd1f7923ee04188f70deb1bd420448f7803a02f41648fbc91db00bc12548e187da3c2a467cced091922b6125832e914f30547e28bf6914b0764782479d894e0fa2100c0830401025e816809684031e9c20441db8c3218842b741079c2a1e9c206408387da041c2d0859d0b3e06cc04181db1fe2050c3b1820111fe24044678c5b120d1d8e5e68bd51512316c5ee42019fe23edc6f98ff116a63e942d5866b0c5a44143ce41db8106041c2cf85a10286076c1008b8f120626040428f2b02bd08060ed81070286020c100859d11fe168445381d90ec51f1e2518dae840308040ed81070286020c2ce83ed046e1f1c0ec88ad03b2167c88747c78b42260a11bc7c7150908060ed8083020e167c2ce85a107da229411b81d9040222b60429102840306cc1f68201172508de2d0859d0b3e22940d983ed130a3e9411b85ab0ae6442c3ca895c914b06cc1f68bd312fa0806317910483b7041c2d0859f0286020c49989eb117a2824042859d13fe280c2cf89eb03660fb47d285ab0b76107450083932029020e083859f0b3a16841f680831fe2050c0ed8201114a246c49288ab98a62482452ccad1762))) (q (q (ReplayFast.packedGroup 6 0x8040a1874707da36242fe87a70812102c223838b15b217fc5fa8f4913022c7c5c78bd5055a11642c085ee8f4f17f41f68bf50b461e9c25b88e10c9618c47e78bfa8f4f0fb47858bba8bff2f6c62384b70c9617fc31882f3187a1e460e887638a6a15422fec3ed178a32cc5f44201828602f43e8820107da438c5ee42018fa212c41f68ce51e16301a05ec0bd040217f43b1801d08ee050c3c847a383220d9a3c8c7470932040c3c88c9710611d8e05e82010bfa00743a3814308ee072425387630f46227c6238b3f1762116481547a3913e24923b1c4770932050c0a585a30856013c64645fd912e26440a1891308ee126408185fd173a02140af45fd88ee12643d1814b0802168c3d385fd0061080605e84770932040c10087e711062c0c4094201803a02f40a18477040205240a581c90ffe06cc85a8763176631244d4892708b2021409a8deb1b72128c6f2476391261d8c25388f908b21eb23ffc0bd02861ffc23b85a30932040c4768924840311dc4ae85a304011ffe05e8477113d1e9e2d188ba817b02f43d347d187da43323d3c3ed17e9042e31b85b502151e6e2d18d068ee71dcc2c3858d16e11dce618858b16fd02f670c80bc8e8f243c3b946f5930e2fcc8498a948ddf153428fc4990b460e2c20680f3018623fc0a740bd817a225a1c7c163029d07762d1854c817b23742d190f0803b007405e87ff03ba02fc05e8a1907da3c2c50741dd8f36077405e86f483bb02f43cd840b017e1bbc49d879b117202f600e8629071e05240a180bf0a3e3fcc2ce81dd214a341425380bd146a288c51b874713cd02f63e88d05094e1e5c05e88948a3f00741c784770292052c0a1851f0f4d1d8e42a87630fcd231e36388d8912f30443b4c99103b21b1c550438f803a11dc0a180bf0c521e6c1c78ff30b421da446389f50ec624f23b4c4770c523fcc2d0814312ba1da45d889250ec6269a3b4c1490c523fcc0ee859d0b42050c3b48927123622bc31781d90c96129c8538cf88ed305243148ff303ba12c405ec6291fe6168423b80bd19ca1d8c4d440bd88ee2ecc05e8a78871f00740a180bf0f3618a444b838f0ed222ae2d08ff28ed322ac5d88925167e1da460f48ab9fe225444b188ab1235258e4b1810319f242f42538cbb18cd225e05f801d112a11dc85b8ce5112d1da63b489a692c7325c0af8b11010a258a4aecb9d12261d8c4c84951a1ce304249dcc33134e24e68498aba926b177c2fc42018aaa020c67440bf803a080405f87ff8a4e1e5c205802d00460e246468163093102fe05f82010f361ffc50889f71f0228723ffc201017e0074314865307da19642d0859d0ffe26547858900926307643a6490d95322c9c19c8c0c92032a64849898891ef08e461648f581c6026a3ffcbf71e16305205fc201003a1e6c20487ff18ce18b42058023005e02fc47b47ff91ea08043cd840b004600bc05f801d21e6129c67287fe91ff10ac0b3849891f7102c1c48023005a323247bccd121e523d6100879b117123762058389113d231631788bf9a0e23da45cc40b0712007444fc1c90932129c08188be90db3544215479b803a1e5e314876b8b3e3fca3a9c42b1aa20f9239ac0c30ed5080600e862908ee050c7f985a10b3e080439a88c913ee1d8c49f47358402007423b86291fe616742d081430e6a22c448e81d90e9a0b7446e47358402007439a86291fe616843f44735803a08043148ff30b3e1cd41f681d9220e11dc44f874d8e9a0bda39ac6291fe616744434201803a052410086291fe607742cf81b30b3a41640a183ed0f361cd44658239118a21b44618d050ea622e239ac79b04020fb400e84770c523fcc2d0859d0b3e1e5c39a4753894e1d1a39ac7350ea51e6e100801d11ea1e6a436c795088e172c7b980c68f3711dc436879a91ef33440e4479b829218a47f981dd0b3a050c3cd891e91eb080400e88f50c523fcc2cf859d0b4211dc1f680bd0f2e25343b18a74817b18bc78d80bd0c9523d623b81490c523fcc0ee859f0b3a16843cd8bab0ec6266a0eec34703b922ee29c81e50aa5080645d820091db057c03f842a917f3bdc32548bb803a167464f48a7962a02144b3438f8b3a0e3a426c53903ce154a100c01d028611dc42682008fd719dc2b947ad89d6146a28ec4770bed08060a1851d0fa6147441a801d08ee050c0a581490f4e1fac28e83ed10fa11dc10081910f5a3e923f5c51d110d147e2cf851f0a4d1da60428cb68bef1d3417c451fa24e06a228ec51d003a11dc0a1884c8a3b00740a1851d0bee11dc0a4814b0f4e147c3b487eb094e34123f5cc5319ca3c4c0ec90071fe222ca3b4d03919ca192c789891f0c623fc4803451f8a3a17dc1f6801d08ee050c0a581490f4e147c3b48fa50b56072425387eb197619aa3f5c4a70f3b339441b4769961e1d8c4b0451f803a0fb43b48fa50b56147c68284a71e263c5c0ec894a8a3f064428f476988ee1da45cc876313191da623b8f63032232dc64b833106ce040c24b90bd094e111c6728f130ce2096c4cd45f7803a11dc0a185f7118621340a183ed0f3a23147d285ab0a6222ec3b48fd711711e7662d88b48ed306cc2b985f904361e7486f45f78a3a00740a184770292052c3b485f70fd521362cf8ce9093217f6027842a8bef167c0a4814307da21343fa8fa50b5617f445385f719a6) (ReplayFast.packedGroup 6 0x3c5c4d9410f9e2e26d2083c081017a25fc78b89b68103080405e8081021e041c0f682ab16c22e541c88f4e855702f4155897908d6420c1c88f1d17010aae2358bb114fa0b747d587d1175d07b625b81ed05563c5c25b8a650722337c24542ab83da11ac25b90831e2e0e4478e8a6c83db12dc78b894514c23dbc53b864120ea29ec22d858d1e22146c0f68a4e820f0aac5cf8b6b13022fb460f898507223c8c08384e31fe10aae15584b916ce2d2c4ea8b5e83db138c377410f817a043c04081ed151a2ef45ad8bdd13062e4416e845507de106c17982591fa907b60f68419150232ac5a74419883212ec5318b5705ba0fbc17981d10aaa15442ce853516b23f044c344199e2e298c4a384551ede146c54384e30c8241d43778a8b14a20ab42f741ed94e232ac5a4410f97122f1c5418b5117722f1431a83ef0c96180c3244081817a07b430688c513522d8454c8c050f3e1e844c48b95181a12d41c8845505ba122c248841f0a361064300846d08de043c040843909e20bcc0e982590cf2165c2df9002918b12dc78b88c519ca2a6a462c4b71e2e420c462839114de26e453648c594fe29847e884e7079a146a306c0bd03da276c4c882ab09722d9c4be8b4b16be0fbc46282dd04722da41798b650b3a1832155cf1714e6299c3918a9083db277c0f68bbf169e0aac5de41ed83da278425d89bd16b907b65ee8b9103da2f8a4f0c9e11e2e2a240f68a8e93c326f45c949df97122f1c5418bc916a22ee45e283ef0c6a192c1aa860387a2180a4edcb9f13022fb478e8c1e935326a46598bb707de312a4eac46b1e3926f667284bb16922d3c0f68b5693730fbc7e2499196da2fbc4c884b9210526a62358d60932f07d42aa499197420e445b6498b8a7214dc48d498796aa12ec5e14985954a306c4c09053183d0c5616e8635062926065f6846b178d25fe4bf89e9143a12d4503497f92fe433c25d89de92ff278425c89fc92fb2a0c25c8a66804f009c0e78247018d25e64bc84a9096221924bcc97d095a25e24becbc709662d424bcc4ab16d525d680c885892bb27047c089b88853045c24c40bd817a0b9408f81f3060d02f60a18429017a25e44ae8f4112e925e63f987fc92eb28d45088f8113ed25c629989638b5a165a4aecf41143925462ba856f041e176a49ec4eb09ca284a49dc3a90ae51fce25887f292470dcc10f837492434064438491b827e00c2489c4b3107d041e0838bec921f243c76a85191c81243e28a85131c791eb671f8ed30a2e3b623cdc2eb05da00c205ec1430f36080405e849902061eb417a489f868e0dca3d6c60505ba227c47c479b8f36187c23380bd121e1eb447c490f9c3202f2481c021013d23e654c8a7d157607762728f22817b050c0ee80bd0932040c10088f891fb0a4c12548f989c63c6c5508a910d6a29ca05ec1dd017a23e41a3890283bb077447e84990206349247ec0bd11fa02f430b86ef1207187c19886530fce1eb4551894b1a6229520eec14303b923fe14f866c91f3185c0c388ed8a0e113433648dd865e3d6c31241dd8852237424d810310f23c6c0ee48dd8852129c8768f1703b91bbe1a3866e83bb2a440ee8a728853168c3cd84990dde059c21446ef8b461bba3f3c6271f0d02f60a180bc89a716bc31d865e83db0fbc269410798462e7c5b583ef0e4902f60f681071c3202f44398bb71f02312a05ec0bd1ea5147e29985bb1a323dea0f6c51f03da041c46e87e7180a16bc470c4eb213d1f9e60184eb090a1f9a28fc10709ce147c26848dd8c4e194c7c341ed83da041a45fc4a70935147e23386050a3d21563198cc2820f041c6108bef017a11c445f8f1d1741077644f84671e39041e434885503ba041c61188c78b5e13cc84f48c58b5e0fbc2ca86011e3922fe2d1842902ce22e62d19076915f12641238f1490ab2fa4317c4f30a1711c426841dd99ca227c253861f093615440818f88820f041c2ce88c517d9041e05e8f530a16041c1f78b9f0c5e167445f41078b3a077455286c70c1a041a3ffc5750ae21bd622583ac8c070f5c20c41dd8b3a0772285c59d183e0776683889e817b142c177801d017a1bd40a183ed03ba3c2c6068f59153507761f6823909a61f9c2d781dd0b2a102c29686030712126408185ff05ed1f9e54b8bfd0fa30b743a4c5350bfe0bca28fce21093107760ee861f0a3d1bd60a186270ca61bd432c82dd0b460bd420581030712126237ac6270ca619642d1840b0712227c552410b8b463f3a05ec6f5021602f488d87490fa22b7445747d1817a042c37a911b0e921f440ec8add118d1f4656e891a8e9326444898d6518211bd6085889702860fb478586f48bfb187c2b845ef8b1a17ba100c6270b463fca085c0bd003a0fb4100810b0bfa1d243f38add0bfa1d241f687e7124a12dc7958ce08ebb021486e47498e8e1f443a48925021a1d723a4c4b70e92168c32586311f9e24823e8cbdb1302240c58f87a3855a1e8a3d6c6c70bff07442a8410b840202f400e83ed0bfe042c3f387d10f5a26a449387a717651eb656e88f908b212a43d647d18fa21f9e5ed8981171e240c3d3c459010a106a085c5ff040202f486c85ff003a02f410087a70b461f447e78d0f021a042c49047d19246343a3d3c5a317b62f7c7e7810b17a917fe10080bd0bfb2f14489810d1e362a82100c0bd003a)) (q (ReplayFast.packedGroup 6 0x336433540298286103c01487690c121e94238862d09aa269c4a98531210d13560a1840f0c121e94040813b09a2135427183ed0eda180484987788edb0d34197829f0ce11da60a18081027e23fc01489e90fd211c404081d909a2135427183ed0cde19ac1a685ab0ed2195c2938165084d1da609d876b0c021ed43c188c50f7500a63b480290f5e1db247fc1a5068e1bbc1ba813b065e19b427e8f5505263d6c125802f037e009c240840d0122225c32b84268f5f1824320876b146a24fc517877514711db63b480290102281c3b68471027632cc26883ed09c618041a6866e8eb319ac29385d1033900a60408029034a0d1c18c8372805318ac3b580290c8211c447f87b50eb21eec3ba87ae91ff04ec32080810c561dac47f8983134e26ac4d085ad19660fb4300834d065e08cc3d048ff81021904315876b12420cbc11988ff188e13442718f950f4123fe47f82ad06ce13440c784e30a4d2486320862b0ed60cc43338ccf06c623fc5a14029810218ac3b58143027e00a444b833112421e0c3ac906d06c12486040862b027e050c0148897069a26fc329862502761dac498891b113224843f4493187161802490c6530c4a072c29e832f066234c447fcb3f0eea2ce23b4c1431422103c0a18081027e18ac3d2876900520d1c44bc0bd0cd91e963208c05138226245ff87758af616b44ea4769828618ac2078b27180a27045de8989055a11a41b3848d031e040c4f0830703a23c12014c13b0c2e120401483890c021ce61a688ff065d18062128165017f024429384fd018d020605f8081130d135e6728a2889770b743d28f168103386405f808113cd02fe25d80bf05ca135c3b48a1889af02fc3118921216e135c49084bb017e0b6c31189310fc1135e05f82e5097626e430044bb8e7212ec2588894897702fc39c84bb0eea0b6c26b82f28eeb12ec39c8775134d12ee39c80bf05ca12ec51a47a5894e388424b47399c32180630085310f4a254c31f81430e7226223d2c6010eeb248405f82db0c4624c2300c0bf05ca1ff205fc7a50c0202fc0408896817f18043f089950f4a02fc490877519c902fe30087e1132a050c3d282ef0c0225fc4be8505130a18cc7cc80bf184925f63d2899512420bbc30086290c661924849857d0b0e2a7c4be84711fe21dac2718f2314e525fe3d2860112fd26f629d908e932b18044ca87a49353167c21144198a7a106242dc4ad10b51e964d487a512421fcc253878c93533d043d2c601143a1804490811f060e1e944ff4775894e076417c8103093502fe2cf80bf0845180670c86008e9b07642fb46018e9a1dd43fe84cd0c0211c44d446018c0226f23a6c9210eea050c4c48c051422076454c85310e991dd64909019140212c408f830702863c5c3ba89fe9403047c183874313ff07c44fdc1e313f33c5424c49f583c607c401849f382c60c124f8c359054a0a842b949ed8b3e10aa4f4c14310e1279e0a1901917ed278e7ee845c927324e451a49e1891a122c0818545224205aa4efc9f7212629f24edc1670849275678285ed04aa1e824e0cc090ed62e524dfc11b03e20c1a4dec9a90a62406460249b99e2e26ea4d4c95d135126ce2e385f2924326cc3dc892110f926ce490885a92eb1cdc5ca492192ea050c3dc89209353406454c4993906a22644c8cd310fd125d60a18974931716a432c497d92fa264a4c3c08110e923164628fa4930b2fbc6b48ba0930313cc269497fa1262a424becaa32126286a4bdc4490ae51d3616e895d08ce1d324aec2dd207521ce2728872928b138c33148f987de32d246ec4a90e6d23161f682ad04c601fc21248a586722aa242cd02904551ece2c488a48f4314c42cb479f888a141a3c0c0630f011e3e0ec82f28f1b047c24d474983b2426239fc5fb04420f9233ccc6b061d08061c88ee71dca104c6ef40bd8ca62372040c1430402020439f82e503fa02f43a4878d0cf11d263dc87488e7f1e3c17281fd03e602f42a8873f13151e3e3a482e503e63ccc183478b889a141a3a4c871112a1d2405e88648e93275442b4723866208cc8624679931617fa306c3ef10ad180e22284088bff07cc2a841fd823607f418345bf8b5e272a28dc3ef1f8111d62d6846b855a17b20eec0b90a1902060a18080821f111420340818102043c50880bd0f7227ea087c0bd0102043c503820113ee287423581dd1469043e100808108ea02f428d85bf021e12dc78b895c8bdf3c5c4df410f896e043a2dfcf8113d5146e05e87b3140512ee78b89c088eb02f43dc89fc820f17342f9408184020204083446fa1de3eaa083c0bd020e30145de8a9908d20b747d587d117fd10661068574820f041c20c846f08d611d425d8fab1e3a1d245d744bb88d623e223ac2dd1e3a29f2237c0bd13b51066083846b15760b7436385ff0a5a14d4303863d187d041e05e8bc717ba3e045c840818102041c7a4841888db06fc47e4419817a2162083c0bd0f722ee2040c20101021ee408342ab8b3a417a0f6c5ab03af138c82e4107817a041c0eb8f8103d909ae2ce855483db3d6454441d7820e02f47ac8a70820f02f41db85410f1e1e2c4bd8bc517120fbc54182dd05e6075c0e98f1d0c0211cc23a859b0ce60964376839d083902061008081017a25fc08389f713d2281c3918a10820f020410080bd12fe041c135810f0e46) (q (ReplayFast.packedGroup 6 0x27fe1a58349018d27ee0d3837493ef13e429349e98182030c2ed49e78582172c2fc49e18b3a3dfa4efc0df013d277629b854c93ab069467149c5894e14aa396c59d0e5927062b4862490030cd440049bf82f60552415c82b168d26e629c8994934f08ec12e460b9f3a182a4cac59d0aa526265f88248930f261c7418dcf04b2395a4c3c98704aa096c6e449879b82095c72949859dda1974778498180822ca24bfc1bf049d25f6172830492eb06140aa493984763302490c40b0a6e154a48dc29d04a109062c98240923313cc2758bec8c6f198c7b286368f4b02d43d24913854a177a415cb0706662b0a3d9c7b31055240678b8a6e91fb12c448940fd81fa1892472c3c107b635d2463c5530c4214dc29c8307115f0454018486985ce0ba40184861816e02e42ef482b95a20cfc52e4827823e0c222fbc5f7106918de31b8ab48f770ccc41347b789d613cc43447b386720cd452540f581ea03dc312478f85be0b7452144b5866a434a22ac455072212d477347878686315a2fbc4ad1055109e6fb886087c700a4253808107c6167c2958523028605942138ca507fa3cd21f1c02907c60204253850a87c70f8c2fb80288edb12b43ef45f7895a18cc7cc8862896712b4259883a87c700a425380810a46138c0a183e28a1734142fb44ab8c4607221f1c50b10e1025643284ab109100a67a08095010200a41f1876d034a14ac04084bf112a21243f481d91a760e4c42b476d8eda0b6c71086008edb02043db84bf0f0e050c3b68895097e18a43b587b30fd218a43b5878e8f6730244c487b316c10f8e1f187fc8f6f3d7c040476d834a0d1c09d852706ea0cbc27e82d1208d02567a080948eb315f42c38a2c8d07063c29545f78392126c23c852b0a4605a4054cf350849025601486830052025431185f7093102561f1802901020c6c68f86290eb21dac04a84bf0bee04ec0a187fd0f6e1eec3b6832f1eaa22bc0b58919124240a401088fd015122be1f18095010200a425f87590c521dac2fb81430ffa1edc3dd876d065e0c6c3c381a302ca22bc01090be915f055c03b89f9037e36f472f8e5b18be35ba3b6c14302760c6c44b832b06b2031414b82a5054210243b6804d045d17de1f18029012a124c0a185f70ff91d661f1875902860f8c04a88af12021e3c4d789ab1302254a3c7c78f05ba2b0c4638abe915f27744e28a1121aa28ea44bc0b7016a0d622fbc5f70f6f07644c4862f135d1d6649c89a68e53185c0e4409580520254341c0810a56058c24d44d58a4614ac27e819c812b194c04080290c5219641f184bf0f0e0c6c04a876b0d06186417581430ed2135424a866f0cda08445a284fd0a4217c4204872902d640a486082268e531884311811d071a1e6a341c0290c52020404a83e3063612fc3c386530cb213541978cdb0d0614840b5902909321ca40df90c08e53185c33685f104611a0e0a1862901021dac09d8cdb09fa102425f8495168a0cbc7aa85e11a3e196c2888157023a124c0b18167112e1854332838d123606fc01380c905aa1d6434187290f6e22bc20a8fa2915f25dc0ec89f68f6f01f46db8dc31baa3744650805702ea157c78647299d2238ec73e8ddb0e523a9a341c07d1c36393472a8dbd1cb2397c72d805702ea0a0420a842f0d051d6672e8dd71d1a3a747398e370e530d7c39444d5827600a40408095097e1e1c1a6875909aa149c0b584fd0e621edc063476d9c9e39842c98e5c89ab135430b84988eb3020425f878702760d340b1852709fa1cc488e40958052194c31486590b52025430c8601065219b42d588951f4a0fb44ed46018c46126205fc4471a8d02563298081005218a432c85a907c60c6c25f8787027602fc1978f550c02149c27e875902d6025404888af018d1d661978f550286194c31486590b5204740b38425081a00bc12581ff052608a2300c1a30a421db416c893e817f194c04086290cb216a425f834d0c0202fc0d1852105b224fc3ac823111ca175a3acc521097e3cfc24c80210c2e1d64108493f845e013411446018102194c31486590b520d3424986010cce058c29348e58c821d6205fc34d027602fc0b540a99ade386c7268e551cb202a47174601810204ec0a186530c4a058c3008527088a2392498c57f188124860b58051123305ac04f87a50a4d1dc623c849887c7246401482e5023e0c1c1828081137e088c4fd80630ee212fc1f14771a0c23c5c3b849198052047c24d82e5023e0c1c04084bf137e1e1c4fd48ff8632338a460cff10b8e125427e85f9069a2302014cf41005123164fa83028f070e5c3c1402980520b9416d8143118a0bcc0ec87e8918b284451a89c508e214c481d44d58a4213523dac8650e6e215a014c0290f691eee625862f18091ed644e862f13d11ebe1f68cb48f4b02e42874789867234c23c1c39516991de61c98d3a8ed30d342e7866c85df13f433840298052050c32982ef0c1219642d4876908e21de43d7878312321e24246810313be02041828307043e17e43328cd88ed318243d2873717790bbe014876905de1de64c1891912ed0bbe3b4802908e21ebc298877905de1ed448c89de8f6b11c44ae8a8c8f5f2f747c88bb08ef31da401484710102194c3d7891913ee1e2431586590ef216a23d7c4710f073c745c8477989a2138c26a47698052050c4ba8bbc89ab) (ReplayFast.packedGroup 6 0x14440cc40fd826a03ec07e4bd98e2a2f625fecdab007236c41ed8bdf0aae0744342868d1f8e1aa45fe8d9b0ad636cc6d883db0bc62da42c74bfd83720a1c44546d986d21cc211fc27f04aa0abc36c823e97f710cc69c4bf580de35aa5f9cda1042a36625f8c05d01ce031a5f7c07b0512400a2c8c0a7015e10c42178433086a369c6d48daf1b662a8c50085911b3d1c7e02e80e5030214846d28bef1b4e36ac1be8431077236c43b0844d018e09f414f82a31b3a1c7c6cd4bef87be13225f6c16d02de34b46ca4be98aba36c25f2c17717b12f8e21a8db297bf035c03447619b4a0df46d980090bc6367c110876097b712845eccd1f1b292f566cf8bd3844a36825e6c0dd0bd2118a5e4c0091b612f1e14f8447192a101c01782511156092a5e2c25505611d862ac8da516d20eec69187610b1d0e262228388978701ec8384bc19a3a367221fc0dd051e0f0c21f4bbf89ba36223bdc55b201a1b4c3648bbf0b261dec6d44bbf98022bce21a8daa836b17942ad81b500f600446ce8af306560a74129824c836b0a0402c871b1f1a06d40dd82531a3636725ddc2231b411dee6d580091b4e36245dd877b1b452eee0bc84dd1b5d2c1e35787108ef713746d781771fde3652370c003002231a22c8c55703021124031856b1b3636c414086e1018e36ac0728d6b07b61d5c6d485910ced1d5e03e842f00d516466d880e51ad615ac6cd8557030231c4637877b1b4616446ca83111b4a2c1c3ab8c988ef703942248669046a0faa370cdb10ad6366c1408557053e174c6ce807b0376403438d86d30d821b84393cdab0dcf10bc33b8da88dc3060422483b70a1a14446d585e9085e11946d486dd881e06ca2c8c135201203ec63a44ed8ef6365219ec1351b29043e32d850c8013043c519855907820a142f380dd0862016c00483a50dfa3ffc35486af0e1a163c2c88c830b8a118c65e9003067a13c47b640098026179c14280dd0ab20f04218805b00121c34393900308c617142768639067a198a004c0190012179c14280dd021e0ac41298559078226746898069111635ac6cd82171b3209547aa8d9c821f15641e082850bce037421886e10dba1b9c7ff86cf0d82348c2e286b108c60dec1c084eb081e36a40878dae9767367c14280dd078610fc6cd8bb3177308546d04bb39b3e36c42ac83c30bce10c406e8d99007201a4346868f0d521b042c88e1908c52d762188daa959701cc1f54a5985c20c7a523c5a105922d72522caaf16660ccc57c4837906e295c19f8aca906f0ce419a8a449057296419c8335148d1eee3ef87bb106d20662eb82308fbf200440c47d78f6620aa0c9c0d303251ef63ef87bd021a1f5a5d7cbaf1c2610546d54baf882e10446d4499f81ae267c5444b7d96fa30b21dfc4310a320efc23146fb81961bea5d2c4111512164c385870307f12a262088a8897433f7422f4b23830a0cba400c80110052b8607f814c951f2a3c570833316452e7e1e183b91b092e7616982309523187c30b8a90973307cc1554b97897e14aa5c9c4bf09352e3e25f8496971b096412b8dfa97170f247704b89843a15d25bfc61921392db612a8d9e96d336642a28da496cf0cfc3314a23a0f2288a5b2c02d08fa2b7656e84e096c30ffc27b84e083f716940fd4b5f84f2038c04e41e78a72079c5114b5d83d609d2512c87d08b2215a31dc5af0c752886072804c8caf195c2fd47598eb228842c08a2496b313747974b57834a14925aac43315c52d4e06b82ca96a3211c2c38840969f16044424b4b8ffa07644434b49896e21da59dc57b110d17d62e785f490e728042f947b78f6e21cc43f463b8c760cfc3304b37863216f259ac32d191202f2596c3331e1e0d841198d5494970aa45254389871213642064b2981ea00c2593c34706e12c7e84884e0963b138c35a4b1b88ae3baa58ac04f014507be0f785a50aa528062268a00856b03542f482b49623015406a827f0ef91c761af82830e390abe15780ba961f139c82e49df8092277a326c6530c9928662d28a188aab168c2aa4b0b9d3615747364b09a1a62272583c28d040d2b36200838c954315745504a5996762b3419f8a58887f10fc85c4b03819601a257fc29f04a1151e1c985468d130a942ed424983960922157c689055d2b9604287e895bb061c0a64adb831634b256cc6e50e0d0ad613f82b4958b39c41888e9a8d671acc34d490f81b62bfa3d6c90f0f592a9607281b09547110c1c1830e8d8b156c81b86d30d8a163a550ccb1074a004c00c871a8fab20dc43f81910fa90c5e02b8059062d2a6e2d08274953313dc2914a958f0e431482383709523171c2b74a89885e117a541c9e706a128de6848331146d292e2988a4b0a912a062af855b1d6929fe0bd814c8d63037435849a580aa269253dc0dd0562117c36086e68e87104484540f981f2432239ed0610e861cf2539ce7706223a823a1d043094e3d043a14a718b423d12533c0d500d1298e2538f4094971e840e8823304e928ee314862509260c1a51bc2a906e128d632b8fcc94670a146904a2d8132322a515c64f0fcd289e2d288e29447168c2a9403f819e00fa426c5a5109928766c480429437015c7e942cb879e00ec03442bb85960aec0634a1983de417a509c04b00ed284632085d30cd9283e1078570941b069c4ff4a038b9a3352500c2991a91)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac42218da900fa015c35386c10daa1abc2258db30172007c2ab83ab00ee35ac6d883db0bc6118c27585c481db00b41d683b701da3cf434582931ad6043c6cd82031b3e2f4c0374209886a1bd2101c20915e61bd2087c2931ad603b479e868b0d6e3e9c1db82b10406043c6cf80a704110a4e07686b90d820edc01983df1b2e36ac6d28dad0a321b8c3b08d9f04121b2c5f1410f876e0ac408780688407299c087c007040503b61db8b3d1b2a00b40b68c7118de0a4c6d180ed014a02bc0bb816f1b5e365c01980ff020235ac50d8d9b061e043c63a8d2f0cbb19746d9410f8412367c158802d02da31c4637830f0aae31d41038db30da6179c36086c908c61714288810e94370a8461040ed967a3654076813085272cf46ca80ed02ea04c2104cb3d1b2a03b450d8299052a0a5c1498db31b36368c6ce8db10ab608247d386b718fd286e59e8d95056203b4012816d018e2fc406480e91b5635ac6cb816f0262286c79e80030d160abc0344c21804a05b40638b3d1b2a00b46388c6f02ee05bc6d78d97193a03fc6104c318ef6366a37ac6f51b6530863cd830e983f0c441014c1b80de0edc1d64c03836a36c232ec65d1b612fb66d4855715452f7e5e28daa967b05b4696479b8aca15b431246f5805a1bd2158cb3d056236cc1428b6885632cf413e802b04222cf4016801f004a31c463782b10f3604044e042b18562174413e802b02da09446ce828906b6368a158cb3d04fa0094015816d018e2f7c1288d9d04fe367c5f682b117e52fb616a85d897bf09f40128b3d005a007c0158c7118de1e6c0808baf842227062b189c0967b366c1438d9d051a368c13e802b065609423bec17317f513c62ad828f11161b4c36086c909e11bfe2ab856b0dfe369a3b0c7610e870edc28c8bc51b6217a436e84648dc72f146d48baf085e1172365c44b02da0a645f843af850200cc6cb80d9089605bc02c83df0d96155c1d78d03168a0dec6d48daf1b4a356469986ed211636c2365c281036e222c36586a1089619dc1d68da91b4a0dec3a18db08517034c0344241851609020c5cdb1167a0e0c6d28dab084a2ebc1e6883882db1b8c6b5816d076e307c0c58da68dc705b46d582af879e36920c4c3df0ced05b66d5816d0866306a0b6c16d1b4606240c68d951b5e0abc24f8dac855f2fb46b58c1f1b4e0f7c0c5c0c3016a30c20b6cdab178a2f7c5f68d6b180605ec6cb82af1b3601640b6828d0efa1a8c3718d95031636bc28b8c21033130f61ef8c31875a008c03b4c2186be2f52371c2af1b3636ac5e28c0302da0a343714c03983e369c061807d1b520e0c0c181871b2a36bc24f83ad07be36b25f6cdab178a0abc6cd8bed0006003c0c181851b2a368c84d8c7e97db05ec6cb8dab178a2f7c1578d9b02da300c0358daf051a0a0428b806f0d161a8c1b08198978b035c06d8bc497bf155c60f8da71b562fb46b580331b2e30841ef8db11b4a36b428c8bdf183e369c5518dab055e366c02c816d018236a45d7837f08ba1c3438486f10da21d0c14382811b3236746cf81bf04ca092a610cc1f1b4e030c1d94bed97da0abc6cd828d030a368a5efc07d17bd307e60f81831b29307e2518c1b830e36ba603c3b31b4d2fb61578d9b02da060c0c28bec980b072c1284c03855e366c0b6818b031a36545fec95b1b452fb62768da297bf2a8c6d44bd381b203545e2cd97006635aa5b6c3db01ae10cc4d242af830a011c157817b1b2d2da63bd8d9e855f1dec0608d9f1ad6368c1af828301a62ee46cc82af04a609548058d9c8ef708646d0465d80c6031c69482a1052e36746cd8d9f00f606ec32e80d50ef640fa278c28f085a112422185c51b5e36ac6d483db01ae1d5c27884628e3f035c4d246f58ad61b16225830e8cff03a456743f9885e0dfc1fc43bb8546112c2ec41df84362f246cf40338066011e10e8da0806736c40728d9b0d8a011c6d681df1b4e0f7c37a8f3f009a367401180331b322da40dd867e83bf011c6d6871f1b5e36943628d9b1b6203942ae83bb06fa10f41d286fd1ffe3e9c386900d1b3a0a7c0ef8d95159e111c6d58da917a6367c06e86df8bd22a220efc0471b5a1c7c3e340479b561b14072805d17b6369c22586f51b3a011c0638acf0302365424f8dae808f1b146cd8db10532367c06e85e9177606ec1438da51b322da40238255178a1b7c0ef467fa04a155c80686cb0cfe36840ef822516d91d865ed8da68d8b36c46cd8db31b4a2f7c3b08dad07a22eec36247619b662f7c6d28db11b361d8436283cd1b551d866d880e5009a0f7c6d587611b4d2f7e6d885e517a91b166cc8b690d8920861ea8da48deb112c072805d053e031c56781811b2a36bc24f8dad07be3cfc01186f48cbb15742ad8da7104236ca2e1c29b1b3a01ec14a8d9f054636cc02b827d018a030406e84350bce1a9c36485c30b8a164c32d865d1b5236bc26e850e97b3179c72142b180f615ac6d3805b1b62032405c80b5016e0ac46b580e517e236ac6cb8d9f086217a413f825517da3e32158c56b1b4e36c40648039079201a43468bd90dca367c13f8255056217a46d54bd99b562f6421884351b4e15ac6d94bd981d2365c6d580c9017202d401c807b18e231bc5fe8da707862f7c34586a317b202b4144828b1b4636cc2b1856901fa36542518daf0cd21cc4286835d1803) (ReplayFast.packedGroup 6 0x369c0198d6b00122cf46ca81751b46023c0b6806302ee36bc5d3865c801336ac04780ed1b4e00640048d9b050200cc6b58bd31b4a00ec1e789a50dc201f45f6413582de365a047cdab026a36bc00c80091b360a045e980331ad62cf40478da301da369c0318435174e36ca09ac4331b5503b66d580190012366c14080331ad62f4c1e1843117d21a02004c009054636cc00c8dab0542368c0198d6b004a05b45e48da70202155c09a8d9502ea170a004cdab00c20064154816d1b62031c0c581bd1b4e0024076418b806635ac6d88019004a05b40d88da70ad611242218db31b5e36a409a818b03bd06c62ab842d006635ac1ed80190bd22f4c0b680091b6611342238daf1b52401437e8fff0dca1c345e685b10a22365c0d8835d056a0adc6ce82531ea9062e0bb8d9480bf00ec1e7899e8033367c6d88c31003205b42ad855d1b66369c023c2990f0100660198d6b008e017c03080631b2a2f7c6cd8da70792062c3bb83111b46368410f8d99007201a43428019036a36ca0c5cda1008e062c03180610ae6369c02f8d95036b1b643e3418b806635ac0308d9b00be2f7c6d1828d011d011e61880471b6605b40c590471b3a2f7c8068fc70d0a00cc6b5882100662fd20c5c28f006635ac2168bdf0316369c22484431b5636bc6d485e307b61d5c27881790376368c6ce832b1a8606dc6cc418b87921a02023c0331ad605b414c8dab018e2f14216844b088e11346d38da91b5e401403e86fd1ffe3e9c65180391b32084c6cd8d57201a368c6ce832b1a8500ce5ea8dab008e00940b68033067902ae1408431078215745e6870d1ffe344c628403385022f4c6d880331b2e05bc0558da708620f0455040ab840600cc6cb816f050201646d885e917a602ac0c58dad07be1b9c36a86e50e0e368c6d081b5044636cc1d78d98831702ac0198d9702de0a0402c8db10bd22f4c02e83d717f636bc0c58075041210d42178db31b522e9c3a18da315b21c42104c28100b23c9a055c2811b6201f405580111b520e0c22182091b5a0f5c5e6870d1a262ae4445420980fa06246d442038066365c0b685110a2e36bc101807d1b52111426e8506840700cc6cb816f177600cc6cb85191b5a145c6d7851117a636c46cc81b70406369c22483df075a130c103c3850931080e218855d207d071621883b9129103b66d9844d01da36ba0decd9f0bd22f4c22584431b6636a410881bd038a36643b78d9c83bf0f6c02a807d050a10b46998bd8835f17a46d84101855e3694551803b1b5236c43bd8d9f0bd2267a00ccfc71f7640c400c8d22811f36540ba84ec80cb256c6cd4025805a01946d38025085a10f421b82071b5d00965ef80651b4e2cf46ca84a11b5a023c6cd82031b5e0094080816f02ea365c6d180330a4215846b58db3035e36ac21f8d9f1a920db481141af8a4202dc06282351e5e0d240a081ae8203077c0478d9b0202368c0328da717d2023c6cd8b3d1b2a015c158802b17861c6c6ce81b70656346c68e8d991a86094c1ae8f8f1b3d04060328da7167a36540478d9b0622040414a8db304122fa4158808f0e2e366a14ac08f1b3601946d382b10abe1c5c0efc2031b5e00b403e8da9088a077a080c2031b5e00b4062810100fa081e6d481df89ba1032080c08f1b362cf46ca80570562400c68981011b660a7c34f8d9c820301946d382b10abe081a047c2031b5e040414d8d9d054636cc03d82b1052a367c5e98b3d1b2a015c1508da302ea1a9c04783fb0da21aec062816d03be365c1af81751802141a1fdc0651b4e133426e83fb1b51077e080829b1b3a01ec15882951b3e2f4c59e8d9500ae0a846d181750d4e023c1518db3018a080c6d780651b4e12846d6852105963cbc6d484cd07f5040608080ff005631c463786af1b56077c6b580651b4e1dec5d946af975e36ca0efc06503be369a2b0c44d0cd208d2165c44516b10826016802b00f601f46ce8da9088e09440a5840c840701946d380ed967a128c6ca40a7852a0842035c6690f4901966388c6f040601940358d9a814b0ce42e2406b81fe04043cd4065814e35ac101855701da2cf46ca802d062201946d18da1014a05dc0b78daf1b2e11241b58d1d1b3a40347e386851835019659e8d9501da0c446d182b10406155c0328da100d6367c1b48dab178a2f0c5e0406b814e35ac03282030aae0ac40168bd30412112c1d683b70dc201aa104cbd300ca2cf46ca80ed0622368c6018db2814f03b459e8d950412011c1018065167a36540198d9702de36ac5e28c7118de36841128d9f1b6206d46d985670ac23d82032c0651ad603b459e8d95014e08266d18311008f011c6cd40a780ca35ac216802502da029c06382a515e636ca053c0750e4d019603280a7085a00b460d406580ca10b40768b3d1b2a00943428fc71b5610d421985911b6636bc1048d9b06220b2c6d18da10db203aa165c2030aae03b459e8d95004a05b4188900d1b4634a46ce4203805a080c187429380762f144cf845f1b52103c80942039b562f1459e8d9500ae10b42248daf02ee0ac42218da900fa1b44342802d093e0ec46d683df021f36941658d6a81db2cf46ca8057056200b4076842d0892110c2258daf1b5236ac6d9817700fa2f1435386c1021e0ec41db8da51b62178c544410f81da11246d78b3d1b2a10b40bb8dab178a)) (q (ReplayFast.packedGroup 6 0xb7c4dd45eb8b5a1e042f545939dbe3b442c98e8492933b1475a84a31c5124f62f185e91d3124c6649836f1aa1244e582858915a91dce3b98c3321ca311a3c7c93d0f1e282a067c0cf1bb203746e540cf819e034474748e3a12e25a2461c085000d222e335835a90f31f7c58385c5886a0a142f385c4811710bc209845d1fba022a20fc397083d21ce1d481da90b711c458b48378ca21894410c47f08fa00c240cc5af1db91f7e21a85e708c51f1e29581810a451c961c987248f7712b4431479f888e101a36fc0dd079a1b7a194c18506522b823c7c4f3143d1e0620885948ef70d1c1974777803a0b3a02ec05d00962ca23b7c809095a205a3b3cb8d000d179677e85e51d291d866228c4d0af630ea1fdc8fd10910f0e1fd83c28eb7188c23c847b13ea33323abc6190c4215c23a1c0b9018606a22bcc29b0af11c9e25f8f1f093611ec091472182fe08d238dcc9304e51c5e31986488e23002476046ff86623eb237ec8650fa604343fe46f79cfe1bdc74246f586662bea374cae11eba0532146ca15118606444ec4289851a0a2473445db8bb621e2373cc230ece24a2371c78f05e91b867fd84e08c2320dc52241338c32184430e8623180903ee07d81328c7f18e431f8ac28db3246460646d3884a41ec21143bf81b60efa365c3c1173d1b262008b6481ab01ec588406f81aa01ba358c4350d611ae62d1842a87c715041f140298a8200a2285c4bf0a151ade21b905687f310441fc46b38b4e238a1ddc56b07750b361668a9a8d5f00d458141bd82d206f20efc16303bd1a9e69e86511439009e17580268c6f3db431b469f85ca27ca078c01f01e1025625980948d272064117468b81c24212076c4dd01d91a060298f668cbb34140934605823a045c4de45f5895a3d322edd0e91061170e2be8b788b6b181419045918b4231ca2b0c4450101157e16881a106f113c62758b6689db140463341c7838e08aa254c44d0bb511162d38ff2887f189c822443d88d21c820e0c5a5058a0702216c39d0c260cba1fdc3fb188216ec62343fb8b5e16d461f43c3988a31342d68c4a875f21cc2fd42f785be0bda1cec2a104210e3e0c2835886d3100416742af855e19ba1a0d06912a50cfe218845e867b01041cc86b301110cde1618374864b16242c38b86863b0b441bc42cb8cd20634152844d0a1e050c1ad42b782de065215ac5f10cb10ac632084fd0ba219aa157c37306e22804336429b98d60eb214ac02100560492149c0b718b90a1e08d811513790a063e7885f021a1fda133c0e1014108fe320866e846b255c33742098a8a01b4826839c84072904489832e83ef03cc0a741df81e605ec0a741bd81c20276027809c83771f540d68e38837324646134009801242540dc858b0b0a30aa0dcd095186e150484a8930836b33742a841b1858217d20d7c54d132e33720c9c5a10649062e2a88621060d05b6163822a826b169c13d4131805a008c091406180c20a8c86b410f9692099a080cbeb09d6302a059c0b310fa12a443240ed830e1e7a05dc18702a902ce258885a815f125c30f9050814b0634286408f8242020c008406783ee0484183406582f626244be80f3071d00ce1528d4a804b1f7c3dd8339067e206a00cc04b18c9004e06d8c6280132dbc5bd8b731705001e0038d9b0ef600cc0048018800f368400382871b3a0a346d182811b3e0da468e4009800e00240748d9f0506368c1428db3167a36540098da717b6128c6d685611b5d004e003827f1b3a0a146d982810d26366a003c0090166001c00985911a5d004e0198013003303ac0044013800e02bc59e8d95001203240198d6b15e636ac6d98433002636bc6cd8da10db22ff2009cb5d1b4e00cc6b584351b6615ac080401185ca0c1a003cb3d1b2a004c09a80090026023c3428cf30022001c6cd80650032367c06480b7006635ac012816d014a36740338bf2814b353c0d08d1c80cf06e411f40138022001c6cd806500260022032c07b1b3a0cac7c5400780222cf46ca80331ad601941ae80070d16019c3518d9702de057c0c94007801203240198d6b066e023c001800680cf0dac6d0406580ce367c0088b3d1b2a00240198d6b00ca001c0bb816f1b5e365c697808f0d1e1b040528da7087e1cc46d940a580122cf46ca816f1b2e34bc0bb8daf006635ac0528da5035e0a4a052c009167a36540b78d971a5e00cc1578d6a811f002459e8d9502de365c69780c90066043a003c009019202e40198d6b00aa1b448018fb10d0a344c003806f11160edc1d18557180d019e0088da106d20064032c07b1781006659e8d95001203a46cb816f002703240198d6b00aa3ec401d8da480232cf46ca8009019200cc6b58da302ea01945b48b3d1b2a368c0ba80331ad6015400480c900221b443428da5006635ac01d80188023368c59e8d95000600440098d9900321a147e38c1f1772366a00cc009019200cc19b8d6a80270aa401981d1045600246d180671b2e34bc03d8d9d0c26155c0198d6b0026003c59e8d9502ea002406480bb00321a143468fbb0d9e1b9437f8db31b6217940528a3280cf00cc6b5807d1b52000c59e8d9502ea0024064802502da0d7c03380bb02ae1a14345814d21921ba4351831d1b5e0664275834080c71484165401982621d6c05d400981da369c004801908922f946d7401981da) (ReplayFast.packedGroup 6 0x1dfc1154c0781ea0492601c2d51a0127760f9853883cb27740f281c8980307444ee4bfd8b4622e42aa81170a992fee25f8f1f13ba079623c847b03ea07940184bbb9b120f824eec5510c3e072229cc551031614dc29c8a608f5718cc81a844d0f5513ee27d8526892f334424b454d93ba189c2a6861f0c3618545dd4b0d812a192a4afc95f010a2c325fac6c50be52fce3db8ebe963312c42568b1897bf1f3c0c888768847341c0e442f185e2167c5ef842297e315f441745df972e12fc3e3874308a22e5c2fc82930bbd2fb639d8127000e1f3442880850fc52fae4ef83ea97d312b442f4b038ca62c0a5f2c57d10be15f43e787f71aca1f9204bc2f10b3e025c2114a178afa285c4c78f8315d52f8e2c58df48ea72a8c3a94bdf8b563fe25edd01718512176228822a896f21d425b885c97b3313c1f24bd583560dd25bbcb770b0a30ba58fc477163d1ef639d81d90f792f4e80080c683bb02d40ee456f8b9215ba595c6290ca211dc3124b2587d6012c24d46578cae17e2587cb2b161e2c9232bd0410cae27025e4c47f14fd29860908a608c0b187c3028496812302440634bc7823226f25e2c68306c50ebe2cf8523075e14aa5ddc68109312e16287852690cf12b44334b51833a14aa58bc5c9075615ca54dc4a71e2529c6444858b109521fe258887e94df0fb41674a6d889a0a640634a65896221ea530c1190061294e256885c949713dc85140838c5219440418a5282db01d40b649e588d21ea24b6c31902922a544b5c1a7063925a61728bad063225160f8897d121703cc092490185ca0c64685484585520d9241dcb3711fe20760bf8f7d03551f1640287c51f8620723afc363031e1d7a3eecce5058624023e2c2c310951d7e4a2852486ab083c1ad432596a20d541618a6f064a242a324c5af14950c961618b77064a2e12268c5a10ebd0b0e424808709a22ae41a384950f8a21141618c530c921f72161cab9010e20ec26882c30c9e0b8c03248459572021c41d84d1162e0b0e1a38629025621141618feb125f3c640fb8498908b0d1c32784ff02f619c415a83748fbb314c53547c5957220f441d47af925e25ac23b84ba8c932794849896c89a32014268863507f6192a268c841103a20ec3148ab914e2193c62c84d10fba1924170862914e21f143ee464994da299411d84f90f5e0b3a268c62914e2134432482e10f8b359c422464994c2373453644d192d235a44b740879092021c41442e38b220202043c08705c6134455c883b107e20f404086490f89134658b82e390822ae4043863311820b8c4214087810e2ae441d881d09a21f7441ec64f0b2113463f68a9b1359021e04384d1157220a4420883f0c933d8c6298331092a210a268c83b10822ae4319881d0c961924253857d1776210c268883c810f20ec3e2811f1e821d6c0434bc389f21dda5bac23b0f4122fe08188be80cb2dd40324ab9908e210455c884897832d2424b4bbb99f213e477442c785720b1c0634bb998c219c25d9c7430bb12ebe67c849708f626fa5d3cba7175e104c2088dd2975f3aa420b8dd6974f376475c84151d552dee5bd866e973f17643384b8d92ea055427f866e96f70b3c4ba4b79823e25f2593c5a91e89051e3638f1b03a2040c6888147026927ee106903c913f08b444f822891db15ac115489f81ce01da2bcc61f0c4615e2177c4ff058627ec50142d7852a0c1a161c2d70586280c17746ef868e23b4377406586320194593889f02920b440d54b7580ca04ae27c812a80cb1dec1728319164e227c68582bf00c923067f884ff118127e607180a08e7b1cf44fc4b738e7a42ba4e6c73d13991b2e39e86ca906f1cf441b48218e7a2082340c73d0d011d6e39e875a8c0b1cf430242af8e7a0aba1d7c73d075d114639e8450836b1cf40da4b6f8e7a335a4dec73d13790a1e39e8286866f1cf419b40338e7a00ca5b5c73d19b92da639e90f285771cf415d49ff8e7a27fa506c73d14192a5639e8a9494071cf45014a018e7a28020d7c73d035d231e39e88c68f0f1cf43c348c18e7a2302434c73d10d127d639e89f496cf1cf48234b658e7a35225b1c73d1a512d7639e8d4c96b71cf4654419d8e7a06725acc73d19b11cbe39e872e969b1cf45d342c38e7a0b0a0f4c73d03d1031e39e80c680631cf40184b498e7a3c524d9c5a113652cf68328028907720ec3dc884888b32e0c5a6878308b22daa26ac73d09a92ca627c90a2962f38645b1475189f21d4222cc4591dcd16d62cf8f4489a33fc424a84e3066216d42684b118c9e255a583c23319812c0e3158c5895e70b1409a4ad98b4e3d1256ac4fd21452ae62c387168133169c04c82789497292c2f64aa185c23eaa3c1cb5b0f062dd254dc7ed03b22102176c2ed05ca048a539c4f90a45231627c866a8e8f1cf4462412b8dde182430b8347047e19c409584e11e8a1d1c2cf8bc6937f26fc0b54a6782f6058c0d44a4582d22906091812701ee07220a8c32b02a122be39e811b115d28ce1be8398943b11c47d04a1b894e3c5a50ac59f18e5282e30083068ef70b943bd49f38c46125a09ac099026926966f78e0b094638424cfca731c49262608f895b8932188c18249578b42358a4a9c4771e310926312832d04911b2e4ff82ae8aef1b2c6c785771de90a7614e81328d973bcc3658d8a8f030e4c6f042df85c2))) (q (q (ReplayFast.packedGroup 6 0x9417a8f650cc2138c2d5857303660b3c3db438f86a606b401282f51eca38d428a8fc315910d561aa86351632192a1aaca5f14aa1d2c52843458cfa25f40ae80f30b96083c49d89f4868720c43ed8fa910350c5652b8943147a296c298823b0b36097c1f680851352293a17acad314be259c52c8b4082bb0e3c172867d197e0cba084c0530061041600d83c709ae23fc18c8b3705a605fc08281e303e204242598b491e8606ac05b807502b90b5e05b834317a909c612580c7203e03aa11bc0c1049605820f6d0bf197e074e17382d682c30d14862415d86b608bc1728656821323fc59b817f13ce25a41ad4105845219f41aa401ba0ea006c0848105116e05742e384ef09290576084801b020a22dc45a8f17094e18d411b815d0ebe232a082c01b021204142e384950a6e0cc470c827113ad04161e3848f046e006c08481050c6a192c253815d172e0c5c0c7810302b5057631a864b02ba25044968c5b126d05763fc8e19143e275c7d48cff1392138c00e82cf0f1d04164da892b1362021408284950a6e0cc47b189ba820b271c67284a7020a2e5c0b083168213006c1e3823702ba04220dbc7f30c95057631a864b09661fca084c4b3020b38644dd401b803608dc084815d05ba0f1c0db88ef1e2e0bd40818105094e247c18b8c5b122106de1e381050c6a424c45988a319ca316c253875f1151057600d83c7046e12cc70c87ca8213006c11b848f078e233446a88d91142076448484a705f2040c6828b9311a23e04469401b846e0f1c0ae801b0b8e1e54082c53703da12ea00dc15d046e123c23982dd0aae17841e383b70a9a163c3548f1705ea129c081810502120bcc67c8317003606dc0e9831512c20ce44cd431799f22e5c85287c7171e08f47ba86170c3e15ba00dc2dd0c6a0c5c00d8e19182d11ce1e382370966057416e8635091e155c2f083b70a9a163c32586a905ea129c081810502120c5c1798cf91112006c0e987e28037214444188750e8221ac273801b08e63c8a2a6c2dd0c6a0bcc2a1828d90be181a0aec237078e0a340ae84950a6e0cc40f68c4f078e1d344a185ef06c507b624a8ff1031a2a4423b83ab0a0d05761468237091e0f1c0f68a75129a295c042815d031e06445cb8a9c83db0a3411b83c70a9a250c4aa85ef06ce0aa470c894b214a07b42fc45ef831e06445cb894a8a9b08dc0ec8f13117e0be2146c28d09af171c3ca428d878e08dc259848f051a386454e44b385a612fc5cb87c713ce17e40d388e2851b1f6416981d9051a29e43198abd21a208cc4d682f314920b6c26b832e851b076416982f91e26040c2538cf9100e1d547d283ef101508de247828d046e22f425985c7092a0cc43ca85371fbe274a259c93313d626dc504854d13a6339419c84a7178a12ca2a6c085136e18d416984d719920dd226bc331092f1d543304237851a08dc14684970d8e202224bc1d9092e251a146c54d0f7e153424784d70b8e125419887950a6e17d4146839713a23d8c4f7428d851a0d8c4ec44d78a9a1fd426b848f0a9a1fe484c87ee89af153425684d68b870ce45e244d789ae15147a6458591da0f922a6ccad091e1534363848f195a125c2a6c8cd11aa23643a488a08a6f12547f8818d11822a0a259ca0913a6316c4fe449785ba1ef417a448f878e27b46a88a6307d510f64d48d0517750f1e322848f087a0f1a247c58d087a1614322888c887b1914247843d0966167445d81f3132a187c29b88430c622c345308496896710f4322848f05861f142e188430afa14cc5bb85bb1ab61c8c2cb443d8c8a123c259843d0bde16740f988c7132a18840fe44b38b42291c0f582c90c26216413d443d887a19142598f40887b10f4247854d0fda16142c58645091e10f42a68aa714360eba2a6c59f117209ac08c854c887b123c21e84b98b3a142221ec8410b0a162c3228bcb174612e421e48419082131c1d748418b3e1fb4284848e8fdb16142c58645154e32ac5f1448f90aa123c32283c6891f123c42a87ec8b8719142e18b70891f21042478c610976187c36381d113292106420857d10aa123c5b88a6912df0b747d5885f88ce12ea420c8550c8a210a2f7c5850b16191444044b38b0a0f441eb87cf10a63f2c3f2448f896617bc24746e18c2a1b822f7c6450b0a17bc25c885e891f3c5c322848f14d517be2c28645108217bc2c2858d0c8a3c5c5598f1303a209aa420c5850b163c5c55346458c8a286442048e38b92031a420cc1f10aa191419285a121e21f123eec1f30ec51ebe31a87ae8c8b21543228c1f18c218d419287af8c96129c0f246458e5a315c3ee84a70c8a1ebc42a82c3100a20a43af8a708f5f1ebc62b885518ba1f123d7c855108221546308c1f0f8a1e5c16187ed14e2424c3d788e312dd318642a880498bb23fc18c8c5d03be25f262ec2d312da17242fc4161831e040c0b04c5b99fe0ce428a836298af23f43eec8550fb9314e2d38c72971713e4194866e91cb2e2c8318d871afd0f264728d7707923ac2628d02904611d7e19c875e989f295c46a8f631539312631385a31e8930c65c6813d09f208d2615c9e906b530a63c88f12984f049c0034c21855e1b2c506831c983f12cc7a04c1b93ea004249fc0b7041e24fa606c1a5010115c64de8570981706a403a83ea8dc3187c27c86e111890f1e1e388468eff) (ReplayFast.packedGroup 6 0xe3c17a85350aa2074454d81e4871f0e3c0a28238871f08e42c38f17101d0d96258880c8687042c2d18f5308562a8c1f286b31aa10b5e16b88d7153e29dc4a78ab106862a4a1a2c5a308450d0e1f787a685df006c78b881485bf2aac2be8ab285af3c5c16e84a718020bca15ec7b90fe10a3625687c884e3006c138828d0f722812146cf17051a12b4482428d8f26218a138c9c3151632b446d42678ff60b7444988850a620a3211ccf410036299205ec01b017906c630b8419169106be12289fa828b161c083c4b110e902f652985870f7502be54585871509025e16485a1148e184c0f5877e8037134400d4083895a2a3a00dc083078e025c17780af090a006a057c4bf09aa173c16085f880370bbc041810f003602047a084b10179020e1778097078e020c13382390b3a06bc60181070362142406381450c66386466880af0206192c37187f284cf429425f8b9709fe302a11cc01b1c3221d42be8876840b0c6c34940bd942e21d2041c2d31a020f1c04b82d30852006c102834305de0d941a28239068e0dd40bd8267057a0b5c4a98075222e020c377814f0c3200ac13840838c521ddc3328083017a08ac17582108473006c1e3809705de08141a18f7f05a610a41b28e1904720ebc16f80b5222e0e3c314864f08ee10f485e82cf0cca1ba221ec13120aa2c7a1d7c09705a60ebc214c5cd0bf10ebe04b820505a627fc15e817b06e90e3e1c7857d131e2e6c5f38dcd18310e3e4c68d6718210d5e28182ce85df025c177859d020e0bd42fd845109fe33b47a04345866e16f403a87950696280a177c01b1e82294c2be8be8840b0b4c2fc85cf0b9a081211ccae90afa2baa102c20517a6067c29342058cd20bba087c59d20a2265c30f842916d5025e396809700360f1c0878205068a0e3c21e850b214a12fc5cb8b2509c61e3404f83570286058c5c7823908ce15f461a8bab1e462fe21abc345175e08e4081857d15f20d5c5144239875e268a102c097021e006c1e3843d0a16429425f8b970f8e3d7c271878d063608e40a18d1f0c0608f47ba80c5089a0fa41ac85f904363fd41028473105a2f6c19c8b0a88e733fc5f8443d812e043c00d8f41094e3fd43c6848f08e610f2247c57d0fca424c3fb4485823e1d6c24c41d786322622087c01b03ae025c00d810f090a3394253852309c63fd4247857d14a5123e67f882e847308e431b448599e23d7a087c01b021e339211cc6110afa20aa04bc01b0472025c2ce87ab0be50ebe61790931461025e00d809703af22442be8888812f3394253801b0472075c04b83af0afa20b45e2861106720b9428f8aa8875f129c7fa85c3105d025e0eb801b04720f1c2ef801b012e0e3c0508be517d9075e11c8ce5094e0b4c2fc85ab03ae148a11cc633047221fc3254345955e15f455b423985ea339425381e519ca006c17a83af1fea123c2be8345047212142dd83ed09c6272c1678b0e891f20bc19c8bdf06c50ebe00d8ce5078e3fd41a182f5075e15f4239c7f512de220a1d7cff5075e10f62588c0e875f0d0c2a687f6871f218488b43658b3e1d4c4d4410f821e15f425b4345868a2294597435583e603cc0084345989e304462d8b2e868723fc18c8b3702fe0cdc03a81aa866f0b4c118822f0bae0a841b842bd83560cda12fc329030a04b4182401b878e006c1a182bd0c82097c0408769097e135212fc4d704bd0af61e3801b06860d1425f82bc868b006c1a18f41094e1e341a18f41094e006c040887f0936040c3f983570fe641d440f834508ce0d54363854314990d562588a42868b12ec3a687d8862f0c5c0f881e3062907b62b981b303d90d0e00d82f5078e3d0425382bd93ce2d442e483ab05790c5e1818309023621a218ac8af10d20c1217ac0b31e810bc616985bd06f205fc4f3835a83db138430b85fc834302dc05a80b903420d6c19b4105833e13ea00dc01b1732006c1e3810503da0bc412f8ff1092a06342e391170c821da406385f904322c5a178cff1092a06342e391170c82097c3b4897d018e13b40fb425f9fe212540c68a8283db0f1c18a89e7020a097c00d82f511e622cc46f89270c6a192c2539073178a23ac1988345218a0bc40f6431584be0bd470c891685eb0bd412f83650f810bd608287c304bf0bd4082801b078e097c18a8f41062e0d141788866862f129c0128bc4862b006c08282f504be0f1c67284a7178a0ce418a834505e21dba18ac3391001097e17a810500360f1c12f834505e217dc3ce42f185ca429425f8b97062e061c3a1830108a206a44a9865700ea08aa12fc105078e0bd44f385110aae0edc1268315094e0ebc5f582f115a62ccc4b38b41114e14c411d825f1b8e165c06e887885e304141a182f0862b04143ce42f1947a295c52d89430a6208ec1788597149e16ac0428f770bf10bd6082801b078e0bd418a8355094e02cc43f843d071e0d964228364871f203465b83679fee201a1aac2e519ca1f541b18331065e056c081801103c642fa18ac10505ea200c31a864b094e2c641e3843d0036041418a81030022078c0f88bc0862b057c70c895e85eb041417a8355062a0aa41b287d5004a0d8a1b2c75513950d5617a8105004a3d8c406431586ca0d841b3833303222bba17ac105078e0c544018635004a125c17a431586aa0aa418a86350c96129c21e838f0432)) (q (ReplayFast.packedGroup 6 0x12be47e84ae8437086c5bf4559844228841bc445588aa156c2ae8eb688ab39c42ac8e7c884f3c1c5da8be108aa308a1dec3bd084e15ac47f83190be7409c184456b884e0ef418c8b9c87b73bbc77383db1b05109e1de84270446288467144278632131c1de82d303e625a411785f9084e0f143e244278ad635121e4c02f07590c467518e27062239e21dec3bd0632109c2638ec100360f221dec3bd012a131c00d83191d8117be0168023024917b662a83088bcb02dc06081aa8bbf18ac172883688db14ec2b987b107190996132846c8baf0a9461545c3806e00d400345bb845e0e741b8419981a606622bbc8e50aed165e1bc881d06e10bbe5c182c3170e18e4177458f8b5223d421245838602126410386170c3e0ec410a87fe8a17142c2c183db079a35ca2c1cd7b079e3aba2bac5750b122fdc2798c3a8aeb30242798c4c8adf013403b8121061112be257887c828b05147818e970bce3bea2a1c4a31d6d04062a181008aa718841c6445b94c20c121dec09510920c641de8899098e12b43ee896908b515362c4888688b7153443243bd8632116c14684c70e2207cc8638c550046012c1d883bd1d5915362a68ca7101d153665388890c76207a22dc319109222644bc84c310fa116c75d4101984a13cc080454389ca040229cc0c5190d02360c6808d014914de14c85d88a2b3adc73e855d1d9112b61e184ac877b35e41de8eb287932e0462387730b061f7461f43c787920f1a285cebd1aee0f5475544fb8af614bc7c9442b8ca210fa0f3ca230b461dc421580510e7a079c04d80b9081a3d4a277c13b0a1e17244bd44ed854619b2273c3270c820ac439c8149018d135e1938624897711a442d44b789f23fb2175c2eb048a11e659181f68153193c24d8d05039231cc23c85230a5628d405444b39e6a0072256c5d51d8512963e381a8892f18ac7f941fd8b4a154c31081fc892b0a4c5ad448f8b3a07f60fe88c688fb07cc239c271060511be5a2852688831f3487a882c85c7194c171443d81ba1f7a211c6330c7d0c9e30c8b8a82a306140a8429d864e0a72104c42f174900e601c8208802705cc009441997d2223a1e3ceaf1d6a0ee475e43af87ea04dc174830486cb0b947bc862b06c904ce18c8fb30242240416281331f160eba057cb23015d0cee2d38093088109e61c686170ae9073e10681ce84a32c8c19d422784f609e415c82508267342c0f58227205201dc7da80b7026504b658f8407018604b21d7c1eb18a23ed21c7c5d10d950d9e7a181ab01ca195c11743659fe625b45b085a886ab078c0f8830117810d3e3208a73098e0b940478b2b029626f21a1ca6113ea0c2217ac4a70a5602ca177c5af146e17b216ec6410c56431411f8b350cd90b5e4a2867c84cf0d3c0c3823e83eb13e44fb87210cdd07a65c483e483cb190432781b1063218ac5d683050c4a07c45e341b18632188c23d84790e8d06be00d8716828b24f42f240bd95fa15f457a40af93e20cba041c20d035d006e1e38083003602bc5fd876f1e8102be04183651e81006e00d8587101e020e31a864b0036020c0a283c7017a020c25f8635003616042c381b1015e220444181e51112385c68484e306722d5c41641b180360f1c05e80830b02161c1778881036207d444181e9097e29cc29184e30b0e21ac35a885083eb006c2c38083078e02f42c0888105ba0c640db81f5103d079625f86050c82079450784d4836312fc0e48d05164a06c41f58d8900ea1b4a0facfc3111107a6441882d0b7e222207ac53b075211f456640bd810602f478b40838f5e020c0598f1681070f1c04180af01ea006c31a8bfb0c96129c50c876d1ebe17dc341907e81eb0f1c5fd80f483cb12fc2e984d48107020c0f98271060e04540fe81b481eb006c2c08be91e2d020e1e381e904e23de40f9862700363c5c0fa85351432079482f8655060e049407a83550bee1db432084a70c6a1d7c0418d3083eb006c2c08be883d32e4c78f8539023211e40f4410b987215f4621401b80360b5c00d8815078e006c0fa82f502160bbc319826685eb0f1c5fd81f485df12fc3c642df89f20ac47f685d316dd09c631085fe84df09bc68a410b84e2006c08580af13ba1eec78b428d863206da11cc9bd1655042e00d8815078e07d411c801b097e18cc1468893110a20cc29885c3113629cc852852b0f8e21bc271818f035211c41b18075061a042c252428d815e0c640fa801b078e08e4177828d05be2a5c0db862f15810a3600d83c7015e07d411c82dd0a220c6414642ef897e3412146c28d1f86208a16ec4bf063219f40f181f116d10b5e53282ee857b00b4203428d910a21ec44d857d111a06de32082b1184102be1e381b7051a02bc5fd82bc851b02bc14685870fe90a36057801b0ff502be05781b7078e12fc5928726850313e416741af848a073a086c1af169102be057810d0b020a3454382811e350a362c088110f261f3a086c01b10c6006c31980af04e22234086889284e3006c40a410d85ba11bc325410b87420fa2057c271051a02bc0858a1903ca028c093810d0fa22022086c10d000e3c6c1b34271985202ba0fac01b0f763d020f2c1f50ec502be13885870e7602bc138858714a502be670801b1e2e02ba0dbc1e50c6606da0f2c2f5047216041e381e5071e0d0c51382d71a0a129c78b881083cb) (q (ReplayFast.packedGroup 6 0x25ac1b88923057e067c06341018202078c18c808d12d6046c0b48ce7201e22bc11080f5053a1e1a0d0c41904e1066e825889c82d304040f8808d121604be08d81b11e3d0406046811b063218ac5d6867d0c46187430c86211e3e03d4603807302020c641184101863219f4080836d025e0634293808c82c3205c57d882482030c64046867d023618ac5d686210c463c7c30c861d01ea301c03982bf12d60dcc0cf80c702020eac177410187ca046a07acce7201e0694097818d0a4d023618c80f512fa02341698ce30b7a05a441d408d82360c6407a8305026a07ac0f888690c4625f40b08539011a066c2ee81a11312131405981d707c20e0c0a284e107ba040400d8efe8343058418c80f506520c120cdc5390c4218641d4895082c30c6407a83af02360c1409a81eb03e221a4311897d03e6078c0b08989098a02cc0d581a107060e9c0eb8377033614342708bf283af0afc16880c7027a11620d0c4c50342093c2ea81d7054e085c1f541d78baa02cc2628211133e05145598aab179e2afa0d5c3a916fe085c1f44161863203d408d830505d204d44be8161035608841f541ab94fe0dda0d0c22107cd058618c80f5060a188c24c84c481230f8455183a70122109207ac13503d60c6407a82d319c616f40b0808102d3068429c80330bf1058618c80f50b7a338c0bf82d3026a0bfc0f881e3023618ac41d81610ca6185c30f8b49180d05860d585e506ce01d434940f5826a07ac0b08081026a078c0b088af01ea05a417f81f1063218ac0eb8651104231f41bb808d0c86324427041ed863a2ec207ac13502c207ac040813502c21cbc08d81690632075c09e80f502c60ddc04685d706b60a840f641d782c2075c18c80b3098a11620f2c5f50849058609a81f1121606c40e481e5023204d40f18319068606c40b482ff03d6190c531816116560e2c58f84e106ca138c19886371139058632181610b2d079608c813503c60c641a1811b036205a40f583a90b2e0d940f2821707c90d961bb90c50bca092a0b4c13503d605a4040813502d2075c10981f306320ebc1b280b31d82116409e812f133e205c40a8587101d0bc60cd82f086cb05a40eb84c485e3031c14ec3a707c909c65ff8d5d17ad05a609a816901e627d210dc365187505a609a81f1005a049408d81b10c560bfc11080b187ca0ea455183870c8602c431241358632046c315867d06120c0c30e86190c420b9c1c7805d026a0b4c59b8229073a0bc42e38872826b18ac18c83090606187430c862105ce0e3c02e811b00ea09c4311867d043604d415783490d960de41d3855b02d2358c1eb85a907fa0e3209ac21b06320c2418183f3095e04d414e41b98372139436c44af863213c21f9c21b0c560c6418483030c3a186431082e7071e017408d80750cfa153c11483f3095e0e7463e8376895f188c10783a903b604f40638061089a13821f9c3190436153c0eb8303016613141c78271095e0c6433e82291e4218ac18483030c3a186431082e700ba046c1d481db0bae06bc1bb83f3130e1fa22a7c319043613c633e8596843718ac18c83090606187430c862105ce0e3c02e811b00ea0ba4311867d04360abc3658975095b100c28084e0863b2f7461f84fb1865086e08d831d03ae0c64181838f0c560c2430e86190c420b9c02e821b098a02cc760801b095912be05984c50baa141425780b3098a11b62ea846c863b0c641818619063a0ca4157431d8632046c1c7807306060c2462a8623063a0722257c01b07861d8448c8f0088db3c0c32383c2863b046c18c83030c320e3c184862b0c3a1884173805d043601d4138862300320e341f6831d00360f0c3b088951f4a23da18ec11b06320c0c1c7862b0612187430c862105ce017410d84a70baa191c18e421b8752086a1c7c319071e08c222cc50517e50f764d58c47160a2afc7d48c4c871f0b4415f83190606186408d82ef07ba1b2c1c783ab03b50f7618c83db8cfa06bc412889d102e21f421184f0809b013403b804b06110f5e6028272877b194432a8ca5008502c602180050162182a1b2caf71f862ab218ec3c31d9106de0db8aba85df0c0c11682e7042108de11b82ef07ba0f441eb8d80846f0bbc11b83d30796363a11bcd8507b23baa099ca210be5046e08d8319046e1564184411b863208dc099811b204e0c7403b4237846e04cc3c6809505de3d044244325864a1162177c3db05de0f341e78d9285df36341ea8efa846f04cc24284c68397142c3e24133863204ca0b0c2370ca618ac0e5816103ed08de11b81f683cb11b4152857282670ef4099856f05a203941bc41b798963f0c5804133877a06dc181861d1ac60c2409086210cfa04cc11882d30aa215743e241b7877a15ac0f28b3705a606c4305822f05a62cdc0f1862b073a06dc17882e5073a27042fc41e5877a12bc09983bd12b604840f981e303ca00242dd854f1ac60bbc2c741e5877a078c2b5895b0242116c0f9849305fe04cc0f28365045e0afc23686770b1e41ac6b143658426083c1bc8371033e0d6c1b281de8bef092c12780b70182031454a42ef8cee15dc19282ef170115362a6889889e721c4279889c8beb3e6c355455d8aba163a2b5c3bd099212be0d881c887f712bc1fd413382660ef214ec37106f206f414e82728abb19dc2bb455b9e860de222dc86908b5) (ReplayFast.packedGroup 6 0xb42012c979099600943e242d18ca607246828617029e030c4f48578854f109c0dd8ee6854704840cd421782422da2109c64b0fad05765a287350765040608086f6826f162c4898589189a3f0c55f40f195ee08ec4cc408d899625e476d4065806218ac03280f1011a04dc455815d0d3e04ec0a180c51709076e44a8857110e4264432415585a22b5a099cc6b1e7219e204fc09f137d0236018808d023706bc0998817113a0ce441a409f813e02d40aa404d814e227c08d804c811b0194018808d05ca2de418b8d0b198a06bc0ae820f015615cc1d480950052221a055c0c50d1225ca046c065062e01940ed8305023e342c1818cc5011a00c41a9862b035e1f5c05583a1070a0ea43538095098e31d43cd899f05c102ae01881db1a160194181821301e20c14662811f035e1f5c17883530a220f9410b80aa84eb2254412888716ea1fa2109c2130ae6321413a41db80ca0c5c01882a7061207cc0ed83a9040e0bc20edc2e90c46076c5bf82a313d212a43d884e102a90a9e31080650062047c15383a90bfe0bc63e28095098e0092153c1db16fe0a8c3d882a685df28fc44e402586a600940388eda85c30d4c0d787d715762afc40c8ac281e3019407882e51a16020216cc0c521d50b4e22885f885a32c4c53e897720e62ec2157cfd9187d0a9e3118552853b377476b84171d9d0a362488487091503c601880f084f314ec13c427585320b62138c73116e60cba0e5cb5f04e906ee0dd81cb17a1097e7318ecb0a8a3b6a0f0cd3b03c108c657b8c37166230ec25a8c2c814f08c4053822c83cb06bc1e18c451672272c55a41e197ba1cdc5d841cb87220e545d441bb87260e545c8406580ca0b5c09bc031026e342c16d8025035e0c8441241b1894a14aa099c8991612223a055ce8b1d4a39b474f80ab1d3503d607a8760816315ec44c406580ca04cc0f181f10162066e5a48f1e82033a1474982571bb902c6080813303d6078c018819b05ca02c411085f902ba42fc152832e8163066c4be813303e2078c5a48a6105ca019431580b0833704cc01881eb026904060d88305023200c409981f303d6078c31581010ca6196453085a902ba0304062850d06d2053a080c1b1060a0464018813303e207cc0f581e30c5606ec08081af0fae06e40cd41bb82a6262a0d8c13305fe18020c8c2c90b421e120c0c87d032220d2099c3030956019425f83da81e306bc3eb887d113a108c7f340bf888230540f08c3a80cb02fc07881330a56131c078804d0062225c05b806505ca19f41978d0b03c6092a038c1810a990196078804d017200c444b9029077a02dc073862b00ca342c0f586230c320f5a032c0f1009a02fc05c8031112e40a41de80b701ce04cc315807106060c140f181f314c2124c3e281b10bf224d40d78c750fae0192038c0f1009a02fc05c8031112e40a41de80e7026618ac31182e900e2340462c85270f8a06bc3d287d715ba06cc032407181e2013403888690ee203c40268031112e40a4315807110d202fc09982ff03621d8c0d78c85037506c605a80b90362225c1de898a83631b245c240f181e219f40f182e51a1600c40d880f10cfa07cc2858ab883630574160822f127e10b2078c1b101e200c41a98025012a3a820ddc7d707863a9a0d8c0f1098d06062c6858b110903c6078895a82d306bc04840f1823229fc05f81cb03e61d8c0d7884908de0f1a05fc031035e05a468582e5017e060426180bf82d23ecc68582e714c218740f5862305ca186405f803106a603c41e38383163e14143db80251daa3b341e78d7c830325e41a98ea10f6606ea0b4c031035e04dc4be81030fa6058643e8c97106904de0188135835e04be412881705c206bc01287e9104a0c7c44a411b816e0842078c829100a20fc7f4884a817f18ac026902901ce02dc1eb408d81e204da032cea51d360f0474f405d818202d416c4031811a0c64018896b00ba339c56a89fe80bb0c64032805d03e227d443480f30609024644a8871104a221c42b8dcd0fd10176032808d063200c4146864f0c560c245d686190c420b9c157805d06920bba032c08d00ca0c6408d803112d600b4011812f024a0c1431186190c420c9c15786cb06920d2c27e83a7111602fc1c64031811a046c18c813503c607ac0f981f100621904048845b062a02cc2628169066e3b0400d88990fd2221c44787751129024618c8031011a190409a811b030226242af84c50362058412f8349069602420d8c2d30b7a10a44ff4181863202340188619060a190409a81eb03c607cc08d862b02d20cdc32786590b5216ec15f82d103020ff40f2418193fe031c29b8373030219c2018c08d063204d40f181f103e6046c327862b055e06c4018845b062a21a42628169060a301c07b853f07d20eac3cd89ff05a208ba0d8c08d0632046c0d889890abe131436583a707c1097e046813503d607cc0ebc64f0c56262a0d8c319026a02340f581e30bee1dec12f82ae835721f4432888711ba215a0b4c0750442156c4ff837082c3157c1b98371057e0884178410b987616bc61941018d9200c207ac10b0b02161c617408d863203d42de8ce302fe0b4c04685f9054a27541ad812f12d103d618c808d12d6046c3158101218e3ecc184830512fa07c430e886901ea026c4c5842507060ff41f08169094e0cc47a0816082d3))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc046802505ca046c2b980bf07560ea488b801100863f2453081210ae226f40e78027013618b4119818713da101c16781b9021b06bc44e866305b2081c47c890c817f30545568c3b1fd22cc2021c01105ca074c09b890b08a2010a046c02505ca194c315808d017e07ac16485a104f60044814804f045615a44e08563021a301a05fc03105ca009404685cb04a216ac0d78653023632fc1258f5b002200bc0e987ff0c5a02fc63985f10456409c29384e30cbe227205fc03105ca046c012808d0b960944125802f1eb632fc3ff862d055608cc2d581af113a0fec05f81af0f420b6433040bf835e02fa046c0250c5622ac01282e50062046c2b987eb011a06dc0f2892f059e13dc16941e581860f2409b41b7804a2c0c0d784b9012a21240dd8f4d10c904de060824b1645023601882e50236019404684c906aa1fac0128573006206bc0088fc902420404167818708920b4a080c4c907f606b468f814f0a0a06e405a8e811df23c047248e651c5a01dc147807d08761c546c8408d80620b9408d8573035e25e4424813703a221940f9808d020104de172801103a617bc10683ac804b06bc44c81af113a06bc01280f5036e223a012c7dd004903d601881af106900960188025035e0f0c07a87d7026e31047bd8c4c826f009401881af078603d41a987d70baa082c09b81e4841706bc11841378af63b7a07ac025006206bc1e180f5041608cc09b8c470f4230da09bc031004a03d41058233035e0f0c09b8c4b0f4230ea09bc031004a03d4105823305ca06bc1e18137041e08640d790690f422aea10cc7a1187d083e61985bf1559082e0f5801105ca00c412880b705720fc4139820182ce027209bc1af02172cfc28f8b3881eb06bc1e180f518822d0c55f9067189903d608581af026e03d46258c45135e11d45a34137835e0f0c09b41b7a0d2205a09bc1af026e15ec0b5846b068105ae59f877512c904de59c8c41156a1e244d040af84160942041c3eb0053089438d4025806206bc01287d7026d009601481eb006200941728011010605ac45783a9015d02ae055889c82d700a40f582e5010601940088025036e3f24530816b075215cc10e83e4836f0b9401881b7015f080405740838a7a020a0dbc025075200a40f58011020601941728653006206bc3158887036e086410783bb0ada15943cd8c0708ce3cc4027827b0b4e052443283591912233c26280b304be22741038397130906de01283ab005207ac00882e5036e080611981af05e106de591890b058e010a055c8951132134c40b405d97ba260c56f8a8d20e62c82014c05d00ca00a417d8215004a00c409a80ab0ae60ea44fa814b035e227431c821709e6197a09bc21705dd04d665f825080bb06bc02e4029806200a409a40738dce0d8a02ec21704e9010e039822a805300c40858025008601742538028821706bc0858aad1876272c598405d80620b94008808102c6046c02e8075026e15cc05584a90a5104de008828707520eac4578529030e009a02ec0310022058c115805d07d214a40a183ab0a1d010e018802505ca046c329862b026e19642d48043045635441ef84250ae602ac3d84043835e010c18f832e82d702ac4f487b109520516167814e826f009401882e5023604dc008811902421ca44de8b2b05c215c209bc0111596242a08dc20f1eaa0942080c28d110d010e44b8c6c804b00c408d802500ca010c81482250446087408081af026e05ac18381a30c32188403b80230ffd04de814804b023e01dc64287eb012a131c212814517062ed41008be0820301940218223043a0404183875713d23202080c03100ca010c1128223043a06bc55c902900960bf403b80b70172225c642810106760c740db8207026e162444c420794fa2c4c19c8bb6826f0e4c10341018ae606bc2ab821b0fae093433b81370201086e19783c90495081e58d88988087010c2428318836f1d3c598404395720c6410381eb1416019417e81af006218ac11b8577092619dc18a83530fae2c7c0218c75063e0dbc10d8593036d0c7e11982f0862b0c642bb820703d6282c11b849300ca0bf4018862b0ca61e6c11582b904a209a46b142d9983a2cfa10dc7730aea086c2c48b43157e33fc626421b97ee1ad45d4420d818a0b64456420780622ae401283190aee083410383150759083618c803100ca2ae42bb8677041a0d4c0218583046e18ac17e81210926086a106c31900ca2ae42bb858300220c6410684930242019418082e50ca618ac2bb821b8f3608ac2ae8658826f04dc10d431d80e20a7442b431995720c5e2638236862b112439a410b821630da178c895042e1e8444342e193d2053a10bc895113216bc44e4213913234c441a408d910e0e544324025804a1324046418183021f4a046c00907f611b2012c0650062085c1128223043a009424282e120520234183875702d627a4552408d899625e40ab87c506a640a48138071011a399c7258e970e3a37b2012c03100ca085c11182e1004a084c18384c913e5084e17081ad0f8a0d4c025807709920fec0ee82130fae1eb443e421386a601c431982131db50b863158011009601dc1708561023e25e42658325035e0a9a170c0f3016a053c48584c91a0904062c98100842f132410b42d194c2306a10bc23715710836032835500223f243158217041a) (ReplayFast.packedGroup 6 0x42c2e784d480cf019c09dc1290012050c0048029023e12e408181af0276077c17a413b91323da45de8bdd1722146c5eb4129801200a408f81af02060c040f681fd039903d60b189f6817b03d47b480bc81eb297459c8ad109762a8459f40bd951a2f744c1907315bd00a600481af005207ac0fe80bd090a06aa05ec009005207ac18382e90c3200440128031013f027c5c64029801200a40a181ec813f050404bc619186102162a58d3b0a5e30fa014c1af00520512041c7b5110d00a6004802500520b94008813b03c6087c04190bf0bf20cbc5ac90211405020e014801103e6019e0eb80248053002401280310052078c0f981f10446027c016873d00ce0c5c1614067841e0fac29083e5061e1b140628bb880530094183861905d22e32004c025035e021404b818b010602f403381db001206ac17e81eb004a18ac0a4812900520cbc1a681a114c210b40b6822b018e100c07a41a1834206cc1f241a188ee193c16780f50cce071a094c47703d600943098243048a05b406384ad14c103d616783570a020b1a033c1af010a02f40ed81ab035e00940428097031602f40ed800901060bf40f5803100ce2c7c09681b3005e04a40d0826d1236226441a885701ea073c14e41a180520f92094c1cb044e184c0b6809c817b020c0c582fd010a07ac0128031017a052409481d30ea210b40b681a913ed04a6539864f087e13e416784bf0366083205ec025015f00c40da4083835e020c0a24009801206c444c40838316040c042809703d600940d781ef017a04a444c8887034215ec0dc80af0466129c04140bd83de00940c582fd010a025c0f581af006218ac03381191e8a06f41758479085a0b445a482a304d208ac00482c300ee02e420480bd0a5a215c2a38886837b00940c58085012e07ac01881bd172e00940d781ef0586215c4478ee3110d06f61498743037a17645dc84ff16ca031c13980e51a6907be04281db8b4a14220d8c2c309920fec7838efa8253131c094418b810a07ac01281af060e18840f7818b064e33dc0d5418b810a07ac0d783070c4207bc16d8887102e223c438863d143904be108839d09d904a600482c3012a06ec7774085804a00c4094818b03b60c0417e812f010a08640e9842d026e242c025822b05aa114453385010a4e13141f581b10585086604281db020606bc0c58031004a080c27c90a502ba083616181b793ee409c2bb4085825e076c17e8301010a074c04640858062076c0ef8103035e062c0db8025010a2e5c101408585861fa442b888f110e1f4c042857f0f01076e0c581af025e00440e8820d03b5083e5ec8526841b06bc67b820b90ae21c46b48894825f06bc0c58031004a05a409781b593ee13e43a18bc909c20af453f418b804a28ac094c18b036a0a541fa82fd035e06dc01888990fd2205c41a8857111e219444a87d302520ab429984691f5602142168361061a0c2c6da41b5835e062c0da82079132215c447886509f6221a0dac1af006207cc0088128831700943158b270316048408c83010369080e0f2883483db06bc018812883cb1fa442b87d30eba21f2086c10d1131062e012862b03162c9a0eec011029627d20e7cb3b111d06de88689f91aa20284051822b016e0084108418b83e6062a057c1ed0a6206dc5be80af0bd62e420dcc887037222620e6c85710ca1d9444341b983da06dc3d085ad16f906de86d82ae836317bc1d883c482d72d0c598816b1671051643e813590ae21c47c08894825f20d443e87d301ea3d8a094c8250fd2205c41a9073112904364c880f5904a0ccc40b40bf8ece37e205ec15d0719009e57880bc804b009c01280f5035e02fc0f585a1104a2cb440b40bf835e009c018812e808706bc4124027804e00943298956804f0b940128043004e07cc2474027808612140128043010218ac01382e50ca600c405f8b3d094e0434101844d0a45043601280430c56194c040803100ca009c05f8b3d094e0254085c5f921760fa429187c708921142057cd5d09220e5c5ca4043804e00c402182e504060314061820d088e113409a802b028a074a021c025015e445c01382e50062010c08584bf0361042e0d7889d0216223c28f8abb0bb63ee205fc1af186630b45568c3b02522cc2021c065004a010c0db8010808702bc01382e5004a01940188301052a10b41068042815f019401290bb017e06dc012802705ca194c01881b903a602bc11582c10c86043412881cd147502fe0328025036e019401880252176009c17281b903a602bc11582c104a20734017802b004202fc3218b2a817f06bc05f40af8c2602ba0dcc42d041a04dc42e411b88f20734046410d8f8e254c0e441019a062d1416740bf829e030c2068100811b04dc0fb40278ca600943159065004e009401882e50236020405f85cb0b9202345b740bf804a009c01882e5023615cc05f91170756279c09d80c6817f009401882e50236009c03281b701020b940088ccd02c6131c292808d828613ba013c02509a202340128b9905ca194c018811b004e172c2e48251197e08cc1258043005e285420380bf172e429425f8d05047902fe0d780bf021a0b3c0a481dd04e104360d781b9113a18e4086402780620b9408d808d004a2e6403291170ae6009c1d585f90362087c25f8042804f00940328027036f087c2fc40278062)) (q (ReplayFast.packedGroup 6 0x38c473a8155019201543868709133a004c001806882db055403a8e74800339d473c843302aa032403c80011c3a015c0bb86d102d9000673a8e790866055406480b9016e000471880e50cfe35c4735803500d21a3c3608075979a39ea000c0791cea39e42198155016e062c0098055000235c40738e6b00ea39cc043818f84a6096c12b8e4d197e39a203ac0551ae201d433b418b82aa39d4064816d8e1205ae22e8169882e39ba0b0ce77079639ba0aec0571c39056e6ff813f1ce5055673a8e7b079a39ba0a5ce751ce20f0473d4145a05e05bc0a0cd1f1c3904fe0ab80f3210104ee3578d70826f06bc59f8abb06662c02078cec70a8638aa05ec1af0df9024e27c85a70c1e1824462866f030a0a9405e809311ce27dc0748276817f03c409b4007800e02fa09bc0090fe904ce2f1845e825f0204126412d97ea0f92094c009063504863f4823b1049047e20b8f290389046e21784110e2504661dc833e822b00ec0348b5301a638ca086cb4b0fd1040642681011e3d042e51288988203187c0fd8b4881431fa442b81270dfa028446187d2800f001c3b3825b1c0103d6098877081e328e42bd8a2e817b2d8406340af8a0217447f640a9a14a12fc78f8b930a560e247c28424814f1b34399409f8d0e01b204bc62908ee1b8426b40959fb60922047c0db0ef902361bf82088117013c522403987aa00e2043c0d10115020e0418cf6810b039c13d4083826204b2039c64f18ea15dc1f282c2805300a43f440678c1a21c2032c1371e310146028826e809b0d24508403199ee079a014c4b10fc100961d18de280230d2c0a64009812a00a40a1862b012a194c00480250c820b940088029050e189408a811f035e12046358c910062342c50c8a2d009a131403289b300cd01965c483e6809b190439c84d503d2131a018c095010218ac04a82e5001219043298c9111823d1402681f30061013604a80090c563d1446087630063276c2d44029806206bc00480250c820044014804d00ca040c0b0808480cb0024320804d0bde0254462834f0296139c4fa807513ee03a42c2404d812a0b94004808f023208e2014c09500220024012826703ed004600480250c82025417286530c5625f40088215009a00a409f89f518d6324413c404d812a00440f881e30012177c29d81dc805300c40d78029009a02cc3e9883510fa273c438404d835e02540088009004a07ac01888c105ba0cc44c94029817a0252004c009009a18ac3b5804d001200a42d384968053013401480a7035e00241f18886805300a43158065004900a60788025001201cc01881af009a0b94041802909f2242c027842513ee0ffc0c782930bb219c439588348107029c0398031035e0094026801103a2020c5988b391a1a2d0a041c011113202bc8628233197e0a7c33884e309f2025c69f887080e700c40d780a7010605ac0438331132201ca043c083009a02f4081804d218a08cc01881af013e056c04388b08107009402682e50012020c0f180a914c202342008280815302a4041c025009a0024053801101060b0c07a8101036d03d6008802505ca194c08d8479011a091c0ef80f50a56149c3338a3a81eb07dc0618187173d0176059805c81e300c40d787e90fa620d444c87a310f902f600880a98ee2126423d89f4814f00246248024812f2f5c5ee8533012d027e3738bdf12e2176a04bcbd717c2258c5ee404d809a009204ac031035e20d441286f5102d02164838d0f1229020e25f80a8809b18ac026806595b20022026c031001206bc315864f18b2013202ecf6910c9013608688348013002403281af001201741728d0b0cfa07cc02686530c561a7c0408f45110e16a44e28b3c80bb0024032804d001201747d981eb104e06bc51381030399017604181f303a2021402e4091878e0b0a02ec1af006201340048887131202cc02e4083810a06bc004804d104e02cc0858082810b18ac0268f45001206bc018809703c607cc0f885a9013e047c08a82ff020625fc0e8864f010a03d405e84a70a460fac11085f90cca04cc1f04085812a029c2638e87010a024204fc3050c320ba404f40978012013401883090606045404b408782b641fc494404d80120194043800905ae0132043c009009a25f41728d0b020606bc01882030012013433e81f303e2078c0788031033613e40ae80870a4e3cfc1e340f1809a002433e81e305ca342c046897c815f0cc44c8404d8012013403240a783761e0a02ec1e102aa0e5c02e409181e230ca033c2c312f21304153404d812200240d7803100ce013405780a703d60642057c1af001200c405381f9040d029e0818202809b02440188067035e040c0268b11040501360d78009012201340188067025a00bc58f847d0806029c0f58d0b0c3204bc11482c70a6e140c33540a7820607940b54091809a06bc0338cf70166020c0048cee80cf02bc026c04d035e0512026c1af009a029c0048121052a02440f580670bd904860d780a700123ecc048404d801204a40f58d0b1f66188c0908f1f009904a605381688217002423940a7801211f2026c2e70099019e02580a680530a540464009835e00240148301023e04a403381ab03fa0202033c129001200a408f8301035e18ac03381fd1156081a033c13b004a18ac00481290052047c32781af00ce221c59e84a7012a) (ReplayFast.packedGroup 6 0x3fe2a28107021903f673a8483000233ec67e84931cde03f420780ff1ae200647388e7b022a03740e28455023e04cc15a8228826700042418e75092639bc26480fd081e03fc6b880191cf639c406e81c5022a047c2cf873e81bb0df437c8fff0d421c348458e4d044239ac06e85e90231047e0588b4f110d04562d18bfd144e21b2058c57d016103fe07f8cfb19fa035c01d8b530d0e1a3c35086c114660e641cf8e7106f60dfc7398e7b154603ac2a28e7d1c9a31dc2b38680821319dc73940ff80020ee41e78e71003235c207ece751cde000473d80fd082e08046e140fd8036215a07dc5050f6e39e2073c4a1093a38748198e7881c3128470e40df893e387206ac49d1ce10146028822c8193059471840b585122db2056cb5d045d029e09c8e1c814b128c70e408f893e39da03dc299088e2b3a03ac0d117420222037c3cd1cf5017e21a84331cfa280473c403f977e39e201ac4170679000e0048126800300fc0ab8e75000639e42198001016a03fc194814d1cda0cb40bc8e69006a370c06f80e301c235c47358e3101aa145c1af86a3033100d6000803f02ae03fc05a814d065a39a403d83291cda0a240018e7902f200d46b880e51c6205640478dfe806b39d40018e790866055401a871e807f00fc6e1806f1c6203a473580e51ae2055402f870080df00fc6e18e75000639e421981550192145c737806b882e278c4c0403f9a3e39d40018e7901c238c428b80df0192387415b86bf133a00fa001ce6f02aa01bc03a8d71022a1a143668003000239d405a80ff029e43240354095899a423203ac00300de38c400080b501be370c03a81591bfe2b84047c04b05d901d60018001065239d406f8dc31cde260434b86a301ce39ac000806f1c6201d406486751cd9000e0ab8e6f1cea023c6b88c5f0005023e0ab8e6f000201bc71880750c4218640aa8e75019202d467d8cfd01ce037c7358dc30082105c4c0805f0d2e1a6434d86a30dca1b043588e7d059639b41af8283032e0acc22980fd02ba19ea03ac17102de39b407d8e1c80df39bc05a80b701722d6c6e18e75082e2d9473580e51ae2055402f86fa80d71334035405f8002188430c8623016e33ec129825700bd01ae8468e7280bf0254734403f9ae205541914001800601d405c8001016e00fc7188b651cd6017c6b88155031e1bea01fce6f00be35c401f8e77006a0554145868f0d821a1c80d8e750a32000405a84171302046c83e815a80bf00fc73b800102aa39d406480b501be03946e18e310a3239bc20b805f02ae05646ff813f03ee39cc266842f014e423202fc0df1b8639d47378417007e39dc0728e310a32039c73581550192260434d86c100de119201fc0011cea032402f8e7100b610c40478dc3007e039c0728e6b1c6239bc20b8041014a39b473d85e902321c343858fff0e06406c0e2810908aa133403540a581ca38c40738e6b00f2055473a80c9050605c40378ae6807f023c6e18e7500be39c42188001017202dc6b880a51c622d94735803f011e01d46e140a59b8635c473a84a702aa02b434a80a51cdd042606480b520fa022435b815a814b1abc34386a1006a105c83e8f691465023e0aa80df01c235c471883231cea000402f8e7101c238c40718e6b0862055406480b90d0a1a3434786cf0dca1b0404784630a2239ec3838e6d014a196c3348e7d08aa1712047c0e31cd601bc73a405f80be000e0018dc280bf33f467d80b9000239ec73781551cea032420b805f1cd6039c6b8810901d639f40478aa30cf239cc3328a890bc23c92075c4350265023e7378e75082e00040aa80c919f633f463a83891ce610bc22e851109b63d1a02fc0011cde39d420b807f19fa33ec05c8e7b02aa0aa42f4808f07be35c4075803f0a423cbc02f84351ce639f455184d918e9023e5a2829b108e159c2fc403f82aa39d40648e7b0d5e17a46954001800239d473c85171c620394074822e800339e40008e710006370c01f8e3101ca35c401a8e7508660554571807582d239d201fc07900b639d42198155019205cc01f808f200602b46b880e700de39aa01fc0751cea10cc08f8d7101ce39ac141827f1cda39a40b6870b203639d40b4803f1c9a06fc1958afe823f39d42198155019202b4386816a821302b438640759cfa01d473580e71ae203a4718805b02aa39d4084811f02a216c208fce750866055406485b7023e39ba056c1550159042671880791cea05540098685027501d603c805b1cea10cc0aa80c9050a10f438486d102ee0502037c5e91cf5000e07180df045d000673a8e79086600046e180df01c635c4735816d0e1a267403a40019cf239d4219815500021a5434d899d0d8205b473580e70275000673c8001000639cc1c1806f1ae2039c0728e6b1c620a1413f8e7d1cd21e7c207803f20fa39346ff80f3037e04220a8c70d015b2674357406f800639cc0568e75086605540648cfb19fa01bc342868f0e321b0422e8463081e101426684f50b722a8c73e84df18e901be0aa86ae800739d4219815500061c34385899d0e06406c0378e6b01c6039c09d8dc280df39d4141827f1cda39a40378dc31cde42344c084cd02ae0542037c15501be01bc6b8407596a639ba001c1551cea032422e84131b86038c03a8e6a800339d473c843302aa00046e180df01c6038473580751ae2))) (q (q (ReplayFast.packedGroup 6 0xdfc0018dff09120114801902f195e1ab437890110d760e6420784151b86012464989df02ae094c0288ac71cd600546a982411cd100ee02a83d301a63e5c01d4019802639dc73a80011cf22d3473e816101b60064738800f1ce60e0473d85e31a463ffc38683be803300045a68e7d031a003c7398449018e2d8c14b8e691cd6179c0468e6e8027006473c80130295006673c800f1ce6004c7388437070200647378047007e1c2c02083a500b601f473a80db151205142f0855704fa16dc73e844d0bb1011e7378019001e39cc0098e71086e000c6ff85111cea036c208802908ba35c4385901b20fa023a020c019001e39cc0098e71070210dc37c8fff0e1a00fc2888e7501b6104422e403f800637fc022800f1ce639d401ec6a10e061044846839b099a15041618504803300640018dff1cde01141db800f1ce6004c7388381086e144473a80db082211743868fff0de239ec0e2839b0aae150405889a901fd00d60c38b728033004c737800f1ce639d420880db1ce239ec0c3801902321c343858fff0e0607148468455099a1e2a00cc0010bd2178c7358a6d1cf9004e0078e731cde39d400983df1ae200a45a985110d0a1b3404a4013800611241d683850992126400c400f800637fc01a8e31001e01a46e1400f802642b401a8e311cea036c73c843302e6145c007819502ae324c6b8803d008e39c201ece75013a39ba007ce6f001e1afc4ce8b531ae200f40c48e70807b011c73c4035800200d47388443139a39d401e80351ce2110c09c8e1d1cde35c45a9899d018239d46b880d700aa00040568e6d02ea08bc02f8b6717de39a201ac0a7006a003a01ec03d1b8639bc0078001009201dc1db83df1ce239ec1be8431007e03741d28455088e00cc73680411cd617a41418a7b04a64072020c00100f62804052403f807a370c024840f0d1500f600781391c3a018c73c8177000637fc02b80791cde01140008e7501a2128c2198e71088619dc4e683b707be09f47cb806c806b128c0318e788027108467d8cfd0cb1003e73b800f1cf2004c70e84a1177e39c2009c00f15b639e2007ce75007e370c73b803500820594718849f1c3a060c73780db0a2605cc0ca86bf0d5a1aec1f680031bfe0004563800b001e00f40738012808300d473b80031bfe39bc24d84890f9100d601f8dc307da39d401a8e770a2610cc0018dff02ae324c2078e6f09120f2c020845d0e1a1bac0d784bc808339d473b815707da00d406d8e310196037a01acd7101ae00d201fc0031bfe00fc0348e30807f0fb406a80411cf239dc01f8e71002e055c07c80e0807f0fb406a8041007d035606a8e77002e055c0658e1d093e00fa06ace711cee005c0ab80e1019703e42918f2c80eb000c6ff806982b2005a020cd71019600d601a8e72807b39cc22180d4806b39dc01a867701a900d66b88e771cea0f640018dff006e01a424f8e1d03061a3c360851308660fa40208e7a802f39d4737806f1cea39bc4c086950d5a317c6b880031bfe00f406c8e77002e120c01a811100ea39c41ef8019098501d64c086950de23ffc348841700f2016c03a837d038a0e6c33981d51a1900d60018dff01de050200bc9810d2a1ab4068803d006a005c08940d993021a5435680d109122b1c00b803480eb10c403a40cd89ca39e203ac417077201d2028c0d90ce9011e2518140808300042318bcd0bc639ac0238e7c803339d47378019008203340288433030e39e2028ce7b1cea35c45a9868f0d8214441e78713179a103c20b8e6b00a2370a066c0c3000230f2020c0191cde144473a80410a4239e4219809d1ae20f7c263409d96a600a43478e730d821b743894041803239bc2888e75000238c4020809d1ae201545a980290d0a39cc22180c704fa2efc73c80130f721d1204ec3df0cee05047378e751ce61044217807d01b614440018dff0002015c0b780cd1b8624c40ab82b715da1af4361827d0e061b0406383f908c2112c2d98e7c811f40a46e14041835e2192014cb531a6e046a00cce6f1cee000c6ff84891cf6006c4324003805201040018e1d02fa14aa001c019008203dc0e48002811339dc035c3d11cf5014e02580090245006600c8e790082023a00cc0410032322484881c9024e0494029867c807700ec14540419cde39d4044809d000200a400c80411ae201ac2178108813b00040148019008235c47388e75086201ac7374089805212fc001c019000501ae00c80290a2202745a98d370e25010650984bf0005006607d8e6f0032034473a401982ae00a42888001008239dc0448019142639d473883b7086201aa044c1571ae2317c73a4041828201040ab80290a22128424f8e711cf2058c71882b70d7a406c044840f082a404c73940e784fa031a036c06d1ae100a60738e77005202ca04ac44901da061c73980950a0d0276000840f082e02746e140fb82ce370a073c029098902960528e78805303ec6b88e7501fa39dc01480e71ce239bc682808b16a61a3c360811b021103ee01480011425039e07e80e71ced00a607e802901f503fe42888570afa214a07dce771cea39bc68283e1080a39cc208884f011714642898e311e9639e2014ce7b01fa39dc73a8cfb039234141a28b25169203ec73783eb0012290482d802901fe393411081bf1cd639a42f482571b86022c71885b50db5) (ReplayFast.packedGroup 6 0x3cc0048001096e00341938123024e012c314847700e5003616f8000800703a44fb400193ee00040b1800101e629fc00080090cba13e4001861709c22a8c000800901e6014c003831b024e12fc1e3800b835e2122001c0010012001c00588c50e86049c5e185d88003001c00181af09f20024447800d02fe006c46280110c2e138400e8aa306a20a8418d8a810001006e006817f0012001c00185cd054a280c5ae80e504090046004800709f2231430b84e11546347c18d80f0801b002400184f90cde19c401486170b9a173c270819d003a29fc01690cb080d000e0088003001a13e4337861709c22a8c01e84f90ce219bc30b84e1088e273413e800702f606bc0308d1f07da16ac00484cd035200e418d8143003e3a8c188801b026d007e0008059019e196c288801f1c4636dc70f843300f205e436b401f89462b14409801b9f4a2ab2006c00309f219bc30b8d1f09c22a8c0048011000e068c072831b0122429405e89a4800700f400180b701ca007a001c17f000e000c152801b06a1000e0bf8011007a00ac150834d000e002418d822f09f20024003831b118a185c68f84e1154608a4001894903a2223c00689ad004d00ae27c80070056031a01ec00701d200a46a0817f003500a607484f90cde19c430b829909c2111c4e640118e5a001c27c801109c205ec30b8235001623140a18bb2802313e400880070ce206bc4478aa300120c6c015802901ca273415080028073059424a402999ee00a2015c0c50e86050c5dc402989f2148c55183e5098d004639684470022176200fc009000e0812008c0b70016001c30a80c10b560fb4008801b828606a2008c1af111e00242a881d11f7e00e2003c4f90256004400d89f7034a067c50681a718f6031c337867105320a7c004861718fa29fc015801f005a026c2038523005202a435c81ff017a001c0d787e880531264263401b93ee02bc06180c509f204ac0d28c7b088e110c3388a7f1a3e0dac1b6802b003e0e7400d8f3f0d25004627c812b1652004401e8c8f09c200a406180af088e110c54c814d13ee19c4004802b06d60e7404184c700370f944a480030036223a014cb29005200f6095809315b100a627c812b00221384203802d020a0532008c61708fe00443374017805214aa009c01709a2298c44a8a630012004c08684bf10fa011453180090026221c0208017135203d41f6803d024232d2022c0150a3a04d2009c01704d641d4009404194c612fc43e8017008220f444e82c90eaa2382020c4bf14c6005c004810f002a04344d682e31049005e5318899097e21f400b88870082011427184eb059e22741f688951f4a16ac2d68fed111d01160208a63002e011467b81030012005408682f8808b298c25f887d1132129c0228f9f10ad0116531862915b202aa020ca6310e2298c25f901910f9005e53184bf10fa2264253804110e211c42728f9f10ae005c267404194c633dc081803f902e002478d8014807b00cc259402f894e3414253803d005e18a4824849b022e00fc05d402f894e0d143149049007e129c24d811d022e2da40e4802f0c2e102c5bd403f868e02046068375057e135201ec4a7068a126c68281c90262290430f8623004207ec02781af081601941278895006a00ec0908dc48077019c44a4039835e1fe44d68b00806f26b4412403590ae2b943e940338b3e26a432884dd0cb218ac00e4029834e067c02682b1018d006637e8c26802f0fb47a94015835e1ff2009cd0104421674828873f070e04b2007cb07013100363ac80be801713e446282a50cdd000e0098a810a2900067378015076e000c6ff80131ae200dc04f80031bfe003473b8489002635c40078e7306fe005401b83b71cf600e4726800b1c6200043508399081e10546e181651fc1003600a83b7000637fc0098d71006e00340058e31001e39cc03e80011cea39ec73780d716a600a4208837f209e1a1434785450d9a1b04726908d0dbe03ac2668e6b1cfa099434e844b006639e473684e90169005673a800f1ce639bc1bf80031bfe004c6b88037079e2d4c01486850d0e1444366803d019a4232009c0131cee39d4006800f1ce6000c6ff8e6f008a0dfc1e5841109120e6438286f3099a1a9473d801b097a144404540139cea003400783df205239bc5d3842500de20e2006c00b1c6204e4738800b1c62000470e84a3094239e473b831302ae032400b8dc2801739bc03a8dc3001639d428b800f1ce610e40b98411005235c403780db08ba1c3c351819502ae24c2005c00f1ce6002c2178e74801739bc0098e7700d6005473e80191cda05c473c800f1ce601f40018dff0002002c6b8803701a6003401f400b9cf2005473e8001003239b401d800b0082003601a82888017004c73b800f1ce6000c6ff80570016387473a8e6f0912104400640419cf2005473e844d003239b40b880131cee003c739807d00021b5437280751b86012402081570136094c0c380c705320ed4735404182e2003c739807d0da21aec4878e74807f01547cb828a802b39bc0098e77001e39cc0018dff0912005402b800b1c3a00fc00684111ce900360078e7306fe000c6ff804507321bb437986cd001a0fdc08984cd02ae304a01fc013011100560098e7700d6004c73b80191cda005401dc0db1ce900560078e7300fa05c4148803b1ae2)) (q (ReplayFast.packedGroup 6 0x20d40e08004800f00140038003038220d2003c003106a001444382c5112a219400480152132215c17c8fbd0df900160008895001200543f480050016048412c800680172254004800f001604342cd85330ec6223a005c009002a002c008400f8012005400081d1000e074400e40058fd2225400281d1001e0484130400f83a2002e00480150002001e04086fd05f1001600480150fd2000444a80050102048400390a1110e312400582170b31002e44a8001010204842cf80130fd1001e44a8001000a0204090886510fa215c003800b001e277c2e08cb911321f9c8548886801f00040058895010204840048dbb021a0004001883513c2042c6e3400b810204bc12780c52161001e44a8001000a02040908009000e36fc6e2810d049e26e40858de6800f22540008005010204840038e5100020014003889501020484004810d0002000c41a8e8913c2042a003c081025e093c05b8902800b1fa400486fd024e006400280070142028c4fc80b90046101c6fe82551c11001e00486fd000e003a002c00900321fa4002800b0842004e130889500121e64086400b8012049c37e8dfd000f155408640058012049c37e80a1014602dc05c80210046092c2038e0480030024013801f0062000401d80050fd200d400386fd024e028400c80b70172028c0718409004238246fe824b04aa3812003c0070e5a2264018801f000a00d4000803b10ae004c5c9800b08ae106a009c003106a001c0048001003e00f4017803111f6001401a803b004e2c540988de90026002c3b1888f07620092003c009003e00c400088fb000a00d401d8857004e221c086841d1b7e2c540164005803e000401d887110ae00c40138003106a22540038005110e14c400d85a1113200ac009803d002e223c2d68e4480571c94005401b82a631ca002c5a5020210fc490861b000a07ec015400780621f4c004801510ca1e4c40b40018012000444c872d000e13440864007800222643968887001200c400f8857112a426443280830eee006c009877900150006000889d0ca2007c42b80310fa6002400a88950b5e00cc21f88870a62108c0e1800710c900ce018801f006a1f4c00480151996057c432810319ed00c60018835112a002400a8029149604f40a1804312721fa415d86ff1fd500a6105801f804e000c41a8009002a007c57987e90062221c1f180288063009c2aa401f8012005400f8f1b102d007e004801502061bf40188887003e010c7c187e902a6314a00fc8950206002437e8031110e14c40208629088a1e5c086801f0a9100b61c98b931091009e00480270029003e00482f90029000e0078871112a000c443853100120054238895d102d000e001872d113100a67c180428007225400480150052221c019802d0fd204341568003134e1f4c1f18042806700a444385e1112a003c438885700763e942d582170b5a223c58e8fec805b00fc0818009112a169c01488870bc200b437e86290082007c3248f45113900b60048049002900a601486b300522254007803b1f820112014c8950052010c0908f0f102d00a63f482ad0bc2002400a835d005a215c019821304ba0cc4119802905e500ce0e88554805b1fa444a800f10e20fbc7e0888f0f22002400a85e106ba084c19882f31e1208cc014c2db065d009e0e88046803b010c0048028801f00cc44e800f003a00e443280370086002400a804b13ca1f4a00ec033004e2272007c033113a003c000802c801f002400a8033113a000401b8043001e221c40b842b003900e600080b2806f003c4438895006e10ac3f44037801224e400a400f801e00cc44e80010a8200e2007c033113a003c013c001001b0034682400f8a82002400a80270096010c01b81d1001e0432025c033113a00040048015010201260a38816804f0024019889d00020d740948026806700cc44c88950b7e205a022ca19111d00ce3968045008600cc42b86510012005444380490fd2050c3e981c30b222192024c887001200540ec80478d8e205a022c33500123eb400a4027824e06b40c080268083004c24d403d912a215c43884f30d6900e643e8857110e00b446e8864805b21f40068d05026900ae814808500ed00a64d68014804f1bf46f8401f80e2002a00ec0810dfa3c6a00dcc89039100464d68042801b004c26440078cbe138c537859480070764156826305f2056483f4001802233dc0d7800d0012006c37e8007000212dc27c823f0562174c001818513ee031c072800d064e004400486510636113c64d80728037006c001860f088a0004320800703e9006e00d8003081e00340088009000212dc2e984f914e60ac4288801d0292031c4fb8b5b01ca1bf42638e111ada383c1db85c316a90076233800d0012001c00184f9000229cc2538ff10ca2113c00e86fd004e007c3d48982804f1234503401f803e0bdc0ec87a917a1007e3d48ade803b23a447889291192249448e88b1055a07644d3401b8012001c18d40038036000415884b70ba613e411f8185018e000c003800d035e34743208651012e00440048a730a2227dc5ad80e50dfa0c6c00c84c71c1a35b47018e071c1e0edc2e18257010d006e00084f9047e19040068007030a08d40d78651012e1b8419380110012193437e89591935004600082df0002004429a80090c820c9c59581268023) (q (ReplayFast.packedGroup 2 0xe00188950002020409080430012330400a400380060014359842b00750016002800307da28b2002c88710ae000443288dd10f9000e00280071132000c0c98834800f001c1198005112a32d44b88045110d001e0018835000a2194000800703a20b340058887058a0fc41398857021601fc20f400b8006) (ReplayFast.packedGroup 0 0xd780030002003401440038012000c37e800100b9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31657 : (runProg 6 (evenMask 217) (s31657,get4 s31657 0) p31657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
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
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h91 h94 h98 h104 h107 h110 h116 h117 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s31657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,Z5377,Z917,Z917⟩,⟨Z1902,Z5831,Z1902,Z1902⟩,⟨(R u57 Z2945 57),Z7107,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z263,(R (R Z4889 u12 12) u76 76),Z263,Z263⟩,⟨(R u7 Z1135 7),(R Z5465 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u107 107),Z6068,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3326,Z7627,Z3326,Z3326⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z5016,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1328,(R (R Z5582 u117 117) u124 124),Z1328,Z1328⟩,⟨Z2441,Z6424,Z2441,Z2441⟩,⟨Z3661,Z7850,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z740 71),(R Z5273 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R (R Z5703 u117 117) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2671,(R (R Z6858 u98 98) u104 104),Z2671,Z2671⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1008 84),Z5403,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1960,(R Z5849 u117 117),Z1960,Z1960⟩,⟨(R u121 Z2962 121),(R Z7251 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4922 u91 91),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1172 71),(R (R Z5490 u91 91) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2198 43),Z6136,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3385,(R Z7737 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z486,(R Z5047 u117 117),Z486,Z486⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R Z5615 u124 124),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2487,(R Z6496 u28 28),Z2487,Z2487⟩,Z3799⟩,⟨⟨Z798,(R Z5305 u124 124),Z798,Z798⟩,⟨Z1765,Z5737,Z1765,Z1765⟩,⟨(R u126 Z2813 126),(R Z6891 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4843 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R Z5423 u91 91),Z1046,Z1046⟩,⟨(R u7 Z1997 7),(R Z5866 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3055 121),Z7458,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4945,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1215 84),(R Z5507 u91 91),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2289 u107 107) u124 124),Z6208,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨Z3472,(R (R Z7764 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u77 Z632 77),Z5207,(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1577,(R Z5649 u117 117),Z1577,Z1577⟩,⟨Z2560,(R Z6584 u104 104),Z2560,Z2560⟩,(R (R Z4027 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R Z5323 u91 91) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1824,Z5768,Z1824,Z1824⟩,⟨Z2842,Z6955,Z2842,Z2842⟩,(R (R (R Z4736 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5443 u91 91),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2054,Z5996,Z2054,Z2054⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7530 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z362 71),Z4972,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),Z5550,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2342 u110 110),(R Z6344 u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3547,(R (R Z7798 u98 98) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5241,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5685 u124 124),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2651,(R Z6688 u104 104),Z2651,Z2651⟩,Z4289⟩,⟨⟨(R u84 Z891 84),Z5356,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R Z5786 u124 124),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨Z2878,(R (R Z7014 u98 98) u116 116),Z2878,Z2878⟩,(R (R Z4777 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,Z5381,Z943,Z943⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5835 u124 124),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2949 121),Z7122,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z269,(R (R Z4893 u12 12) u76 76),Z269,Z269⟩,⟨(R u7 Z1143 7),(R (R Z5469 u91 91) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z6100,Z2151,Z2151⟩,⟨Z3353,(R Z7673 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z457,Z5020,Z457,Z457⟩,⟨(R Z1340 u94 94),Z5588,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2450 u107 107),(R Z6444 u116 116),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3689⟩,⟨⟨(R u71 Z748 71),(R Z5290 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z5710,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2678,Z6865,Z2678,Z2678⟩,(R Z4546 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4826 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5407,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z5853 u117 117),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7255 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4930,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,(R (R Z5495 u91 91) u117 117),Z1182,Z1182⟩,⟨(R u43 Z2243 43),(R Z6152 u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3412,(R (R Z7742 u28 28) u98 98),Z3412,Z3412⟩⟩,⟨⟨(R Z490 u76 76),(R Z5054 u124 124),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u77 Z1485 77),Z5631,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6516 u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3823⟩,⟨⟨(R Z805 u76 76),(R Z5309 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1794,(R Z5741 u124 124),Z1794,Z1794⟩,⟨(R Z2821 u117 117),Z6895,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4682⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4847 u12 12) u76 76) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1070 u69 69),(R (R Z5427 u91 91) u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2021 71),(R Z5870 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7483,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z334,(R Z4950 u124 124),Z334,Z334⟩,⟨(R u84 Z1221 84),Z5514,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),(R Z6228 u116 116),(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,⟨Z3498,(R (R Z7768 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u77 Z641 77),(R Z5214 u91 91),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1588,Z5653,Z1588,Z1588⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6608 u98 98),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4082⟩,⟨⟨(R u65 Z853 65),Z5333,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1828,Z5773,Z1828,Z1828⟩,⟨Z2857,Z6978,Z2857,Z2857⟩,(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4876 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1106,(R Z5448 u91 91),Z1106,Z1106⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6020,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3257,(R Z7568 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z368 71),(R Z4977 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1271 121),Z5566,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2405,(R Z6364 u28 28),Z2405,Z2405⟩,⟨Z3606,(R (R Z7809 u98 98) u104 104),Z3606,Z3606⟩⟩,⟨⟨Z689,Z5247,Z689,Z689⟩,⟨Z1637,Z5690,Z1637,Z1637⟩,⟨Z2657,(R Z6712 u116 116),Z2657,Z2657⟩,(R Z4299 u117 117)⟩,⟨⟨Z899,(R Z5361 u124 124),Z899,Z899⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5819 u117 117),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2897,Z7023,Z2897,Z2897⟩,(R (R (R Z4782 u12 12) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z969 u91 91),(R Z5395 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1925,(R Z5839 u117 117),Z1925,Z1925⟩,⟨(R u121 Z2953 121),(R Z7134 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z288,(R (R Z4897 u12 12) u76 76),Z288,Z288⟩,⟨(R u7 Z1149 7),(R Z5481 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6118,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3372,(R Z7696 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z461 u12 12),Z5036,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1358,(R Z5604 u117 117),Z1358,Z1358⟩,⟨Z2454,Z6460,Z2454,Z2454⟩,Z3694⟩,⟨⟨Z774,(R Z5294 u117 117),Z774,Z774⟩,⟨Z1723,(R Z5715 u124 124),Z1723,Z1723⟩,⟨(R Z2691 u20 20),Z6878,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z4565⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z4834 u12 12) u76 76) u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5411,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1984 7),(R Z5857 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),(R Z7413 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4935 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u20 20),(R (R Z5499 u91 91) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 Z2248 43),Z6176,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3422,(R (R Z7749 u28 28) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R Z514 u12 12),Z5197,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1553,(R Z5641 u124 124),Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R Z6536 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3866⟩,⟨⟨(R Z809 u76 76),(R Z5314 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1815 u107 107),(R (R Z5748 u117 117) u124 124),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2828,(R Z6899 u116 116),Z2828,Z2828⟩,(R Z4710 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4853 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5433 u91 91),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2036,Z5960,Z2036,Z2036⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7506,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4958 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1225 84),(R Z5519 u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),Z6304,(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3505,(R Z7785 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R (R Z5218 u91 91) u117 117),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R Z1600 u91 91),Z5665,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2610 u98 98) u116 116),(R Z6648 u116 116),(R (R Z2610 u98 98) u116 116),(R (R Z2610 u98 98) u116 116)⟩,(R Z4106 u117 117)⟩,⟨⟨Z864,Z5341,Z864,Z864⟩,⟨Z1832,(R Z5777 u124 124),Z1832,Z1832⟩,⟨Z2868,(R Z6992 u28 28),Z2868,Z2868⟩,(R (R (R Z4747 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z4881 u12 12) u76 76) u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1121,(R Z5454 u91 91),Z1121,Z1121⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6032,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R Z3261 u128 128),(R Z7590 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4989 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1296,Z5572,Z1296,Z1296⟩,⟨Z2411,Z6392,Z2411,Z2411⟩,⟨Z3635,(R Z7814 u98 98),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z713 7),Z5260,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5694 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2661 u116 116),(R Z6808 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4322 u91 91)⟩,⟨⟨(R u84 Z904 84),Z5367,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1883,Z5823,Z1883,Z1883⟩,⟨Z2908,(R Z7072 u28 28),Z2908,Z2908⟩,(R (R Z4789 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1001 84),(R Z5399 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5843 u117 117),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2957 121),Z7167,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z293,(R (R (R Z4901 u12 12) u76 76) u124 124),Z293,Z293⟩,⟨(R u71 Z1165 71),(R (R Z5486 u91 91) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2187 u98 98) u110 110),Z6128,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3378,Z7729,Z3378,Z3378⟩⟩,⟨⟨Z476,Z5042,Z476,Z476⟩,⟨(R u84 Z1431 84),Z5610,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2472,(R Z6476 u104 104),Z2472,Z2472⟩,Z3750⟩,⟨⟨(R Z783 u12 12),(R Z5301 u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1734,Z5732,Z1734,Z1734⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6887,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4838 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1030,(R Z5415 u124 124),Z1030,Z1030⟩,⟨(R u7 Z1992 7),Z5861,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7449 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4940,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1209 84),(R (R Z5503 u91 91) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2256,Z6192,Z2256,Z2256⟩,⟨Z3430,(R (R Z7754 u28 28) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5202,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1560,(R Z5645 u124 124),Z1560,Z1560⟩,⟨(R u121 Z2542 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5319 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,Z5761,Z1819,Z1819⟩,⟨Z2834,(R Z6912 u104 104),Z2834,Z2834⟩,(R Z4718 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4860 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z5438 u91 91),Z1082,Z1082⟩,⟨Z2044,Z5980,Z2044,Z2044⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z7522 u28 28),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4962 u91 91) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1232,Z5544,Z1232,Z1232⟩,⟨Z2332,Z6324,Z2332,Z2332⟩,⟨Z3521,Z7791,Z3521,Z3521⟩⟩,⟨⟨Z663,(R Z5231 u117 117),Z663,Z663⟩,⟨(R Z1604 u91 91),Z5669,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2619,(R Z6668 u116 116),Z2619,Z2619⟩,(R Z4246 u124 124)⟩,⟨⟨Z882,Z5346,Z882,Z882⟩,⟨Z1836,Z5782,Z1836,Z1836⟩,⟨(R Z2874 u117 117),(R (R Z6996 u28 28) u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R (R (R Z4769 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5460 u91 91) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2117 121),Z6052,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,(R Z7594 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z5008 u117 117),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5576,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2430,Z6408,Z2430,Z2430⟩,⟨Z3644,Z7837,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z725 7),Z5267,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5698 u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2665,(R Z6844 u28 28),Z2665,Z2665⟩,(R (R Z4362 u91 91) u124 124)⟩,⟨⟨Z908,Z5372,Z908,Z908⟩,⟨Z1894,Z5827,Z1894,Z1894⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7083,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R (R Z4795 u12 12) u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u20 20),(R Z5378 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1908,(R Z5832 u117 117),Z1908,Z1908⟩,⟨(R u57 Z2946 57),(R Z7108 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z265,(R (R (R Z4890 u12 12) u76 76) u117 117),Z265,Z265⟩,⟨(R u7 Z1137 7),(R Z5466 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z6080,Z2136,Z2136⟩,⟨Z3328,Z7639,Z3328,Z3328⟩⟩,⟨⟨Z440,(R Z5017 u117 117),Z440,Z440⟩,⟨(R Z1336 u94 94),(R Z5583 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2443,Z6428,Z2443,Z2443⟩,⟨Z3663,(R Z7851 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R Z5275 u124 124),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R u65 Z1698 65),(R Z5705 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,(R Z6859 u98 98),Z2672,Z2672⟩,(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4823 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1010 84),(R Z5404 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u110 110),(R Z5850 u124 124),(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z1971 u98 98) u104 104) u110 110)⟩,⟨(R u121 Z2963 121),(R (R Z7252 u28 28) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z298 u69 69),Z4924,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1174 71),(R Z5491 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2207 43),Z6144,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3386,(R Z7738 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z487 u76 76),(R Z5051 u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),Z5616,(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6500,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3800⟩,⟨⟨Z799,Z5306,Z799,Z799⟩,⟨(R u43 Z1773 43),Z5738,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u126 Z2815 126),Z6892,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4844 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1051,(R Z5424 u91 91),Z1051,Z1051⟩,⟨(R u71 Z2016 71),Z5867,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u124 124),(R (R Z7463 u98 98) u104 104),(R (R (R Z3069 u91 91) u107 107) u124 124),(R (R (R Z3069 u91 91) u107 107) u124 124)⟩⟩,⟨⟨(R u71 Z331 71),Z4946,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1217,(R (R Z5508 u91 91) u124 124),Z1217,Z1217⟩,⟨(R (R Z2290 u76 76) u107 107),Z6212,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3475,(R Z7765 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u77 Z635 77),(R Z5209 u91 91),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨Z1581,(R Z5650 u124 124),Z1581,Z1581⟩,⟨Z2564,Z6592,Z2564,Z2564⟩,(R (R (R Z4042 u12 12) u76 76) u124 124)⟩,⟨⟨(R u65 Z847 65),(R Z5324 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,Z5769,Z1825,Z1825⟩,⟨Z2848,(R Z6961 u28 28),Z2848,Z2848⟩,(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4865 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5444 u91 91),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2055,Z6004,Z2055,Z2055⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7535,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z363 71),Z4973,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1254 57),Z5559,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2401,Z6348,Z2401,Z2401⟩,⟨Z3548,(R (R Z7801 u98 98) u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u77 Z679 77),(R Z5243 u117 117),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5687,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2652,(R Z6704 u116 116),Z2652,Z2652⟩,Z4290⟩,⟨⟨(R u84 Z892 84),Z5357,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5788 u124 124),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2884,Z7016,Z2884,Z2884⟩,(R (R Z4778 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4805 u12 12) u76 76) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z944 84),Z5390,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5836,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2950 121),(R Z7130 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z270,(R (R (R Z4894 u12 12) u76 76) u117 117),Z270,Z270⟩,⟨(R u7 Z1145 7),(R Z5470 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6104,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3355,(R Z7688 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z458,(R Z5032 u117 117),Z458,Z458⟩,⟨Z1352,Z5598,Z1352,Z1352⟩,⟨Z2451,Z6448,Z2451,Z2451⟩,Z3690⟩,⟨⟨(R u71 Z749 71),Z5291,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z5711,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2680,(R Z6867 u116 116),Z2680,Z2680⟩,Z4561⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4828 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5408 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u110 110),Z5854,(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R (R Z1976 u98 98) u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7256 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4931,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1196,(R Z5496 u91 91),Z1196,Z1196⟩,⟨(R u43 Z2244 43),Z6158,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3413,(R (R (R Z7743 u28 28) u98 98) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z491,(R Z5193 u91 91),Z491,Z491⟩,⟨(R u77 Z1487 77),Z5632,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6524,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3824⟩,⟨⟨(R Z806 u76 76),(R Z5310 u124 124),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1797,Z5742,Z1797,Z1797⟩,⟨Z2825,(R Z6896 u104 104),Z2825,Z2825⟩,Z4690⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4848 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5429 u91 91) u124 124),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u71 Z2022 71),(R (R Z5871 u117 117) u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7484 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z335 7),Z4951,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,Z5515,Z1222,Z1222⟩,⟨(R (R Z2294 u76 76) u124 124),Z6232,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3500,(R Z7772 u98 98),Z3500,Z3500⟩⟩,⟨⟨(R u77 Z644 77),(R Z5215 u91 91),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1589,Z5656,Z1589,Z1589⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6632,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4094⟩,⟨⟨(R u65 Z854 65),Z5334,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1829,Z5774,Z1829,Z1829⟩,⟨Z2858,(R Z6982 u28 28),Z2858,Z2858⟩,(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4877 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,(R Z5449 u91 91),Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z6024 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3258 u128 128),(R Z7578 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z386 u104 104),Z4978,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1279 121),Z5567,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2407 43),Z6368,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3613,(R (R (R Z7810 u98 98) u104 104) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5250,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1638,(R Z5691 u124 124),Z1638,Z1638⟩,⟨Z2658,Z6713,Z2658,Z2658⟩,Z4303⟩,⟨⟨(R u84 Z901 84),Z5363,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z5820,(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7028 u104 104),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,(R (R Z4786 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z997 84),Z5396,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1928,Z5840,Z1928,Z1928⟩,⟨(R u121 Z2954 121),(R Z7158 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z289,(R (R (R Z4898 u12 12) u76 76) u117 117),Z289,Z289⟩,⟨(R u71 Z1158 71),(R Z5483 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2166,Z6120,Z2166,Z2166⟩,⟨Z3373,(R Z7703 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z462 u12 12),(R Z5038 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1360,(R Z5606 u124 124),Z1360,Z1360⟩,⟨Z2459,(R Z6464 u98 98),Z2459,Z2459⟩,Z3696⟩,⟨⟨(R Z779 u12 12),Z5295,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1724,Z5716,Z1724,Z1724⟩,⟨Z2735,(R Z6879 u116 116),Z2735,Z2735⟩,Z4566⟩⟩,⟨⟨⟨Z35,(R (R Z4835 u12 12) u76 76),Z35,Z35⟩,⟨Z1023,(R Z5412 u117 117),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R (R Z5858 u117 117) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7418 u104 104),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4936,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1206,(R Z5500 u91 91),Z1206,Z1206⟩,⟨(R u43 Z2250 43),Z6180,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3425,(R Z7750 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5198,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1554,Z5642,Z1554,Z1554⟩,⟨(R u57 Z2518 57),(R Z6544 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3868⟩,⟨⟨(R Z810 u76 76),(R Z5315 u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1816 u107 107),(R Z5749 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2829,Z6900,Z2829,Z2829⟩,(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4854 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z5435 u91 91),Z1076,Z1076⟩,⟨Z2038,Z5964,Z2038,Z2038⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7508,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4959 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1226 84),Z5520,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),Z6308,(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3506,(R Z7787 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R (R Z5220 u91 91) u124 124),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R Z1601 u91 91),Z5666,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2611 u98 98),Z6652,(R Z2611 u98 98),(R Z2611 u98 98)⟩,(R Z4107 u117 117)⟩,⟨⟨Z869,Z5342,Z869,Z869⟩,⟨Z1833,Z5778,Z1833,Z1833⟩,⟨Z2869,(R (R Z6993 u28 28) u98 98),Z2869,Z2869⟩,(R (R (R Z4749 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4882 u12 12) u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1123 u94 94),(R Z5457 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2100 57),Z6036,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3317,(R Z7591 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4990,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5573 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2413 43),(R Z6396 u116 116),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3637,(R Z7823 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u7 Z714 7),Z5261,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5695,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2662 u116 116),(R (R Z6840 u28 28) u98 98),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4330 u91 91)⟩,⟨⟨(R u84 Z905 84),Z5368,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1885,(R Z5824 u117 117),Z1885,Z1885⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7077 u104 104),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R (R Z4792 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4813 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1002 84),Z5400,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5845 u124 124),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2958 121),(R Z7205 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4902 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1167 71),(R Z5487 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2188 u98 98) u110 110),(R Z6130 u28 28),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨Z3380,(R Z7734 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z483,(R Z5043 u117 117),Z483,Z483⟩,⟨(R (R (R Z1443 u76 76) u91 91) u124 124),Z5611,(R (R (R Z1443 u76 76) u91 91) u124 124),(R (R (R Z1443 u76 76) u91 91) u124 124)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6484,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3754⟩,⟨⟨Z787,Z5302,Z787,Z787⟩,⟨Z1735,Z5733,Z1735,Z1735⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6888,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4581 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4839 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,(R Z5417 u124 124),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R Z5862 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),(R Z7452 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4941,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1210,(R (R (R Z5504 u91 91) u117 117) u124 124),Z1210,Z1210⟩,⟨Z2259,(R Z6196 u28 28),Z2259,Z2259⟩,⟨Z3469,(R (R Z7759 u28 28) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u77 Z628 77),Z5203,(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1562,Z5646,Z1562,Z1562⟩,⟨(R u121 Z2547 121),(R Z6568 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5320 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,(R Z5764 u117 117),Z1821,Z1821⟩,⟨Z2836,Z6947,Z2836,Z2836⟩,(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4861 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z5439 u91 91) u117 117),Z1088,Z1088⟩,⟨Z2047,Z5984,Z2047,Z2047⟩,⟨Z3211,(R (R Z7523 u28 28) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z343 7),(R Z4963 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R Z5547 u117 117),Z1235,Z1235⟩,⟨(R u77 Z2334 77),Z6328,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3524,(R Z7792 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),Z5234,(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R Z1605 u91 91),(R Z5670 u124 124),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2620,Z6672,Z2620,Z2620⟩,Z4249⟩,⟨⟨Z884,Z5347,Z884,Z884⟩,⟨Z1837,(R Z5783 u117 117),Z1837,Z1837⟩,⟨(R Z2875 u117 117),(R Z7000 u28 28),(R Z2875 u117 117),(R Z2875 u117 117)⟩,(R (R Z4771 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4886 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5461 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2119 121),Z6056,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,(R (R Z7595 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z427 65),(R Z5010 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,(R Z5577 u117 117),Z1316,Z1316⟩,⟨Z2431,(R Z6410 u28 28),Z2431,Z2431⟩,⟨Z3645,(R (R Z7844 u104 104) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z5270,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1659,Z5699,Z1659,Z1659⟩,⟨Z2667,(R (R Z6846 u28 28) u116 116),Z2667,Z2667⟩,(R Z4367 u91 91)⟩,⟨⟨Z909,Z5374,Z909,Z909⟩,⟨Z1897,(R Z5828 u117 117),Z1897,Z1897⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7084,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R (R Z4796 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4801 u12 12) u76 76) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u20 20),Z5379,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1919 u69 69),(R (R Z5833 u117 117) u124 124),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2947 57),Z7112,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z267,(R (R Z4891 u12 12) u76 76),Z267,Z267⟩,⟨(R u7 Z1139 7),(R Z5467 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2140,(R Z6084 u104 104),Z2140,Z2140⟩,⟨Z3351,(R Z7658 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z446,Z5018,Z446,Z446⟩,⟨(R Z1337 u94 94),(R Z5584 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2448 u107 107),(R Z6432 u104 104),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3665,(R Z7852 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),Z5276,(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R u65 Z1700 65),Z5706,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,(R (R Z6861 u98 98) u116 116),Z2674,Z2674⟩,Z4467⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4824 u12 12) u76 76) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1013 84),Z5405,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),Z5851,(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,⟨(R u121 Z2964 121),(R Z7253 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4926,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R (R Z5492 u91 91) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u43 Z2215 43) u171 171),Z6148,(R (R u43 Z2215 43) u171 171),(R (R u43 Z2215 43) u171 171)⟩,⟨Z3388,(R (R Z7739 u28 28) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5052 u117 117) u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),Z5626,(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6508,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3818⟩,⟨⟨Z800,(R Z5307 u117 117),Z800,Z800⟩,⟨Z1788,(R Z5739 u117 117),Z1788,Z1788⟩,⟨(R u126 Z2816 126),(R Z6893 u98 98),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1054,(R Z5425 u91 91),Z1054,Z1054⟩,⟨(R u71 Z2018 71),(R Z5868 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3079,(R Z7464 u98 98),Z3079,Z3079⟩⟩,⟨⟨(R u71 Z332 71),Z4947,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1219 84),Z5511,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),(R Z6216 u104 104),(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨Z3489,(R (R Z7766 u28 28) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u77 Z637 77),(R Z5211 u91 91),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1582,Z5651,Z1582,Z1582⟩,⟨Z2576,(R Z6596 u116 116),Z2576,Z2576⟩,(R (R (R Z4043 u12 12) u76 76) u124 124)⟩,⟨⟨(R u65 Z849 65),(R (R Z5325 u91 91) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1826,(R Z5770 u117 117),Z1826,Z1826⟩,⟨Z2850,Z6976,Z2850,Z2850⟩,(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4866 u12 12) u76 76) u124 124),Z141,Z141⟩,⟨Z1103,(R Z5446 u91 91),Z1103,Z1103⟩,⟨Z2056,Z6008,Z2056,Z2056⟩,⟨Z3254,Z7561,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z365 71),(R Z4975 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1268 121),(R Z5562 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u43 Z2402 43),Z6356,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3550,(R Z7804 u98 98),Z3550,Z3550⟩⟩,⟨⟨(R u77 Z680 77),(R Z5245 u124 124),(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5688,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2655,Z6706,Z2655,Z2655⟩,Z4291⟩,⟨⟨(R u84 Z894 84),Z5358,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5817,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2885,(R Z7017 u104 104),Z2885,Z2885⟩,(R (R Z4779 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z947 84),Z5391,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5837 u124 124),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2951 121),(R Z7131 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z271,(R (R Z4895 u12 12) u76 76),Z271,Z271⟩,⟨(R u7 Z1146 7),(R (R Z5471 u91 91) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6110,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3357,(R Z7691 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z459,(R Z5034 u124 124),Z459,Z459⟩,⟨Z1353,Z5601,Z1353,Z1353⟩,⟨(R Z2452 u107 107),Z6452,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3691⟩,⟨⟨(R u71 Z751 71),Z5292,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1706 u98 98),Z5712,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2683,(R Z6874 u104 104),Z2683,Z2683⟩,Z4562⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4832 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5409,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1977,(R Z5855 u124 124),Z1977,Z1977⟩,⟨Z3018,Z7287,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z314 7),Z4932,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1197,(R (R Z5497 u91 91) u124 124),Z1197,Z1197⟩,⟨(R u43 Z2245 43),Z6166,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3415,(R (R Z7744 u28 28) u98 98),Z3415,Z3415⟩⟩,⟨⟨(R Z492 u76 76),Z5195,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u77 Z1490 77),(R Z5634 u117 117),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2507,(R Z6528 u116 116),Z2507,Z2507⟩,Z3825⟩,⟨⟨(R Z807 u76 76),Z5311,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1813 u107 107),Z5744,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2826,Z6897,Z2826,Z2826⟩,(R Z4694 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4851 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5430 u91 91),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u71 Z2023 71),(R Z5872 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7491 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4955 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1223,Z5516,Z1223,Z1223⟩,⟨Z2295,Z6296,Z2295,Z2295⟩,⟨Z3501,(R Z7773 u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z5216 u91 91),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1594,(R Z5661 u124 124),Z1594,Z1594⟩,⟨(R (R Z2607 u98 98) u116 116),(R Z6636 u104 104),(R (R Z2607 u98 98) u116 116),(R (R Z2607 u98 98) u116 116)⟩,Z4098⟩,⟨⟨(R u65 Z856 65),(R Z5336 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1830,(R Z5775 u117 117),Z1830,Z1830⟩,⟨Z2859,Z6983,Z2859,Z2859⟩,(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z4879 u12 12) u76 76) u117 117),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1112,(R (R Z5450 u91 91) u117 117),Z1112,Z1112⟩,⟨(R u57 Z2091 57),Z6028,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3259 u128 128),(R Z7588 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z387,Z4981,Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z5568 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2408 43),Z6376,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3632,(R Z7812 u98 98),Z3632,Z3632⟩⟩,⟨⟨Z705,Z5253,Z705,Z705⟩,⟨Z1640,Z5692,Z1640,Z1640⟩,⟨Z2659,(R Z6738 u28 28),Z2659,Z2659⟩,(R Z4306 u124 124)⟩,⟨⟨(R u84 Z902 84),Z5365,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,(R Z5821 u124 124),Z1871,Z1871⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7032 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R (R Z4787 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z998 84),Z5397,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1931,(R Z5841 u124 124),Z1931,Z1931⟩,⟨(R u121 Z2955 121),(R Z7163 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z291,(R (R (R (R Z4899 u12 12) u76 76) u117 117) u124 124),Z291,Z291⟩,⟨(R u71 Z1161 71),(R (R Z5484 u91 91) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2183 u98 98) u110 110),Z6124,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z3375,(R Z7723 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z472,(R Z5040 u124 124),Z472,Z472⟩,⟨(R (R Z1363 u28 28) u155 155),Z5607,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2461,Z6468,Z2461,Z2461⟩,Z3727⟩,⟨⟨(R Z780 u12 12),(R Z5296 u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1726,(R Z5730 u124 124),Z1726,Z1726⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6884,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4567⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4836 u12 12) u76 76) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R (R Z5413 u117 117) u124 124),Z1025,Z1025⟩,⟨(R u7 Z1987 7),(R Z5859 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),(R Z7444 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4937 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1207 u20 20),(R (R Z5501 u91 91) u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2253,Z6184,Z2253,Z2253⟩,⟨Z3427,(R (R Z7752 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5200,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1557,(R Z5643 u117 117),Z1557,Z1557⟩,⟨(R u121 Z2535 121),(R Z6548 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3951⟩,⟨⟨Z811,(R Z5316 u91 91),Z811,Z811⟩,⟨(R Z1817 u107 107),(R Z5750 u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2830,Z6904,Z2830,Z2830⟩,(R (R Z4714 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R Z5436 u91 91),Z1077,Z1077⟩,⟨Z2041,Z5972,Z2041,Z2041⟩,⟨(R u126 Z3197 126),(R Z7512 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4960 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1227 84),(R Z5530 u124 124),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R Z6312 u28 28),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3517,(R Z7788 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R Z5221 u91 91),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R Z1602 u91 91),Z5667,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R Z2612 u98 98) u116 116),(R Z6656 u104 104),(R (R Z2612 u98 98) u116 116),(R (R Z2612 u98 98) u116 116)⟩,Z4215⟩,⟨⟨Z873,Z5344,Z873,Z873⟩,⟨Z1834,(R Z5779 u117 117),Z1834,Z1834⟩,⟨(R Z2872 u117 117),(R Z6994 u28 28),(R Z2872 u117 117),(R Z2872 u117 117)⟩,(R (R Z4750 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4883 u12 12) u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1124 u94 94),(R Z5458 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2102 57),Z6044,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3318,(R (R Z7592 u28 28) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z421 65),Z4992,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5574,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2425,Z6400,Z2425,Z2425⟩,⟨Z3641,(R (R Z7825 u104 104) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z722 7),(R Z5264 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5696 u124 124),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2663 u116 116),(R Z6841 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4338 u91 91)⟩,⟨⟨(R u84 Z906 84),(R Z5369 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1888,Z5825,Z1888,Z1888⟩,⟨(R (R Z2926 u116 116) u128 128),Z7078,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4793 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4814 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1004 84),(R Z5401 u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5847 u117 117),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2960 121),(R Z7217 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z4903 u12 12) u76 76) u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1169 71),(R Z5488 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2194 43),(R Z6132 u28 28),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3382,(R Z7735 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z484,(R Z5045 u124 124),Z484,Z484⟩,⟨Z1447,Z5612,Z1447,Z1447⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6488 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3756⟩,⟨⟨Z788,(R Z5303 u117 117),Z788,Z788⟩,⟨Z1736,(R Z5734 u117 117),Z1736,Z1736⟩,⟨(R u126 Z2809 126),Z6889,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4841 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R Z5418 u91 91),Z1038,Z1038⟩,⟨(R u7 Z1995 7),(R Z5863 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z7456 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4942,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1212,(R (R Z5505 u91 91) u117 117),Z1212,Z1212⟩,⟨(R Z2268 u12 12),Z6200,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3470,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u77 Z629 77),(R Z5204 u117 117),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨Z1563,(R Z5647 u117 117),Z1563,Z1563⟩,⟨(R u121 Z2548 121),Z6576,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5321 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z5766 u124 124),Z1822,Z1822⟩,⟨Z2839,(R Z6949 u28 28),Z2839,Z2839⟩,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4862 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5441 u91 91) u124 124),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2052,Z5988,Z2052,Z2052⟩,⟨Z3231,(R Z7525 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4964 u91 91) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),Z5548,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u77 Z2336 77),(R Z6332 u104 104),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3545,Z7793,Z3545,Z3545⟩⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),Z5237,(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1606,Z5671,Z1606,Z1606⟩,⟨Z2623,(R Z6680 u104 104),Z2623,Z2623⟩,Z4274⟩,⟨⟨(R Z885 u20 20),(R Z5350 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1838,(R (R Z5784 u117 117) u124 124),Z1838,Z1838⟩,⟨Z2876,(R Z7007 u116 116),Z2876,Z2876⟩,(R (R Z4772 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4887 u12 12) u76 76) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R (R Z5462 u91 91) u124 124),Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6060,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3324,(R Z7596 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z428 65),Z5014,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,Z5578,Z1317,Z1317⟩,⟨Z2435,(R Z6412 u28 28),Z2435,Z2435⟩,⟨Z3649,(R Z7845 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z736 71),Z5271,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),(R Z5700 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,Z6853,Z2668,Z2668⟩,Z4371⟩,⟨⟨Z910,Z5375,Z910,Z910⟩,⟨Z1898,Z5829,Z1898,Z1898⟩,⟨(R u57 Z2940 57),Z7089,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4797 u12 12) u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u20 20),(R Z5380 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5834 u117 117),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7118 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z268,(R (R (R Z4892 u12 12) u76 76) u124 124),Z268,Z268⟩,⟨(R u7 Z1141 7),(R Z5468 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,(R Z6096 u116 116),Z2145,Z2145⟩,⟨Z3352,(R Z7663 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z447,(R Z5019 u124 124),Z447,Z447⟩,⟨(R Z1339 u94 94),(R Z5586 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2449 u107 107),Z6440,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3670⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R Z5288 u117 117),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R u65 Z1701 65),(R Z5707 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2677,(R Z6864 u104 104),Z2677,Z2677⟩,(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4825 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1017 84),(R Z5406 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5852 u124 124),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7254 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4927,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1177,(R Z5494 u91 91),Z1177,Z1177⟩,⟨Z2242,(R Z6150 u104 104),Z2242,Z2242⟩,⟨Z3390,(R Z7740 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z489 u76 76),(R Z5053 u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1484,(R Z5630 u124 124),Z1484,Z1484⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6512,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3821⟩,⟨⟨Z804,(R (R Z5308 u117 117) u124 124),Z804,Z804⟩,⟨Z1792,Z5740,Z1792,Z1792⟩,⟨(R u126 Z2818 126),Z6894,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4846 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1060,(R Z5426 u91 91),Z1060,Z1060⟩,⟨(R u71 Z2019 71),(R (R Z5869 u117 117) u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7465 u98 98),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4948 u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1220 84),Z5513,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),Z6224,(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,⟨Z3491,(R Z7767 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u77 Z638 77),(R Z5212 u91 91),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1583,(R Z5652 u124 124),Z1583,Z1583⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6600,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4067⟩,⟨⟨(R u65 Z851 65),(R Z5326 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,(R Z5772 u124 124),Z1827,Z1827⟩,⟨Z2856,(R Z6977 u104 104),Z2856,Z2856⟩,(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4867 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1105,(R Z5447 u91 91),Z1105,Z1105⟩,⟨Z2083,(R Z6012 u104 104),Z2083,Z2083⟩,⟨Z3256,(R Z7562 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z366 71),Z4976,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),Z5565,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2404,Z6360,Z2404,Z2404⟩,⟨Z3551,(R (R Z7808 u98 98) u104 104),Z3551,Z3551⟩⟩,⟨⟨(R u77 Z683 77),Z5246,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5689 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2656,Z6708,Z2656,Z2656⟩,(R Z4298 u117 117)⟩,⟨⟨Z897,(R Z5359 u117 117),Z897,Z897⟩,⟨(R (R Z1868 u98 98) u116 116),Z5818,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2888,(R Z7022 u104 104),Z2888,Z2888⟩,(R (R (R Z4780 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z950 84),(R Z5393 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1924,Z5838,Z1924,Z1924⟩,⟨(R u121 Z2952 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z272,(R (R (R Z4896 u12 12) u76 76) u124 124),Z272,Z272⟩,⟨(R u7 Z1148 7),(R Z5472 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6112,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3359,(R (R Z7692 u28 28) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z460,Z5035,Z460,Z460⟩,⟨Z1355,Z5602,Z1355,Z1355⟩,⟨(R Z2453 u107 107),(R Z6456 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3692⟩,⟨⟨Z758,Z5293,Z758,Z758⟩,⟨Z1717,(R Z5713 u117 117),Z1717,Z1717⟩,⟨(R Z2689 u20 20),(R (R Z6876 u104 104) u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z4563⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4833 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5410 u124 124),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1981 7),Z5856,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),(R Z7401 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4933 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),(R Z5498 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2247 43),Z6168,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3417,(R (R (R Z7746 u28 28) u98 98) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u43 Z509 43),Z5196,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R Z1495 u94 94),(R Z5639 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2509 57),Z6532,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3854⟩,⟨⟨Z808,(R Z5312 u124 124),Z808,Z808⟩,⟨Z1814,(R Z5745 u124 124),Z1814,Z1814⟩,⟨Z2827,Z6898,Z2827,Z2827⟩,(R Z4702 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4852 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5432 u91 91),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z2024 u104 104),Z5956,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7502 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4956 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1224,(R Z5517 u117 117),Z1224,Z1224⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6300,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3503,(R (R Z7774 u98 98) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z5217 u91 91),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1595,Z5664,Z1595,Z1595⟩,⟨(R Z2608 u116 116),Z6644,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4099⟩,⟨⟨Z859,Z5339,Z859,Z859⟩,⟨Z1831,Z5776,Z1831,Z1831⟩,⟨Z2860,Z6988,Z2860,Z2860⟩,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4880 u12 12) u76 76),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1114,(R Z5453 u91 91),Z1114,Z1114⟩,⟨(R u57 Z2093 57),Z6030,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3260 u128 128),(R (R Z7589 u28 28) u98 98),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4985,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,Z5571,Z1288,Z1288⟩,⟨Z2409,Z6380,Z2409,Z2409⟩,⟨Z3633,(R (R Z7813 u98 98) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z710 7),(R Z5254 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,Z5693,Z1649,Z1649⟩,⟨(R Z2660 u116 116),(R Z6796 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4319 u91 91)⟩,⟨⟨(R u84 Z903 84),Z5366,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1879,Z5822,Z1879,Z1879⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7043 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,(R (R Z4788 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z4811 u12 12) u76 76) u91 91) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z999 84),Z5398,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1937,Z5842,Z1937,Z1937⟩,⟨(R u121 Z2956 121),(R Z7164 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z292,(R (R (R Z4900 u12 12) u76 76) u117 117),Z292,Z292⟩,⟨(R u71 Z1163 71),(R Z5485 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2186 u98 98),Z6126,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3376,(R Z7728 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z473,Z5041,Z473,Z473⟩,⟨(R (R Z1365 u28 28) u155 155),Z5609,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2463,Z6472,Z2463,Z2463⟩,Z3729⟩,⟨⟨Z782,(R Z5299 u117 117),Z782,Z782⟩,⟨Z1729,Z5731,Z1729,Z1729⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6886,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4574 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4837 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,(R Z5414 u117 117),Z1027,Z1027⟩,⟨(R u7 Z1990 7),(R Z5860 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),(R Z7447 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4939,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1208 u20 20),(R Z5502 u91 91),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2254,Z6188,Z2254,Z2254⟩,⟨Z3428,(R Z7753 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5201,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1558,Z5644,Z1558,Z1558⟩,⟨(R u121 Z2541 121),(R Z6560 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z3959 u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z5317 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z5752 u124 124),Z1818,Z1818⟩,⟨Z2832,(R Z6907 u28 28),Z2832,Z2832⟩,(R (R Z4715 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4857 u12 12) u76 76) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z5437 u91 91),Z1079,Z1079⟩,⟨Z2042,Z5976,Z2042,Z2042⟩,⟨(R u126 Z3204 126),Z7518,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4961 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1228,(R Z5540 u124 124),Z1228,Z1228⟩,⟨(R (R (R Z2321 u13 13) u61 61) u173 173),Z6316,(R (R (R Z2321 u13 13) u61 61) u173 173),(R (R (R Z2321 u13 13) u61 61) u173 173)⟩,⟨Z3519,(R (R Z7789 u104 104) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z652,Z5227,Z652,Z652⟩,⟨Z1603,(R Z5668 u117 117),Z1603,Z1603⟩,⟨Z2613,Z6664,Z2613,Z2613⟩,Z4221⟩,⟨⟨Z881,Z5345,Z881,Z881⟩,⟨Z1835,(R Z5781 u124 124),Z1835,Z1835⟩,⟨(R Z2873 u117 117),(R Z6995 u28 28),(R Z2873 u117 117),(R Z2873 u117 117)⟩,(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4884 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1126 u94 94),(R Z5459 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2115 121),Z6048,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,(R Z7593 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),Z5007,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5575 u124 124),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2429,Z6404,Z2429,Z2429⟩,⟨Z3642,(R Z7828 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z723 7),(R Z5266 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1657 u128 128),Z5697,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2664 u116 116),(R (R Z6843 u28 28) u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4350 u91 91)⟩,⟨⟨Z907,(R Z5371 u124 124),Z907,Z907⟩,⟨Z1893,(R Z5826 u124 124),Z1893,Z1893⟩,⟨(R (R Z2928 u104 104) u128 128),Z7079,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z4794 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4820 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1007 84),Z5402,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z5848 u117 117) u124 124),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2961 121),(R Z7248 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z296 u69 69),Z4921,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1171 71),(R Z5489 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2196 43),Z6134,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3384,(R (R Z7736 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z485,Z5046,Z485,Z485⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5613 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6492,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3795⟩,⟨⟨Z794,Z5304,Z794,Z794⟩,⟨Z1738,(R Z5736 u124 124),Z1738,Z1738⟩,⟨(R u126 Z2812 126),Z6890,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4641 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4842 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5420 u91 91),Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R (R Z5864 u117 117) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7457,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4944,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1213 84),(R (R Z5506 u91 91) u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2279,(R Z6204 u98 98),Z2279,Z2279⟩,⟨Z3471,(R Z7763 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u77 Z631 77),(R Z5206 u124 124),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨Z1566,(R (R Z5648 u117 117) u124 124),Z1566,Z1566⟩,⟨(R Z2556 u117 117),Z6580,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5322 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,Z5767,Z1823,Z1823⟩,⟨Z2840,Z6953,Z2840,Z2840⟩,(R (R Z4735 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4863 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5442 u91 91),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2053,(R Z5992 u28 28),Z2053,Z2053⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z7526 u28 28) u104 104),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4965 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R Z5549 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u77 Z2339 77),Z6340,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3546,(R Z7796 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),Z5240,(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1614,Z5680,Z1614,Z1614⟩,⟨Z2632,(R (R Z6684 u104 104) u116 116),Z2632,Z2632⟩,Z4286⟩,⟨⟨(R Z887 u20 20),Z5353,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1853,(R Z5785 u117 117),Z1853,Z1853⟩,⟨(R Z2877 u117 117),(R Z7012 u98 98),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z4888 u12 12) u76 76),Z247,Z247⟩,⟨(R u7 Z1132 7),(R Z5463 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R Z6064 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3325,(R Z7603 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z5015,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1322,Z5580,Z1322,Z1322⟩,⟨Z2437,Z6416,Z2437,Z2437⟩,⟨Z3651,(R Z7849 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z739 71),Z5272,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),(R Z5702 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2669,(R Z6856 u98 98),Z2669,Z2669⟩,Z4430⟩,⟨⟨Z915,Z5376,Z915,Z915⟩,⟨Z1899,(R Z5830 u124 124),Z1899,Z1899⟩,⟨(R u57 Z2941 57),(R Z7097 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4798 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31657 ok31657)
