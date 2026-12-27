import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s19225 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130494775867523092) (lf 155653) (lf 155653)) (lf 11879702695) (lf 15906676941) (lf 9150503893848021368884)) (node (node (lf 1187981) (lf 137999849701414) (lf 1187981) (lf 1187981)) (lf 9076653869361651925158) (lf 17249018097) (lf 12482838586)) (node (node (lf 12483543195) (lf 138004682096714) (lf 12483543195) (lf 12483543195)) (lf 46734412161093) (lf 3309873) (lf 131948912394312)) (node (lf 55528894275619) (lf 66526963769417) (lf 819749697295401004) (lf 136347495776346))) (node (node (node (lf 188423) (lf 137998775959574) (lf 188423) (lf 188423)) (lf 12953460911) (lf 16175177905) (lf 9150593965840568942644)) (node (node (lf 117110136348821) (lf 134702925594666) (lf 117110136348821) (lf 117110136348821)) (lf 16711622837) (lf 3318163) (lf 9150593969139103825978)) (node (node (lf 1302559) (lf 6493920523659648335884) (lf 1302559) (lf 1302559)) (lf 99740291233317385855918090) (lf 3309935) (lf 123158993305676)) (node (lf 1499303) (lf 1826911) (lf 11543314476) (lf 16643981418))) (node (node (node (lf 81000834017446539126980612) (lf 1130507970409906202) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 3557187603) (lf 137455464251570) (lf 1008906378532159542)) (node (node (lf 14563860617) (lf 1130525564072607792) (lf 14563860617) (lf 14563860617)) (lf 35738356244511) (lf 3195157) (lf 105560230543424)) (node (node (lf 12819095707) (lf 999876089398984716) (lf 12819095707) (lf 12819095707)) (lf 16175079569) (lf 15301640199) (lf 14227816532)) (node (lf 58827831877675) (lf 15101321433) (lf 1008900880974168108) (lf 134702523547656))) (node (node (node (lf 647215) (lf 134700912672800) (lf 647215) (lf 647215)) (lf 1499191) (lf 1153058410315284696) (lf 1116992771199942710)) (node (node (lf 972878685320413320) (lf 1130522266477199422) (lf 972878685320413320) (lf 972878685320413320)) (lf 1581121) (lf 3277089) (lf 1117009263874179144)) (node (node (lf 12953329823) (lf 828759099599880230) (lf 12953329823) (lf 12953329823)) (lf 134155184283796) (lf 10469687324) (lf 1026943867054456918)) (node (lf 96768634421388) (lf 134156258156708) (lf 7822239241346715402292) (lf 1103472078054785036)))) (node (node (node (node (lf 9518673074317735018500) (lf 138001058529300) (lf 9518673074317735018500) (lf 9518673074317735018500)) (lf 16040452263) (lf 62129856929871) (lf 8265096207105371308084)) (node (node (lf 1450129) (lf 1130507971215212582) (lf 1450129) (lf 1450129)) (lf 9076653868811560468630) (lf 17248952513) (lf 954865382698156090)) (node (node (lf 15944730714125) (lf 134705073422430) (lf 15944730714125) (lf 15944730714125)) (lf 55531042021381) (lf 3350935) (lf 16643981384)) (node (lf 10773132750418740527108) (lf 136354476007636) (lf 7084387488397454164012) (lf 9150612004428334268512))) (node (node (node (lf 9740205138888510980100) (lf 1130507970141470742) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879686289) (lf 974931) (lf 1116991671688314932)) (node (node (lf 10256777031044682629126) (lf 16844931114) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 2039993) (lf 3260681) (lf 12483117114)) (node (node (lf 6375612447) (lf 666609715630997516) (lf 6375612447) (lf 6375612447)) (lf 5167988804) (lf 3219847) (lf 13691076684)) (node (lf 12416589991) (lf 12913153249393756454942) (lf 9150503889449974857772) (lf 1103463281693196296))) (node (node (node (lf 94568470151309) (lf 1130525562596212762) (lf 94568470151309) (lf 94568470151309)) (lf 12550856883) (lf 2007221) (lf 112162400469046)) (node (node (lf 14563942549) (lf 138001461477438) (lf 14563942549) (lf 14563942549)) (lf 11732417495893667069982) (lf 3162391) (lf 12885770304)) (node (node (lf 14966841503) (lf 828753600833699860) (lf 14966841503) (lf 14966841503)) (lf 16107962512) (lf 7527082315773431414812) (lf 8855464092651374805076)) (node (lf 90068884532267570048622602) (lf 17248821465) (lf 1008900881645305900) (lf 134699301814280))) (node (node (node (lf 1433759) (lf 137999715483684) (lf 1433759) (lf 1433759)) (lf 65425170161703) (lf 1153058410180837560) (lf 136351656640566)) (node (node (lf 50031738724379) (lf 1130534361105285182) (lf 50031738724379) (lf 50031738724379)) (lf 4362584096) (lf 3227943) (lf 7114244168)) (node (node (lf 15100813469) (lf 972878685722574886) (lf 15100813469) (lf 15100813469)) (lf 65427317907479) (lf 125354795368476) (lf 15033172054)) (node (lf 1062946280693858444) (lf 66528037642341) (lf 8855256909476329340980) (lf 137998104870924)))) (node (node (node (node (lf 4630585349) (lf 1130525562193559572) (lf 4630585349) (lf 4630585349)) (lf 35737416605713) (lf 16175194287) (lf 98962087002164)) (node (node (lf 1220629) (lf 1130522264866586662) (lf 1220629) (lf 1220629)) (lf 12953526455) (lf 3187075) (lf 1026922976333447226)) (node (node (lf 88521223397517) (lf 5460866824533992112136) (lf 88521223397517) (lf 88521223397517)) (lf 57729259970569) (lf 3342661) (lf 116561923440716)) (node (lf 125906229502117) (lf 51683154083866) (lf 9150422824656682041388) (lf 136354475212896))) (node (node (node (lf 106507) (lf 134700241584150) (lf 106507) (lf 106507)) (lf 12953460881) (lf 679987) (lf 7084387493895012302902)) (node (node (lf 12215107735) (lf 16845176874) (lf 12215107735) (lf 12215107735)) (lf 34088820293674) (lf 3244301) (lf 105558888218688)) (node (node (lf 4228112407) (lf 8781316788803793485836) (lf 4228112407) (lf 4228112407)) (lf 14832738445) (lf 12214255627) (lf 116554273046612)) (node (lf 11879620745) (lf 15034212510) (lf 954857686116761644) (lf 1130488177992351752))) (node (node (node (lf 112161730035853) (lf 1130494776672829472) (lf 112161730035853) (lf 112161730035853)) (lf 29140413874196) (lf 2040055) (lf 1008906378532274230)) (node (node (lf 12416458889) (lf 138003206307928) (lf 12416458889) (lf 12416458889)) (lf 106115691405471) (lf 3293463) (lf 112155958018120)) (node (node (lf 53330676293661) (lf 828750302701420570) (lf 53330676293661) (lf 53330676293661)) (lf 1744981) (lf 8264979100320919928860) (lf 14227947604)) (node (lf 26941055131661) (lf 1876069) (lf 125355869110316) (lf 1130525561388253192))) (node (node (node (lf 2214731789) (lf 1103486373316771876) (lf 2214731789) (lf 2214731789)) (lf 531454995955236886) (lf 2056413) (lf 105565599039546)) (node (node (lf 85232590831888008332066826) (lf 134705073340484) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 106115691389089) (lf 3162411) (lf 7114276936)) (node (node (lf 15101075617) (lf 118759604551722) (lf 15101075617) (lf 15101075617)) (lf 48934106603593) (lf 810742496966901804) (lf 15301640278)) (node (lf 4228259887) (lf 61030076801099) (lf 98961818452020) (lf 1130507969470382092)))) (node (node (node (node (lf 2483200005) (lf 1130488178931875862) (lf 2483200005) (lf 2483200005)) (lf 11216124826914795126800) (lf 62129789796400) (lf 1008905279020679220)) (node (node (lf 10182981046450943836164) (lf 134701985955882) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 16711622839) (lf 3252619) (lf 102261695660090)) (node (node (lf 990879889489084564) (lf 5903624713299868942348) (lf 990879889489084564) (lf 990879889489084564)) (lf 58829979623499) (lf 3211615) (lf 13690912844)) (node (lf 1324083581831888902) (lf 15101304989) (lf 954857684640268332) (lf 131956697071716))) (node (node (node (lf 1155085) (lf 1130494776270176282) (lf 1155085) (lf 1155085)) (lf 8855301943827497320592) (lf 2007219) (lf 102266795671606)) (node (node (lf 14563860629) (lf 1130507971886301232) (lf 14563860629) (lf 14563860629)) (lf 137451504287898) (lf 3211535) (lf 9150539929242110165056)) (node (node (lf 10805829783) (lf 720652910756888588) (lf 10805829783) (lf 10805829783)) (lf 7449731147) (lf 123151745351687) (lf 14227783764)) (node (lf 96768164659336) (lf 53332622901280) (lf 1026915279752052780) (lf 1130494775062216712))) (node (node (node (lf 647185) (lf 1130507970812559392) (lf 647185) (lf 647185)) (lf 1098979476296319124) (lf 66528373178456) (lf 1008906379203444790)) (node (node (lf 828750302433935496) (lf 138004682702958) (lf 828750302433935496) (lf 828750302433935496)) (lf 864796144299327646) (lf 3277083) (lf 116554004594760)) (node (node (lf 10625756967207516225552) (lf 8191210137324945391642) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 46734747664404) (lf 7822338307344378200092) (lf 123151745499222)) (node (lf 26391299309580) (lf 55531914428452) (lf 131952938975276) (lf 1103463281961631756))) (node (node (node (lf 3288604689) (lf 1103500666968145956) (lf 3288604689) (lf 3288604689)) (lf 135802102669463) (lf 2007277) (lf 1026922976333332538)) (node (node (lf 102265185861787) (lf 138004682096708) (lf 102265185861787) (lf 102265185861787)) (lf 1153027620231119024) (lf 3178801) (lf 15033172040)) (node (node (lf 2886000675) (lf 972881980096708670) (lf 2886000675) (lf 2886000675)) (lf 66526426882121) (lf 7822239236948668891180) (lf 16643981398)) (node (lf 7449468971) (lf 58830449360938) (lf 1116991671688036404) (lf 134699570495500))))) (node (node (node (node (node (lf 286725) (lf 137998641741844) (lf 286725) (lf 286725)) (lf 12819243183) (lf 15906676909) (lf 112162266251316)) (node (node (lf 11879456905) (lf 1130500274633703462) (lf 11879456905) (lf 11879456905)) (lf 9076653869361651925142) (lf 17249018081) (lf 918836584336949306)) (node (node (lf 1286173) (lf 1130525566756962392) (lf 1286173) (lf 1286173)) (lf 55530505183301) (lf 3211583) (lf 136347495776328)) (node (lf 29140078338053) (lf 15101272277) (lf 8855256905078282829868) (lf 868442))) (node (node (node (lf 319495) (lf 1130500273559961622) (lf 319495) (lf 319495)) (lf 16174686383) (lf 17248952497) (lf 123157382692916)) (node (node (lf 116560313417877) (lf 138001460477994) (lf 116560313417877) (lf 116560313417877)) (lf 16711622837) (lf 3178761) (lf 123157785346106)) (node (node (lf 2214846491) (lf 828743704692031500) (lf 2214846491) (lf 2214846491)) (lf 12175328519692063694858) (lf 3342703) (lf 9150611993433217990732)) (node (lf 11879637157) (lf 53332690034775) (lf 7822338316140471222316) (lf 136355548954736))) (node (node (node (lf 112710479126669) (lf 134700509724698) (lf 112710479126669) (lf 112710479126669)) (lf 3959873587) (lf 2040053) (lf 12214403126)) (node (node (lf 14564139159) (lf 134701986414640) (lf 14564139159) (lf 14564139159)) (lf 35738356211759) (lf 3227925) (lf 12885639232)) (node (node (lf 14966579355) (lf 76972793823244) (lf 14966579355) (lf 14966579355)) (lf 16107962572) (lf 16643981319) (lf 1008922871877861460)) (node (lf 58827831894059) (lf 17248821471) (lf 94565114265644) (lf 138001058430984))) (node (node (node (lf 81605370723245044590002182) (lf 1130534359092019232) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 34638307680295) (lf 1153058410315284664) (lf 12214681654)) (node (node (lf 1269787) (lf 1130525565012131902) (lf 1269787) (lf 1269787)) (lf 35738356162593) (lf 3195173) (lf 14227767368)) (node (node (lf 15100813471) (lf 855785095410728998) (lf 15100813471) (lf 15100813471)) (lf 1098999269854716052) (lf 10469720092) (lf 123152416637014)) (node (lf 129754184655012) (lf 134156258156708) (lf 819754094268170292) (lf 1130493675819008012)))) (node (node (node (node (lf 872488965) (lf 1130507970007253012) (lf 872488965) (lf 872488965)) (lf 16040583343) (lf 62129856929839) (lf 954862084163272756)) (node (node (lf 1543675923) (lf 134701315031078) (lf 1543675923) (lf 1543675923)) (lf 106115288719541) (lf 17248821441) (lf 9150539925943575281722)) (node (node (lf 18143888187405) (lf 138003608305758) (lf 18143888187405) (lf 18143888187405)) (lf 11953868503918762827780) (lf 3178821) (lf 954875276960628812)) (node (lf 12148121765) (lf 52232909905947) (lf 837764094731173932) (lf 125359358771296))) (node (node (node (lf 9740205138888510980100) (lf 134700241289238) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16174686381) (lf 974899) (lf 12080463924)) (node (node (lf 10256777044239291965446) (lf 134704670638122) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1531963) (lf 3293449) (lf 9150666026733141884986)) (node (node (lf 2080595991) (lf 7969660049559096819724) (lf 2080595991) (lf 2080595991)) (lf 5167988748) (lf 837764092583575559) (lf 9150666036628746534988)) (node (lf 11879637129) (lf 12913148743045081579550) (lf 112161729380396) (lf 1130484879457419272))) (node (node (node (lf 112160656195725) (lf 134700510019610) (lf 112160656195725) (lf 112160656195725)) (lf 1482805) (lf 8121147479) (lf 8265096208204882935862)) (node (node (lf 12416360585) (lf 16443179076) (lf 12416360585) (lf 12416360585)) (lf 11732412989545260630046) (lf 3211543) (lf 9150666030031676768320)) (node (node (lf 8191210140627843104918) (lf 8191210134026410508308) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5839167571) (lf 6863008536317934354460) (lf 9150611997831264501844)) (node (lf 90068884532267569981440010) (lf 15101272225) (lf 9150593961442522431532) (lf 137997836697608))) (node (node (node (lf 11678236816) (lf 1103478676735262756) (lf 11678236816) (lf 11678236816)) (lf 65425170161687) (lf 2056379) (lf 864793387868880954)) (node (node (lf 50031738740763) (lf 16442277956) (lf 50031738740763) (lf 50031738740763)) (lf 35738289045536) (lf 3260711) (lf 136347495612488)) (node (node (lf 106113677893777) (lf 999900283486847014) (lf 106113677893777) (lf 106113677893777)) (lf 531476438982516818) (lf 1116978477548781596) (lf 125351439925334)) (node (lf 1433647) (lf 62129454227529) (lf 100067638165556) (lf 1103478675124649996)))) (node (node (node (node (lf 1409392645) (lf 134700107366420) (lf 1409392645) (lf 1409392645)) (lf 62126769446957) (lf 16108085422) (lf 1008905279020646452)) (node (node (lf 29139004465171) (lf 1130525563401519142) (lf 29139004465171) (lf 29139004465171)) (lf 12953526455) (lf 3195139) (lf 1116994970223034426)) (node (node (lf 86322065875085) (lf 828753600028393480) (lf 86322065875085) (lf 86322065875085)) (lf 57730333745161) (lf 3162443) (lf 1008918473160179788)) (node (lf 125356406571173) (lf 50033282596890) (lf 102266124582956) (lf 1080989262411546724))) (node (node (node (lf 221195) (lf 1130534358420930582) (lf 221195) (lf 221195)) (lf 16174817457) (lf 64877763379250) (lf 837769592020877366)) (node (node (lf 10805764245) (lf 138004682096682) (lf 10805764245) (lf 10805764245)) (lf 34088820293658) (lf 3260685) (lf 1008911876090298432)) (node (node (lf 6375596055) (lf 828747003226963980) (lf 6375596055) (lf 6375596055)) (lf 15906480269) (lf 864793387331960839) (lf 1008922871206690900)) (node (lf 12416491657) (lf 1826974) (lf 9150539918246993887276) (lf 1130491476527284232))) (node (node (node (lf 139271) (lf 137999447048224) (lf 139271) (lf 139271)) (lf 3557064724) (lf 16712130743) (lf 1026920777310191670)) (node (node (lf 14563942537) (lf 138003608961118) (lf 14563942537) (lf 14563942537)) (lf 106115691372719) (lf 3162395) (lf 112157300195400)) (node (node (lf 10625612834976808796176) (lf 720660607338283034) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 48933972254741) (lf 9150422815860589019164) (lf 9150666041026793046100)) (node (lf 24741897609229) (lf 57731139018789) (lf 1116987273641803820) (lf 134699302060040))) (node (node (node (lf 3288473613) (lf 1130507971080994852) (lf 3288473613) (lf 3288473613)) (lf 101717107957911) (lf 2105589) (lf 102260353335354)) (node (node (lf 85232590957989897477251082) (lf 138003608223812) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 106115691323553) (lf 3195179) (lf 737352)) (node (node (lf 8265006124671624773776) (lf 104458168549418) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 66526426882133) (lf 9150395803058917769260) (lf 136347495776342)) (node (lf 7449485359) (lf 61030076801067) (lf 98962086887476) (lf 134699570200588)))) (node (node (node (node (lf 4630683653) (lf 1130491477466808342) (lf 4630683653) (lf 4630683653)) (lf 11216124835161333678096) (lf 7584202800) (lf 1116991671688183860)) (node (node (lf 12147990677) (lf 138000520839210) (lf 12147990677) (lf 12147990677)) (lf 12953526453) (lf 3260675) (lf 1116994970223067194)) (node (node (lf 990879889489084556) (lf 6051198665889813790732) (lf 990879889489084556) (lf 990879889489084556)) (lf 58829979639883) (lf 3277151) (lf 112157300310092)) (node (lf 1324087979878400006) (lf 14832804045) (lf 94563771940908) (lf 136354743648356))) (node (node (node (lf 42334217805837) (lf 137999044395034) (lf 42334217805837) (lf 42334217805837)) (lf 1466419) (lf 2056439) (lf 864791188845625398)) (node (node (lf 10805764233) (lf 134701986119728) (lf 10805764233) (lf 10805764233)) (lf 1564735) (lf 3244303) (lf 116561118134336)) (node (node (lf 12819112095) (lf 828753600296828940) (lf 12819112095) (lf 12819112095)) (lf 7449862223) (lf 704523) (lf 1008922871206723668)) (node (lf 101166211170440) (lf 6510329888) (lf 1080958476085805100) (lf 134699301552136))) (node (node (node (lf 647175) (lf 134700912377888) (lf 647175) (lf 647175)) (lf 9002839869819446395028) (lf 8121139304) (lf 123157516910646)) (node (node (lf 972865490509791368) (lf 134702925643838) (lf 972865490509791368) (lf 972865490509791368)) (lf 864796144299262110) (lf 3178785) (lf 116554273030216)) (node (node (lf 10805829789) (lf 828753601639006240) (lf 10805829789) (lf 10805829789)) (lf 48384216432660) (lf 112160655638556) (lf 7114276950)) (node (lf 26391299260428) (lf 57181383196708) (lf 136350985551916) (lf 1130484879725854732))) (node (node (node (lf 9731940489) (lf 1130525563267301412) (lf 9731940489) (lf 9731940489)) (lf 105015642841239) (lf 2007261) (lf 102261695512634)) (node (node (lf 10604478619) (lf 138003608223818) (lf 10604478619) (lf 10604478619)) (lf 1153027620231119008) (lf 3211569) (lf 125351439925320)) (node (lf 3422871587) (lf 53332287332425) (lf 819749695953223724) (lf 15033172058)) (node (lf 4228243495) (lf 16175177957) (lf 12080185396) (lf 1130534357749841932))))) (node (node (node (node (node (lf 286727) (lf 1130500273425743892) (lf 286727) (lf 286727)) (lf 16040468655) (lf 15906480301) (lf 954862082821095476)) (node (node (lf 1187977) (lf 134702523793446) (lf 1187977) (lf 1187977)) (lf 9076626847213796245654) (lf 17249018049) (lf 8265060181606887161914)) (node (node (lf 18143888236565) (lf 134704670769240) (lf 18143888236565) (lf 18143888236565)) (lf 55531042054213) (lf 3244351) (lf 868424)) (node (lf 55528894341157) (lf 16711885013) (lf 9150404810258172526636) (lf 16107044954))) (node (node (node (lf 1122313) (lf 134702523662358) (lf 1122313) (lf 1122313)) (lf 132504104607919) (lf 1153054011731837104) (lf 9150611980239078457396)) (node (node (lf 1237015) (lf 16442228778) (lf 1237015) (lf 1237015)) (lf 1581241) (lf 3211529) (lf 9150611983537613340730)) (node (node (lf 2214846487) (lf 7010429357724455305228) (lf 2214846487) (lf 2214846487)) (lf 1679437) (lf 3252619) (lf 125358016593996)) (node (lf 12416508069) (lf 52232909938767) (lf 8412634126500250615852) (lf 1103458883646619656))) (node (node (node (lf 112711552868493) (lf 137999044657178) (lf 112711552868493) (lf 112711552868493)) (lf 12282405043) (lf 2007269) (lf 918834385313693750)) (node (node (lf 10805747849) (lf 1130534360165761072) (lf 10805747849) (lf 10805747849)) (lf 96111964126363120197550110) (lf 3277077) (lf 123158187999296)) (node (node (lf 12819095703) (lf 828747003763834900) (lf 12819095703) (lf 12819095703)) (lf 15034056848) (lf 774704903854850076) (lf 9150593983432754987092)) (node (lf 90067113590792198824411146) (lf 15101321377) (lf 1116987273641672748) (lf 1130507969201946632))) (node (node (node (lf 1302673) (lf 1130494776941264932) (lf 1302673) (lf 1302673)) (lf 34638307680279) (lf 9445854497302812229816) (lf 9150666024534118629430)) (node (node (lf 32437539397651) (lf 134702925938750) (lf 32437539397651) (lf 32437539397651)) (lf 35738289045536) (lf 3162407) (lf 6040502344)) (node (node (lf 10805813393) (lf 101166210383910) (lf 10805813393) (lf 10805813393)) (lf 52232775720983) (lf 123155772080156) (lf 1080987063388209238)) (node (lf 129754184654988) (lf 1958055) (lf 8264961099116549947444) (lf 1130494775330652172)))) (node (node (node (node (lf 1409359877) (lf 134700107071508) (lf 1409359877) (lf 1409359877)) (lf 1450033) (lf 13503521126143666798638) (lf 9150539922645040398388)) (node (node (lf 1812111379) (lf 137999849914406) (lf 1812111379) (lf 1812111379)) (lf 12416639157) (lf 1157561459784024256) (lf 116560715481146)) (node (node (lf 15944663597068) (lf 1130534363252768862) (lf 15944663597068) (lf 15944663597068)) (lf 57730333745221) (lf 3195205) (lf 8265096220299510841420)) (node (lf 15369347237) (lf 52232909840411) (lf 8264979109117012951084) (lf 15033253984))) (node (node (node (lf 1188989884648439812) (lf 137998776221718) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 106114751766673) (lf 811091) (lf 131953475846196)) (node (node (lf 84023517546408279781031942) (lf 138003608223786) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 34638576115739) (lf 3178765) (lf 131953878499386)) (node (node (lf 4228112411) (lf 8191020978444014092300) (lf 4228112411) (lf 4228112411)) (lf 42336164282380) (lf 94564040146951) (lf 131955086458956)) (node (lf 12416508041) (lf 1835231) (lf 954857684774584364) (lf 1103464381204840456))) (node (node (node (lf 112161729937549) (lf 1130534358689366042) (lf 112161729937549) (lf 112161729937549)) (lf 3557179428) (lf 8121147447) (lf 954863183674900534)) (node (node (lf 14563844233) (lf 16845832266) (lf 14563844233) (lf 14563844233)) (lf 106115691405495) (lf 3227927) (lf 131954281152576)) (node (node (lf 1318945) (lf 828753600967917590) (lf 1318945) (lf 1318945)) (lf 6107603027) (lf 819740899860201500) (lf 125358553464916)) (node (lf 1417261) (lf 9445746397716005191840) (lf 123156845821996) (lf 1103500665089097736))) (node (node (node (lf 1187857) (lf 1130500274499485732) (lf 1187857) (lf 1187857)) (lf 531458844581576742) (lf 2105595) (lf 864793389076840506)) (node (node (lf 50031738707987) (lf 16844931140) (lf 50031738707987) (lf 50031738707987)) (lf 4362469408) (lf 3309863) (lf 704584)) (node (node (lf 123708011454621) (lf 101166210678822) (lf 123708011454621) (lf 123708011454621)) (lf 1777753) (lf 10469851164) (lf 1080989262411497558)) (node (lf 3288719403) (lf 66527500738633) (lf 7084387492795500675124) (lf 1130500272888872972)))) (node (node (node (node (lf 2483134469) (lf 137998642249748) (lf 2483134469) (lf 2483134469)) (lf 62126769446929) (lf 1974385) (lf 1116991671688151092)) (node (node (lf 46732801122323) (lf 134701315325990) (lf 46732801122323) (lf 46732801122323)) (lf 1515703) (lf 3219847) (lf 12482953274)) (node (node (lf 88521223348365) (lf 5534689831825006821388) (lf 88521223348365) (lf 88521223348365)) (lf 57180510822408) (lf 3195211) (lf 1026932871938097228)) (node (lf 1368103) (lf 15101305045) (lf 864785692495446060) (lf 1117018059967381604))) (node (node (node (lf 352267) (lf 1130491477735243802) (lf 352267) (lf 352267)) (lf 16174686353) (lf 2023669) (lf 837769592289312822)) (node (node (lf 10134659209) (lf 138001058758704) (lf 10134659209) (lf 10134659209)) (lf 137451705688242) (lf 3293453) (lf 12885491776)) (node (node (lf 6375858207) (lf 693631312992616460) (lf 6375858207) (lf 6375858207)) (lf 129757137707148) (lf 105560230330375) (lf 116555346788436)) (node (lf 12416589961) (lf 1843297) (lf 116559775957036) (lf 1103472077786349576))) (node (node (node (lf 253969) (lf 1130500274231050272) (lf 253969) (lf 253969)) (lf 101716973625493) (lf 2023607) (lf 12214517814)) (node (node (lf 14564139169) (lf 16443179112) (lf 14564139169) (lf 14564139169)) (lf 106115691372703) (lf 3195163) (lf 1117004865827602504)) (node (node (lf 10625756950164884652048) (lf 828753601236353050) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 48384216547396) (lf 102265050841116) (lf 131955623329876)) (node (lf 26941055082509) (lf 57181383442500) (lf 11543593004) (lf 1103512759717183496))) (node (node (node (lf 2214731785) (lf 134701180813348) (lf 2214731785) (lf 2214731785)) (lf 105015777091751) (lf 2105581) (lf 102260621770810)) (node (node (lf 85232590957989897410068490) (lf 16442523716) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 106115288670369) (lf 3244331) (lf 123152416637000)) (node (node (lf 2617548835) (lf 999903577189629994) (lf 2617548835) (lf 2617548835)) (lf 53332287348809) (lf 98967589650476) (lf 868438)) (node (lf 3154468903) (lf 61030076604459) (lf 1008905279020531764) (lf 137998105133068)))) (node (node (node (node (lf 4630814725) (lf 1130493676490096662) (lf 4630814725) (lf 4630814725)) (lf 11879702701) (lf 7584153648) (lf 12080332852)) (node (node (lf 14295474325) (lf 16443179050) (lf 14295474325) (lf 14295474325)) (lf 12953526453) (lf 3285391) (lf 12482986042)) (node (node (lf 990878240020267148) (lf 6124985642184786214924) (lf 990878240020267148) (lf 990878240020267148)) (lf 12175256455500821782538) (lf 3318163) (lf 1117004865827717196)) (node (lf 1324087980348203014) (lf 14832803997) (lf 1008900880974020652) (lf 1117024657037197418))) (node (node (node (lf 80999653353768227677749252) (lf 1130500273828397082) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 3691421747) (lf 2023603) (lf 105565330604086)) (node (node (lf 12416458903) (lf 138000521052208) (lf 12416458903) (lf 12416458903)) (lf 35738356244535) (lf 3260687) (lf 1008911876090413120)) (node (node (lf 14966595743) (lf 855760899578249228) (lf 14966595743) (lf 14966595743)) (lf 16175079629) (lf 737291) (lf 116555346821204)) (node (lf 101166882275464) (lf 6510280736) (lf 1116987273641639980) (lf 137997836435464))) (node (node (node (lf 385055) (lf 137999447310368) (lf 385055) (lf 385055)) (lf 1098977826827436180) (lf 8121139288) (lf 9150611981338590085174)) (node (node (lf 972878685320429716) (lf 138001460527166) (lf 972878685320429716) (lf 972878685320429716)) (lf 864796144030826654) (lf 3211553) (lf 1008922871206674504)) (node (node (lf 106113677910173) (lf 855774093717782564) (lf 106113677910173) (lf 106113677910173)) (lf 134155184308437) (lf 1026906483659030556) (lf 136347495645270)) (node (lf 97318390243469) (lf 16376496357) (lf 819754093060210740) (lf 1130485979237498892))) (node (node (node (lf 10805715085) (lf 134701181108260) (lf 10805715085) (lf 10805715085)) (lf 105015642742935) (lf 1941725) (lf 1080966172667084858)) (node (node (lf 102265185861787) (lf 16442523722) (lf 102265185861787) (lf 102265185861787)) (lf 1153027620231053472) (lf 3244337) (lf 1117018059967332424)) (node (lf 6644097059) (lf 66526963769429) (lf 819749696221659180) (lf 1117018059967332442)) (node (lf 7449468967) (lf 16175177933) (lf 7822338320538517733428) (lf 1130485979774369812))))) (node (node (node (node (node (lf 286739) (lf 134702523645972) (lf 286739) (lf 286739)) (lf 12819226791) (lf 1957999) (lf 954862083089530932)) (node (node (lf 1319057) (lf 138001058676774) (lf 1319057) (lf 1319057)) (lf 9076653869361651826838) (lf 17248952545) (lf 9150503897146556252218)) (node (node (lf 18143888236557) (lf 1130534362850115672) (lf 18143888236557) (lf 18143888236557)) (lf 55531042086981) (lf 3277119) (lf 16107044936)) (node (lf 55528894275589) (lf 16711950553) (lf 100067101294636) (lf 16643981402))) (node (node (node (lf 1188959098322862084) (lf 138001058545686) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12953460909) (lf 974947) (lf 125356405981236)) (node (node (lf 10256632915856606773254) (lf 16844881962) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 16711688377) (lf 3227913) (lf 1116994970223198266)) (node (node (lf 4228128799) (lf 666609715228344332) (lf 4228128799) (lf 4228128799)) (lf 42336231399437) (lf 3187075) (lf 1117004865827848268)) (node (lf 11208532105) (lf 105784551419033653416149022) (lf 918828889097732140) (lf 1130480481410842632))) (node (node (node (lf 112711552966797) (lf 1130522264061280282) (lf 112711552966797) (lf 112711552966797)) (lf 12550840499) (lf 2007253) (lf 8265060179407863906358)) (node (node (lf 12416458901) (lf 134702926594110) (lf 12416458901) (lf 12416458901)) (lf 11732417495893935505438) (lf 3326229) (lf 125357211287616)) (node (node (lf 14966579351) (lf 828750302298767380) (lf 14966579351) (lf 14966579351)) (lf 16107798672) (lf 9150359765465805717532) (lf 123159530176596)) (node (lf 90068884478223274941366282) (lf 15101305049) (lf 11543461932) (lf 134699301765128))) (node (node (node (lf 1433745) (lf 134701180600356) (lf 1433745) (lf 1433745)) (lf 34638307581975) (lf 1121531563521802424) (lf 131953610063926)) (node (node (lf 50029725442067) (lf 138001460822078) (lf 50029725442067) (lf 50029725442067)) (lf 4362584112) (lf 3211559) (lf 123151745466440)) (node (node (lf 12953329821) (lf 101166210433062) (lf 12953329821) (lf 12953329821)) (lf 52232641470487) (lf 9150611967044938924060) (lf 1117015860944044118)) (node (lf 129753983254668) (lf 16510730406) (lf 819754095341912116) (lf 134699569987596)))) (node (node (node (node (lf 2483101701) (lf 1103500665894404116) (lf 2483101701) (lf 2483101701)) (lf 62126769446959) (lf 1648379043718479918) (lf 116560312827956)) (node (node (lf 1812127763) (lf 137999849963558) (lf 1812127763) (lf 1812127763)) (lf 12416639157) (lf 3162371) (lf 1008908577555529786)) (node (node (lf 88521223397525) (lf 134706147213416) (lf 88521223397525) (lf 88521223397525)) (lf 48933166948361) (lf 3260741) (lf 9150539935839179931724)) (node (lf 15369412773) (lf 51683154083914) (lf 837764095804915756) (lf 131956428636256))) (node (node (node (lf 1187977) (lf 1130525562327777302) (lf 1187977) (lf 1187977)) (lf 132504104607917) (lf 811059) (lf 136351522422836)) (node (node (lf 12282224791) (lf 16442523690) (lf 12282224791) (lf 12282224791)) (lf 34638576050203) (lf 3195149) (lf 136351925076026)) (node (node (lf 6375596059) (lf 666609717644263436) (lf 6375596059) (lf 6375596059)) (lf 5167939596) (lf 11543085063) (lf 136353133035596)) (node (lf 12416589989) (lf 15034212510) (lf 8265096202707324796972) (lf 1130485978969063432))) (node (node (node (lf 918828892453732493) (lf 1130493677161185312) (lf 918828892453732493) (lf 918828892453732493)) (lf 3557179412) (lf 7986667575) (lf 116560447045686)) (node (node (lf 14564139157) (lf 134704671424600) (lf 14564139157) (lf 14564139157)) (lf 106115691405487) (lf 3277079) (lf 136352327729216)) (node (node (lf 35736342732817) (lf 972878684648833046) (lf 35736342732817) (lf 35736342732817)) (lf 6107619411) (lf 100066027552796) (lf 1117009263874359380)) (node (lf 26941055131685) (lf 7181475939) (lf 9150611975841031946284) (lf 1103503963624030216))) (node (node (node (lf 1140957193) (lf 138001058660388) (lf 1140957193) (lf 1140957193)) (lf 531458844581576726) (lf 2056429) (lf 864793390150582330)) (node (node (lf 85231410240267290920763402) (lf 134704670638148) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 106115691389105) (lf 3326247) (lf 123151745499208)) (node (node (lf 12953329809) (lf 1071957877524906022) (lf 12953329809) (lf 12953329809)) (lf 53332287348821) (lf 136349911810076) (lf 1117018059967332438)) (node (lf 3288719399) (lf 66528037642313) (lf 105565196386356) (lf 138001058463756)))) (node (node (node (node (lf 4630618117) (lf 1130534358286712852) (lf 4630618117) (lf 4630618117)) (lf 11215908654132681342992) (lf 62129856913457) (lf 12080300084)) (node (node (lf 46732801187861) (lf 1130534359494672422) (lf 46732801187861) (lf 46732801187861)) (lf 16711622839) (lf 3227907) (lf 1026922976333479994)) (node (node (lf 720662262378037388) (lf 5682263784414951669772) (lf 720662262378037388) (lf 720662262378037388)) (lf 50033081294923) (lf 3260747) (lf 1080976068271849548)) (node (lf 10846928735012479320070) (lf 15101305037) (lf 105564659515436) (lf 15301689444))) (node (node (node (lf 614411) (lf 1130493676758532122) (lf 614411) (lf 614411)) (lf 132504104607889) (lf 2056437) (lf 9150422830154240180278)) (node (node (lf 12416376981) (lf 1103486374122078256) (lf 12416376981) (lf 12416376981)) (lf 137451705688218) (lf 3162383) (lf 112163071557696)) (node (node (lf 10805829787) (lf 828750301761896460) (lf 10805829787) (lf 10805829787)) (lf 6375989323) (lf 1080969471201902599) (lf 1117009263874195540)) (node (lf 101166882275492) (lf 6510329944) (lf 1008900880974135340) (lf 1103473177297993736))) (node (node (node (lf 385041) (lf 138001058627616) (lf 385041) (lf 385041)) (lf 1098979476296319140) (lf 2039929) (lf 12214550582)) (node (node (lf 14564139145) (lf 16845832296) (lf 14564139145) (lf 14564139145)) (lf 864796144299327662) (lf 3244315) (lf 13690830920)) (node (node (lf 87046201075363972919820304) (lf 972878684917268506) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 48384216547348) (lf 10469572636) (lf 136353669906516)) (node (lf 26391299309604) (lf 57181383442468) (lf 9150666019036560490540) (lf 1130534357481406472))) (node (node (node (lf 3288473609) (lf 137999715745828) (lf 3288473609) (lf 3288473609)) (lf 105015777091735) (lf 2105565) (lf 1008908577555415098)) (node (node (lf 102815008792731) (lf 134706147213380) (lf 102815008792731) (lf 102815008792731)) (lf 869299194036617376) (lf 3309867) (lf 1117015860944044104)) (node (node (lf 2885984291) (lf 118759604682840) (lf 2885984291) (lf 2885984291)) (lf 66526963769431) (lf 7527091331768779194412) (lf 16107044950)) (node (lf 4228243499) (lf 58830516477995) (lf 1080962874132201524) (lf 1130525561656688652)))) (node (node (node (node (lf 73735) (lf 1130494776001740822) (lf 73735) (lf 73735)) (lf 132503030849709) (lf 16175194289) (lf 1008905279691817012)) (node (node (lf 14295670933) (lf 16845832234) (lf 14295670933) (lf 14295670933)) (lf 1515701) (lf 3293443) (lf 8412724206189379584058)) (node (node (lf 990879889489035404) (lf 666609713483513868) (lf 990879889489035404) (lf 990879889489035404)) (lf 12175328513094859710474) (lf 3285391) (lf 13690945612)) (node (lf 1433767) (lf 14832738461) (lf 1116987273641525292) (lf 16107044970))) (node (node (node (lf 81000833945388945089052676) (lf 138001058578458) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 3959857203) (lf 2056371) (lf 100061330079798)) (node (node (lf 12416376969) (lf 1103500667773452336) (lf 12416376969) (lf 12416376969)) (lf 35738356244527) (lf 3293455) (lf 12885606464)) (node (node (lf 10671579287) (lf 8191210129628363997196) (lf 10671579287) (lf 10671579287)) (lf 16174915729) (lf 15033171975) (lf 1117009263874228308)) (node (lf 101166882259080) (lf 15101321437) (lf 11543429164) (lf 1130500272620437512))) (node (node (node (lf 647199) (lf 1130525562998865952) (lf 647199) (lf 647199)) (lf 1098979476296204436) (lf 8121024600) (lf 125356540198966)) (node (node (lf 972878685320429704) (lf 138001460576318) (lf 972878685320429704) (lf 972878685320429704)) (lf 860289795624386718) (lf 3244321) (lf 116555346772040)) (node (node (lf 123705863954589) (lf 101166210170918) (lf 123705863954589) (lf 123705863954589)) (lf 134154915848340) (lf 1080949679992782876) (lf 737366)) (node (lf 130304007577741) (lf 16376438948) (lf 7527091336166825705524) (lf 1130491476795719692))) (node (node (node (lf 11879456909) (lf 1130534359360454692) (lf 11879456909) (lf 11879456909)) (lf 7010591510958326464662) (lf 1153058959936815324) (lf 1116994970222919738)) (node (node (lf 12483526811) (lf 16845176906) (lf 12483526811) (lf 12483526811)) (lf 1153027619828400288) (lf 3260721) (lf 15301640264)) (node (lf 1351717) (lf 66526426865737) (lf 8264961094718503436332) (lf 15301640282)) (node (lf 7449600047) (lf 16175177901) (lf 918833285802065972) (lf 1130491477332590612))))))
set_option maxRecDepth 524288 in
private def p19225 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31c462820305e201ac45981f5006a008c2358149121a272c03184bb093213a44ed826113810bc60ab80c7118a0bcc431846b00ea1f5c1788145120e27064f582d6920f10fc21d81b505090bc6101846b044e0b6a063c0ad02ae11bc10681e2815b28040ab81cd08d6077445988c5006a07b405681210292051409d890d1066218c4e5802100f2018c25d849909d2031c44b89d113b60396170826105ad031e05681211402055c459803503ba23140f68149121a272c0a28833004204ec431807900c612dc24884f9039a085c23582e113820b5a056ca0102ae077446288b303da00d40e6846d08d6031c081852d109a02b410382df05b609d413e82e105fe20cc0d3802102561f5c03b89c4815b031c081852d109a22cc46c80e510c60bc44ee883301aa04ac056890706ca2762072ca0102ae07744628a090fae01dc459889702f2008c06381030a5a21340f68035039a11ac4eb82d705c2085c27c8491091e13c447c81c50022039400449c593a2272c4ef40c7940227bc4318111109a27d41308a090fae007c0ab81dd118a22cc0f680c70922132427289db112e09f441989c5102f04ac05340c793ea28040ab81dd118a28243eb8077003e27bc43188b303da0734235843f0876128c27c802713e2085c00682e1102e0b6c063820705090446088852c93eb27bc431846b13ea0b5a4f8c01f0166009c006881693df27bc50487d693df28040ab88b3140a081c44b817903ba23140f6846b13ae0b5c17089f093af28040ab81dd118a22cc0bc81ed04c227bc4eb4a0983662362503c52709c928160a68a0102ae0774236846b05be0b6c14882fe94031fec0ab8a0105e6218c038803108de22cc0f38a05029205140a0890d1066213408380211396274c4fc806303ea068c44b4a0582ae2804101846b13d60b6a501c52909a9280623781e4845b055c237846b00ca019c16d822d010207924ffc52909710bce09d846b04060bcc16d415782ae23624fec4db02a927e6047802113f114b623580fc82af22cc235852d13ee218c0ab88c505de0b5c130827704ea20cc44b802102f207d40d781b5032e21fc3eb84e5001e01d424884a3004d27de235813b05e20b6a0abc8b302ae073c43f81d10ff607b4296846b10c6274c0d987d713ee040c0248065139203f4130827704ea2134419889713ab023c0bc89d493ef007c03c89d303da00d44fb8149028a05044868833109a272c4fdc08f00c627e625b84b90976124424a849909b61354266815501e20e8c05449f783da11ac16f82db04ea0b8444b817913e127ce0a089c28a5b055c459846b00ce07ac1038203112e23140bc81d10ff60124081852d05ae0b84178886313e301e44e9802302a6136c24884e5033114b603388b302ae080c46281cf10fe07443fd8049040e225c0bc81eb04c209dc41981b30fae27bc4318111022a14b24f7c023032e139424884a300ee274c4ea8001004d275601180a70a8b065c297c4cf0a3e13aa296c84d011e04ac011881703661f5c00680770983029c01384c90a4e128a16cc4dd0a5213020abc46b0a5a055c16b82d90a5a055c23589f08a5b27540328149028a050409d890d1066213404785451201055e17088b308d614bc2c585c3038614b44ea803502ad27a6192831c8a5f2754459803508d614bc2c985d5038627bc4f982e102af27a40338203118a055c43189f585e223624f9c46b05ae0b6423589ef13e30b6c10382d7087e10ec14a828493df05240a0890d109a27b61c6890093d327a44f5c2ef11b127a617088b308d6164c2ea81c30a5e275401a88c513d2052409d890d10c6272c03c89d093d311ac23682df05220bfc4f3c08700d502b605689c5811e2712056c02108d60b5c16d826103d6081c056889709a205e40cb89e5894213b24f1c4ed13c3018c25084be93bf263c48649dd88d609dc17882d693a70484235812313a5276e0bc819693ab04844ea89d9876624324ebc2d910652756235812f13a7040442649d1842e273e03184ff89f2127629384b682af11ac03c821709f213fc248849d096e138403189cb121a0ebc1da81570206273407e884c8a8b213443189cd139600cc238838d0a8a03c408d84d9009a1274192851706392736081810700921fea4e5c33712012726235806500ce0b7a4e3c2ff05b527164e1884c934b063c4d249c388d604024e0c27511b10b6613b88d885af0b6403482d6937f0e044dec3ef08b126d622489b49377083417349b986ee11724dbc34b06ad26d612282589367110c240846288c3110c240846088cf110c14c84669363026c2218247054609624d7c14d013a04624d6c15105d126ae14f89a9888e091c04f8258856f110c230423788d60ada112c237044a01aa4d3c37106960d524d2c4490536095a234c48308d1268e10c89a189ca267e29384f8857311ac15c499d8a3e133a4cdc24704ad26662428468932f11442334995888611a24c9c3c506910f0e23586a8877f0f0c1df847e93231f2c1c687d087c711240c783e2931f04f44c6c3c5075d262e1cf847e93130c641c74987872e11fa4c2c3190725260e226845c930311744bfc42b0499102e204840b00c525f6109841c8d7b090c15e82b08d670e8c1a7838e8d631ac41bb83790d651ac635883810d791946320863f07021942320c37706f219024bdc21303ad) (ReplayFast.packedGroup 6 0x48400f846b01560e8c07f810302a92a1e03182c9097a147c28347fd950e1ff2511ca4b026e206c0a0882905c6050c4178a8b024211ac4e88821038219c23feca4b0ffa1f740058143105e2a2c0a0882903f604dc40d80750242007c546849c8ffb292c0a1882f1516050441481fb026e206c03a8121003e2a3403184b70a4e128c5248a230ff92a3601a882095170cdc4164a87826e050400f82671016216403a80270946149c25b8a87151307d44514a87828204dc42c80750286238c090801f11be00dc19b8062950b0cdc46f4a839172099c4114a4d88d6080c5264a81811e04ac01a82af04ce03bc5398a7f93f6135a53ec99f0cdd27fe004806313fe124a27bc4bf038a147427b4a7b909a0abc4594a0f941e018a53cc4b900c5291e03a806f10a2291c3f24a7791360abc45c47ef8206041c53487ee94eb28b40a94a73811e029a538c34f07460e42537c46b0282080c16d4a6d806a0712535c01f00ea04940a980a713f6137a534c07f03ba0122533c2f31079299627b80090a3a127a05bc46d016e02cc17d4a63883e104a530c46b05de0b5a52fc841149620a252eca4b107d08fe11f824e94a723a420b88e6933f0b8452983c289e313c44cf821694b70a541404a598046276c41d4a5789d2065a52ac2ef107d294e33182bd0d9127ce4f983c294a323240d281a910e6073c45c4a4f91be0ce44744a4d82820b7a51dc2a505f127ce4f98a3b149a293a015c311002200aa527c663052a20fa526ca3b057a1b24152883e94770aec51d82bd0d9211b423582a5149928ee52582bb1475293617d813702ce03f2523c137022128ee21f843b0cc6068414449f3887e10ec1598243047e198c315828d147627cc5258282947710fc21d846b1082291452382db028a28ec1424a4b827e270a524c46b1491202e235800b001a1fc44058a49822603fa523c83f05220a6c2f34a458416080c4f34a27944e0bfa4ebc07d13ad290e11f82b2948320ec1fa8844947f0d34219499193221ec251ec1ed03de220251dc46b03420b5a51cc337111d09de235814504ee0b7a51bc065009128d603c87de944f11ac5134a2f847e09323f1ca2f0fc61fa2519c52509d128c603b80730f4d28be0ea81d110d128b626f8a2b8a4a129a514c0351101289e16d829105bd288603c80770f65126623582a51441124603184bb093213a425b84910946009c0018198944b13cc0ab82188fc7073c3f14a23801a009a510c29505ad287e235843f087604ec4fb828505bd287629484ae939f273c10c4a1b84c2276a4e4c079131e214224ac0371392008c0a283b3115a11ac097849500c6274425d82e109320b5c27482610339272603c807710a602ec3de4495828a0ecc456838d025e00dc01189c3039a1254031806d00ee01cc3de87e9141a012224ac1cd006e008c25c84bb092a126426a851509d206740cc8261000e2724078831d02060c9401d804f0fd1286629484f293e327c42744a1782da0bfa50ac023018d284e18183da9423048c0838063007e283e25b85270959283623880bb016a0462505c14500d5282625d8062940b008c0cc4a01832e023c4f7c9ef09d5279e02989c188760f9a46bc46d08d610fc21d828505fe0b5a063c1790331016e088885480a711ac103805302420b6c16f829108da0bfc09089e680a702b44e08053040e016c09d89e680b7081c236846b00b60bfc16b82db04fa052445a81f9006a1fbc0e8807311a6209c19d802100c612dc24884f90432105c46b405b83f200d4103846b034a09d40d682d705be0b840a4814500b6031c00287df0fba1f8c2e187a6818f215443687bf0b86208a002c03503a201cc002405b80b60ce406349c1840e02b4235889f04ea270416f49c78676263c45644fb804e000405341578a5213ea029c053034a014c056846d08d6055c0908149028a050409d82ff05ae09840d38827116a27644e349fb8a4a13324fac4cd13e3149425d49c78f8600840f98077107e271c04784bd13df26740534157840e055a250c4a10a0127ae4ef8849026620624efc12b025e20ba002c1f3042e274427c80050042124441084f1038e27761fa882c93b300cc01a883a80a7081c235805305be09d40abc15700d527164e2886e93af045402449c5839e227a41bc5270991014e23781e3015a01940908149028a050409d89c1006a07e4029886d103a20dc427887b00f20cec4e981030091014e05689c103f200d409d81450292048402988551046230419d85c3138a1efa4e9c02113f527160d688b48b8700840078075093b009c031849d0945014e05689c102ee07e401a813b028205140a4812108de078c23581cf00a6271413a82d705c2085c27c849109e2071c1fa882d0042031a029c05300f2170c42e49c7904e234c010833b00c5271641380210b8623324e0c13b028205140a48121113620ec41088ad10a607cc0198021067601e403184b7092213e444f81f308d609d416b82e10436241e20b88b089b3147c26c45c383f200d419c83f50b86071c27984950972018c03c8835071a217a0abc46d08d6019403e89c6818f07e401a88bd10ee217447d81cf00f20cec4e840ad88de055c05681e3018e0bc446c48f982ee00d447c801d00110bc623582ef04ea0b5a063c0ad02ae11bc06389d310c60bcc0f1422d9342085a063c897045a)) (q (ReplayFast.packedGroup 6 0x123c54e80a500d221941d0815f003e211c464800505ea23a42ca8a8300ee20022cac069082611ac46f838d0cda1b0411585950382228a17ac1951082237c1c686c107ea228a002c195108200cc54e812100ca007c0ae82f5150601dc0f7880111d20cec4e881cd1146001402487f0900307bc0348413082a0664267c9a104350b9603480a504aa057c2478195143e20d4267880100d2007c42b82ef10aa01dc17288630826105410d84fd0a4a13a4063885285cb101c4f3415f84aa02940ca806902be21941728841143e20d2432c13d02922162172c069014a09540af83a105c2123c2678a89153a007c0cc84ed0a3a237c19b80330242007c25f806300ee0b92423ca9d0242007c5448a00899f123c12a80a500d211ac50f82d704c2133c400c1f510a5133e00f8121099d0e864718a1f10bd057e2478255014a065421f843b05760a240af83a10a9e099c3f7c46b0c7217b615788ac8a9f099c0fd8121003e04f4267c4cf14e514c60e681c4899f133c28f84eb09f50e86424813d1069057e4cf82670cae07ec15d80a5032a0e840a5815f032a048400f85310caa0d941d288470a9e018c25d852509d229622aac52514ad153e0ca806500ee20f41e58a410692107c426415f857602940ca83a10296195c26480e90a9e057c32d83a30ca913262358638891f0954052819500d210fc21d883910a2287c09e82891112224c2478499071a223a24cc46b0cae0af434e448f84aa214403480a5143e22240ca883908d6220415781610ce1095612a848f093213241308a61110d132624c8255091e05244498a391452065441c8075024201a400f8a73099e147c25e8063110207e45318896893309540a680a50932235a247c46d08d62a5c13082d7029a123c24c82fe891f2a5c130814900ea065400f8a61107e234c019808f099221bc0078175091e129a264c195107e00cc03a8121003e1fbc44f89f903ea018c19b88cc894f007c54f42558aaa01d40ca8121003e09542538a990bda210445c808f14e629ac2648103020e149c47087f1094600a4534800f10e517b60908255094e01d44f744a784aa06542aa8121003e20e44448a73099a1494282888103ee0b1615782c484ab053405281950296155403a8121003e2a8441c88890066023c132888715461f9454a8103020a200451b81cd110207dc157825514d22194067800f02ee22440e284f509e6149429484a7099a137401480a906ea056212ac1951072222444082af1002221c236846f08d60bf40f18255049e17b2552ca2b09f92a560ca883900ea048454a4aa3832a20e403a8121020e2a5644682af110122360478033111a03ba2aac46b05c22a5413082d70aaa2a861338a9d11c20654420808f006601d400f8aa10052123e2518527091e0022550c01111b92a760bc88a291c30534052819511c2052a54dc3c1075923861d683c111c20c3c46e488d89aa14a426e868d82aa0ed41d6455585c211ac54a826105ae01d40a681950242007c2388839111200cc04782bd110e1554081811901de027406784d709aa1a3444885250a52133426e80a906de05522aac195107211ac2aa81051002033c448888d061e1a0254ac075014a0654090801f152a2a5c41c803314e6132426785270a3e128c25e8a9b00c62a744328a9f801e009a54ec075003e009c00587e514d228f44414a9b887e10ec51c889302920a244448657133e0c6c4474a9980ea07bc2604a95952a2a5e00f8121152e29cc26485270946133c28f84eb00ea007c013800303352a5e03a8195024213040fa883a952b06540818075014a048400f88390066023c53984cf099a147c29284bd09ae03bc078888f0066048421f843b071a224c0a482891112267c15f831b00c52a4e00f849c901707dc0f688b88fff1f7c52487fe8ffb07dc0fc83e511d106563fe8195026e050c0a081211016224c471885f115a234c01a81f7034a21ec2e18a9191f60ce41f2890c948f0fd447d480b832a202c4408195152228e40a08889148e048400f803503ee1272548c00b001a1f9452488008057007c015480b90160cec1f289ca951f07fc4594a8d85c6086a405c80b151a21dc0d288cc951b050440588df115200d440587fd026e04840fb85c310b9202e3fe80e313e604dc0a08121006e202c1fa88a310a607fc44f81a511b3170c434480b90160f9443f81a511b1202e01b87fd026e050409083e511d2218c45981f70b851ff60ca80e313e6292c40f8821105a0fd41f28832832b04dc0a181411496048400f87fd032a206c414882f00ea07ec5458a8d00c612ec29284e913b620820cac137004a0654405807514422152405c7fd0242202c4f7c1fb098113ee4ed88528983007c27d851d09da065c0038003098106563fe81430242007c40581fb13de065427d851d09da276c45644fb803e12ac26884fa93df202c0fd87fd026e048400f807500de1f7c52487ff10a6022c4f789da832b202c0fd87fd003e065428f84eb0339102e19d89ca832b202c0fd87fd1496050421f843b032a0a2407189f3026e0484034801f15222a3c2988a930456104c3338863081627c64f8819c952711ac31c85870382214a548c7fd1496050421f843b032a0a2432b480b8ffa292c0a0843f0876065414481370286007c405885911c601d401384a90a3e195c547c4e1099e) (ReplayFast.packedGroup 6 0x39c0748103028e0524029819513b2048400f810707e21b34539834f04c20eb41da8159081e000c1f983f504ca237a001c19513b2007c0e5899f00062384014440f84c223a4480899f07ee09921f8c7dd14d214c20fbc19513b2048400f80630976149426684b70a4e136c02988a31152214c41083f114d22362072c053032a00144ec8121003e11ac46b89cb03ee052c0ae80ad03f2018c25b84bb0a4e149426d84cd081e148441780e510bd1486207800511ae06540fb814b02ba02b40fc805313962764090838d10ba274c416440f832a00144ec80531396048400f88d703ee052c0ae80ad03f2018c25c852909e6040c07489c701d2040c0ca800513b2014c4e58121003e235c0fb814b02ba02b40fc8063097214a4279838d10ba041c3fa8a69146e073442641f7800a014c4e588d7032a2764090801f028a241c15781f700c61a8c25c852909aa13cc13480ef000e07140e581cd081e291c486440f832a2764090801f00c612fc28e8521097a147c283805300ca01a41c68901058e0b8411c8415081d272e0348a6308162a42351c10311ae051448381f7055e06544ec8121003e018c25c84bd0a52147c279850704d21a8c48689c790be041c47d87f707ea28dc0e681c88d47241c0fb82af071a240416384c908e211b4235810502a21a8c1e680c301722022483c8e3071a237a46bc8a9071a22b2432c8a303f223a2072c15301ca29ca426c19513b207140e4817710fe0fd443b481990a6041440147e987e60992298c8210fba207451b81770a611b3600f80a88d2b065431cc9f314822132191c3f5064510260ca883b0242007c20443f190a6065441d8121003e11c43f4811b020e0fc44568409828e2084539888d057a054a1f8c38d0ac50eae0fb8a8e84d3235c029c00504d20eac45c83e500a50eae00282691136065441e82af08d622f41f288c506d30fd43544269800a0f941344367855e19c2135c33906d109a600280530a9e10240ca89d90242007c134826b109a218c53d8139027a20cc486808f1396018c25c852909aa27b407a426b803e0654002840900a6153c134881906ce0fd41f9836904d621121b4c63906761b32135c2af08d61a742048195000a2764090801f00c612f428f8507059609ac09c882d04ca0d3c34a426b88de11ac42b81a5109e078c0e7859284cb09ac132843286cf276409088531076271c09c813d00c6208445684b9097a14a428f84d50a3622a4156c08f071a0fc407a83ab055a0da41b38432903327cc40c8853027a22b43c1838d1151206615783c28d9b04f447d426990ca210447488a304d2238a204c00500d2206420980530d9a10241718a528813206400280690826014c236814d05fa1b34483854f032a2764090801f08d6273c2048a7b0cda19bc4e8831b120110260ca89d90242007c20449cf832a2764090801f11d210264e884090d91241e034841314a6084c364821308d619c40348413032a29ec0e089068d9b11b40a6800500d22064209805305fa273c36682e314a2228a4e7c00500d2206420980530a9e11b40a682fd0d9a0b8c47489cf0672237a4e7c19513b2048400f89ce93c712dc031458985c60abc2c4481988da11bc0ae84248a9f202c0f888a289ff018c4e784b70a4e13e454688a3039e21ca0afc4ff00c505761f28005832a0484034801f02ba057c0a281391382104c20a854f000a20e44288889112628e4019807500c612dc29384f910322a34441481980d2298c4e040059382057c09c815d003e001440c885f00ea235c46082e3100205e445648d780d2298a40cc54f02be04e40ca8121003e206441a80751122225e4ec883b02f2123a448c337108920662a780691382104c0af81390242007c0198819108e21a4247833710b921a603b841f10a9211e0bc8852903300cc002854f00d227042098121003e01d440c800302f222a419b849c903310542478199066e1394293841f09f22a3445e47ef80c60b8c27fc4ff043500162a7815f027205140ae80050242007c52f8859153a238c01980750d332a14247454f82be05142a781fb1511153e0af8145111207dc44044cf85c61b0a172c38d117909a617288de84c709a41318432899311ac42c885d055e0fd41c6869882bf00140af8820891f278c0cc415f800a05744178a8b103e057c0ca881900660484034801f03ea123c4198413033213b428e84bf00c601dc20f8822891f00140ae882f032a206441682e5871a09561fa878282bb00140a3881f029220a409e881b087e10ec144815d133e12640af8195103200cc0fd80750242007c12a84ed0a3a12fc031831b105909560fd819882bb00140a3881f02be052441481fb003e05740cc415f82f220820aec147000a065440c881f029220a40fd812109d214942828821055e0b1a002c43f0876029412a848f02be001415d826705120b9426787ef00de153c15d80a5032a052c13381fb003e132415782c9032e05d444d88690fd229a40ae863c8593048416447ef82421b0613389ee8c730ce442e44cf84aa123c0af800504ce029421f843b05760a2417284cf0fde153e133854f05c916561578638899f007c0fd826700ee0e841728033032a04842648a7b06762a1a1d0c0690826105417ac4cf03390b960fd819502422964164c4e90a4a14141644005832a0b94420825510b2))) (q (q (ReplayFast.packedGroup 6 0x7d44ed42c78766238a156c9c104fb081453142778a521452135c0bd050109a6056820b000611ac16d846d131e289a132c06313ea02a2131c98f10b107de171866e800b0394002414b84ce1302073c1f103f6220a072c0030765014e100806a800b014c47d80e511c6001402989e7000611ac101814b05b503960028053121a072445640b7889e10ca056c0ad11d1014e1c6805303ee0e34454805303d60014480838b081604bc019801f08d60abc35483f3016e080445e807700c612f428f850705960b1c171885d119a099405e815c816f00141c6890111520abc02981eb081604bc019801f111e05e405b806300ea2174072826704d20572072c01f0596155428240b7871a223c23582af0d520fcc1c5812f097a147c28382630595014e002838d12020e2c205812f0066000c00f846b115207e402988df05be09840728063097212ec25e85290a4a147c27984cd09d2141c07380b681cb01d403b80e510b9014e035808900a509a605e88cc83ef291446f40b783f2000c235888f03ee237c16f8261016d07de447817903f204bc01982af03960b2c1f98262816f007c4ed4005816e001401988fb03ee07ac10282090416230444988e3115a01dc0bc812d04aa0c6c1e14255803e123a0fbc0b711f600140198003004a11ac209841f118222b40fb812d13be238c13b82df04fa06f20fbc1ed00ee007c1f2889302f2031c24784e90636149427a81ca832b086c4d089da82970bbc46940e784fa29cc0ae40b7816e082c48380b7071a04bc002803301cd03b603b806f0fd9039e104820503d6007c45488bd111e10440bc846b033213a429286ad09ea14140e28213058d02de1c68003003e11ac05b8413082a107c46f88a9117a0b6c03b81ed05c2086c27e852509d2031c1f2888e81cb0bcc45e40b7871a000c209841f00d6014e45e88a9057611b4237846b010e020442e82fd0fea0794027c1d10b11001607480ed009e0014029820b0bda238a029c82f000611ac2f688e305be0b6c13082e114d6217c4fb88d2800b0014029820b120d014e002838d009e03b4074800308d6057446f82df05b609841708a6b10ba0f9450f404f809e17b4471820b04ee234a027c003003e11ac1c68005120e082c16f82db04c209f41708413082a107c44788bd00ee07bc17a4005855e235a001c069032a000c03b8005107a298c34a400580a611ac34e804f027600141f280b7055e23a446f83f500a61bc446e831111cd02de02986f3114e0c444584053809e04f409d890700a6235c157846b0d0223b418888fe80a7013c09e8069000601dc02980e511ae04ec48382af071a0fd409e846b0cf623cc188890a80a7104c20f82e51181013e001807700ea001442a804f05e2215a027c00300ea21740028853009e218c1fa807710aa015c0ca89d910b21324157885f028e206c04780530346213a029c01f001e05dc53281ca809f000c03a806910d2104a001c00500060f9434a400380a6065400289d90242007c001804f027204ec09e826b1396018c25c84bd0a52147c26a85150a360f9407381f7016d03ce12a88de816f20cc05b88e881cf228c4548821115a22cc1568782816f023c15780f4809f000c0ca800513b2048400f846b016e05240a3826b04d2052c02780e709aa14a425c836900c5039e07880f3011e0abc414404f800a0524135819513b2048400f804f01ce018a0a5c269016e0524001846b0206052c19183698756293a191c103029609a400280b7029209ac0a38003032a27640908065003e018c25c852909aa13cc28a836903ef07dc04780f5055e103a0fbc3231059052e1348005016e05241358147009e07da05bc005016e09a413580ad03f2014c178889e816f09a400280531396000c0ca89d90242007c03180b705e202b444f819513b2048400f8063097214a428a80030646233205bc4bd0a3e146c25c85290a2a13cc26a89d9024201940a580b701e60ea4157849791d2103e19188de875312f428f851b097214a428a88a9115a0c7419283a908130ed41a240b78242019408180b706d20fc442c810711be1fc41fa8321064a012a1f8c46b07570abc34e436990c623a44e682af039a03d400381c4816f214c40c88ad0752054405b86c28007014c0ca800513b2048400f8003027204ec09e890704d6235c4e58063097a147c283826901ca057415781c911f60e2c1e187e905950726157846b06d10576417838d105903964f6890c8007001409080e50292051c001826b03920eac1f28a4f055e0fc4446815c87e320cc19c882c87570f94027426b8ffa228c1f283aa8393000c0728147032a00144ec8121003e018c25c852909aa13cc1f280e7039203bc003808f0396277441941c981ca000c07384b70a4e136c0a48121055e1a3442c40e78976149426684b70a4e136c0a488a30812214a001c00304d2039c0aec26b10c5039e027806101ce03a40818053032a2764032801f020e057419c87f514d228dc43b81cd001e05dc53281c482bb041c03080e701d224044e687fb063607340ee81c910fe23e427a8525092d013e45483391165000e072814902ba000c1d58864800703940a4814702ba03a4081819513b20484032801f00c612dc25c84bb0a4e14a429284a309b613cc28a84cd03ee000c431885d07ea0c7c0e483250076073402787de8007) (ReplayFast.packedGroup 6 0x13e001846b0fae1ef43d983f5055e07da003c2ad087e10ec003804f111e22a402e813905120574416405d915205e401188bd10ba0b8c03c8800809f001c0348413055a10fc21d846b009e04e409e8289018e0abc02e80d308c205840b18255071a018448186370c8218ca063c13d0272039c44088ad1042008c1c6826709320b240ce404f800e01a4209841500ca0ab4073812d006610fc21d846d08d60bf4108814705120954027815f055e086c06388511392207c1718a8d004219bc280831b13c1031e157812d0066008c0bc80c709da13a428e8525097e13d40e581c506360734031804900f2040c540881a8437039c096888310462a0c4ea415f828e086a027c46d055a0bf421f843b000e08440a3828904aa039c096803308e211bc23581e50236086c157815f0446214402787e48447008c0638179004613b4274851d0a4a12fc27a81cb038a0c6c0e88a3500c5057e21f843b051211ac44188551506057c3f6421b81ce226c44088531042008c171807904ce0e82108c46d055a0bf417282f511260e341794007855a001c10880030f960344466421191520abc45e846d05fa2174171846b0ce1001e156838b131e0b1c13a8223043609a413a82af010e263c073812d006611bc235838d1126008c00385290972140c1318063058a08441b488d2858b263c09682c501760182131c0d3131e240c238843708d60c6c06288f306c220441a98688800f00cc26a84f305de001a10dc98f055a000c02e8991017a086a111c2af055a039c096803308de11ac0f2826304460744039858b0a56163c1c6831b1126018c0bc84f684c7000c235899104c61e9a13ac98f00061efc13a88c0858f263c00182c70f790e2e15680e7025a00cc236846b05fa0e2c440888310a20abc17180790a6619bc336831b071a018c44984b7075e149c1da84db02b10e2e1d982f486d3164c0d981e285eb008c23682ad05fa039c096803308d60b9417a82af06d20bcc1c6885f05c601e4337831b00c612e429484d509e6001c0e7887b0366234a179c46d05fa10fc21d82f286d310fc21d88c1071a0bce10d82f304a90bd623682fd1136214c46b84ce85e702fc14442e5800611ac3de87bf0f66264415782e485df073402489d70206204404680ee858f22b413ac38d04d3034410d422388de079423587ed0fee0e342c587e30366086e21f843b08da0a0417c8254832b0fd453e415f820e152a0aec26708d61652079c00313220fc43de4041941e0102030c38d02ba099c449405d887e10ec144800308d61ee43d787c513220e2a02dc22300d5001e0e2800702f203d4447838d1125000e0ca806102be065400140058a3e1312001c2c7000a20e441e800500b6015402e8061000611ac079821b1075016e0ca806100b6057e001846b040e0b7c13a8005107d016e030843f0876057c1348a4b00b629bc52682ef050909a603b807500c20014533883482bf000c235815f020211ac030800303d60b6c002883903de295441e415f88d6057c163806105760014422883905e60cdc19c826910910bce0028845006e0184001801f08d6018c25d80f31076149410584e914360b7a163c061000a000c21f843b08d6080c16d82df05de29741424061800a000c23582f500c20b1a072c0e5106503b645e889b07ea2312030c3e505e6065407380050006211441c83b3000a20ec0bc8037107a01dc00f806110922244247405b800601d403b805b01d90c8e405854f11350bd60808840858f000c4e180f2832b11ac0afc003020103ce002863881cb0fd44104061826204d44178a4b10910016001806100da001417989e7015b082c035400582be0014072819501e602b20cac46b000a0eac0afc06100ee226c001815f04020bc20afc9c101cb09f4030807706d1018617980e513ce03940af82f3000611ac203820b05b60b7c20982e104c2105416381a10576018413482f5032a28e44494195803e065217ac8bd066e2302163c407057622a419b826911590396002846b01ca0eac16342e585c619b2163c15f149e0f940af800305ca2a1416342e5800a0bcc23682e514760952172c43f0876296a131c1d10b15095624c86c281cb057c454833701ca22b20afc2f304aa279c12a800308d6082c16f81a104aa082c179800308d60ea413181ed05ca104c20a82db05c2101c15d8033003e09a4449812f02bd0b961d4826303da000c12a846b0437082c16f826105b60b8400f89db09ca149c27c821b082a104a131c3e50752000c1798255041622a423582df04c2101c15d803301c6007c4408269147a0b9424a89ea84ab0ea417980050066007c131854f00c612e4294851504aa0bd41f8849685eb09541d482f3000a11b423788b3084a22c420b878484ab0f9412a426b803e009a12ac9c104c60bcc019826b10160bd4444817904a909ae451826307520014019801f087e10ec0f88063096e149c27c88a90646105410d8a8d0932214c1358288864700cc00f8063097214a428a80050826019c4f4834684c704b4091826306450ea617983a913ce0ea415d82f30066000c00f846b080e082c16f889b04c20f94441826903ea230409782e487530bcc1b4c00506d10e2e15782670c690da62358a770d390bce156820105e50c8e096812f11c50bd600283f085e7000c178c08900d50b964f880628597)) (q (ReplayFast.packedGroup 6 0xbfa1f9c357085211721f8c42707a90f86225845c87bf0db422e43dd86da0f1604e815283b3084c0ec43c38536039a1d7c3cf07f10eae1a6839282e7021c0b943a9802201dc188802887430e6408f4321880a0cd2165c067082500c6018832102a903d60e7817701e9077e0ef82ca87170e8c0aa4369848a03921b3c83713f90d8e211842108fd0bf603782fc82e70f140b9436184920ae2168c2d100d50d7e101814905e10d760a480ac8647055401f8321943a137218fc26309610c76516815485fb002c13542f584860aca179c1ef082e268c50242ef84be27f2172c35301310b2e199804c81eb07b451280f48437086c297821885930204024404f806a073c0bb804e858f082c16e42c5847a093215ac08706890a1e180835484ff09fc21e8286802b008c00a404f83da013a157c023091d0ab60388a10851304942e141c783e22a32016c01f005900a600f802881df00cc07740f5806a071a078c03301e100f601980f4806300c401e4283806e0c7a0cdc02303350676011819c8153008405440ab804202aa053c021014d09d601b831c84d300dc190403f806200fa0e5c0350395098e29284c284bf149c4f1425d8a4e144a12dc5090a450966284851084af147c27042238a52088a12ac5290a1908b629484e28013126c004422389260022013c075003e009a10dc023059508660478021102d0846221846883ef110c4cb41c9888626620e2c085069106660438992832f112412d4195889209720afc44507b9057622283de82af11141f04153888e0d8a096c44706bd0446223835c81e7111c1b040ed88920962073c44904bd03962248256818f110c231407388861192031c46b05690186228846080bb11244cd404f89e2071a013ca75004d01060ab84f2800f149c26940038006001c466401593b607041164007800e005423581370201005600188c9000e04b400180c7006e038c21f843b14960a0c4f9846d05f2095418d8015034e0c8c0208323116a215c098802100f20b8c4e289d0808300dc525881b1046065417180e4802b001c071843f0876292c001828313e611b409682f904aa0c6c01b804f00ba039c03089c30242005445a804110ae11ac03c82e313a2018c31884bb0382149440184cd02b90106003847108de292419a40159496206c41180791445000e09680071496000c02087cb11be22f441681ad0366039c010888f10ee099c0ba819709da147425a80ed026e044429687f5020600c403981d5002a00f2076c007025a010400187cb035a223c0d9887702ea237c0738a4b105a0084133819709ca149c27c843f08760a2445e80e313e611b423582fd10ba01e41718631042e0704454404182be06b40d980d11496013c01b80e30082297c4448859117221cc09281ef00f205d44e181430d32238a020c46d05fa292c027843f08760a2401b80e313e6039c12a831b0632065409889c300ca010442a8851109e099c42384fb09da147425f849f00c601cc3ff808b01e5010609880e71496013c0208a49033201e4171806313a212dc0e685270092136c0818152808303b402082e30fc62742020c7ed10da226c0e98015008106660278883100a21b454181750a8a05720caca4b1036208c40e812700f20b8c4e881cf1041057e001846d0f8a1efc0ca81f105fa057a0cac037026e14b408781030222292c00187bf0f5e28c43d387ab03e200840988013032a00f425785290972018c19b898f0fa1065600181d10f79039629a83e501c9057e01b8a4b00061efc51087af0f66008409882e302be1eac045819502861f4419b8063096e12ec293852509b613340ac80a7015209841d18254832b000c52587af004200dc296810302a6138428f84bd00c60cdc1d987d082bf000c3de87bf08de29243d381e503a2165a0aec08b014d04b600182ad035206ac3e140f38032002202ec05d104d031e00187c280c3095418c88270c9201761338886809f0084011881e800f000c003804f0f6206b441f404f800e000c02e804f000e11bc03080c701e606b40d381e3119a263c157846b116a234c1c6858b039e21ba079c04f131e03ca063c00700061ef40d6889e80c3001c0d5800303521f0a027c04f000e000c02ec7c5035a2322027c46d018e0bf4235804f117a217445482e306cd013e23680c705fa001c21f843b08de11ac027815d010a04b40d681a7084a078c1a3819500922834141805d00c2218c0af887e832b11c4237833482bf073c2c4412d825a11b417e832313b211bc44d88b310a60ce403c82e3034e109445884170a6e13fa0aec3e5000d03b603c80710fd9013e00187bf07ca013a063c007000603b40038003018e09f400381ab00061f5c0e487bc81db06ac3e240c783561f2a003c0c7000e000c3d880d1107d031e0038845055a2104073883d08da0bf441a80c70c72210441c89f301da0c6c26740ed806e057403c812700461fba063c2ad000e210441c80e7107a20d403c8127109222440118896800f001c06388c9000603443e240c7800e0ab446f89c1119222e442c8079111207bc01180030f8a031c0d9887302ea03b420a819909ca149c27c8219039e228a0aec41501db104c03483b2818f2164091803311c60cdc45c8079004607bc03184bb0a4a13a445181ef1429018623582af0329001e00389c080bb11ac0768a7714f9) (q (ReplayFast.packedGroup 6 0x19520bec37d1306192200cc01904920d3415c80e314e226143ba401984920ae40718a710e3100263c688830c8e0d344c2803302060aac3898373096a14fc32d823d089a09c4126824f02fa006400447139306196a323c6470e26260a441c2490f1a0d3442e87208e270dcc38947ff87f6055a3b3c2a501c11a763b386f7107e1d4418c869c8ecf20fc38846f7907e1d1a004c989130a04bc0468008886310c44c245df9306177a077c6f70f21002607784d90011047640e83ab0c060c64315407d8232047403e804c8e8b0d344c2473787de1d5237bc6f90ef61bdc1bf851a8def1c8418086f88bf31bdc2fc862106f6183237bc6f70b2b16543ff46f78bea0dfc30446dd8dba18cc35187368dbb1b7437386f68dbb1ccc3a283790db91bde37b83710ecd1cde39b83750dc1010e02183488c2b220c1c083750c29220e2fc888186ee17c243fc3a30c2921ee30e83a30c2d21de1ce80f290e702041a442d981320b640aa4855873a2152437c39d074629c41dc80e3135d202e18c880a907f0e7441f486d86ee0e04376486981c61174214839290cb11540d083e690c70db40a9485f87f610da3f2c4550fc9217640e898490b31f140ae466f812219ba42bc4450802207a356c6ad0f0921561c283c49007084c40148538122053408c485186a6117a369c6d30f2d107610983ef08391ff610987fc909f05fc0ae47938426106a380c3850f411bee38083e907de1bea380c79307da1c02426c36d08bd2126225845a908f10040af46598fbe1962422c18507b109460c282508bbb260c2ee48419306197a41fc09d01e520f61b6845890770aec11b476186f21d82128c83304a120e61f683030a0120d64c0845f030a0fb42d04833812203ca417c4810b1520b6221846b0492114c2204235841a08d2414c34f0e6d209e1a6882386961d72410c3cf0a9615fa369c307060a1b4a211c4230499206631585d50f4220643c6481f88d6262a40ec0e30571206e180837b0a3520661be8817830a2602408c1850999202e3598778900b0de422e480385da076c0858252900308cc17c47ff86ee18123fec15105d91fee12487f788aa0a123fac17f02ad1fc61bd836f0dd91b9e1b9837f0dcd1fbe24087e8846b0534176405b846a016a3f6c3ed0a051fa62298297018d1f960d08a5a8fc7061412647df830a0b121d7c35307b10cb618383af065a074c2c447dd830a16223ebc23d0f891f4611581e28f97025c2e147c582fe09322e1c5c306b11bc6378878889bb0d2c26e4433847a0d3c21945e39306178a3e1c295036d1efe225844d0ca9119e22984668f7b0fa41f587028f730e041bc87628f670ddc4c147b182ce125a3d7c14105b51eae1be845e8f4f110c241847e8de30dbc3b74431886209320adc15b00d51bae1b9837f0dd11b6609f80fa8d9b0fa422f451d8a3a116a356c6b30eed1aa61a6854a8d470ddc1c086d88d3b1acc39c4437888610da34cc0b101bd1a5622589b88d1b112c30b4689860a269a33dc37307c119c61bd836f0dd119be0bf82528cdb025c1274641880e10920c6c18d02ad18e618283d88c6f0fac281463586ea1cd2319c37b06fa0dbc3754631812e0d6a2f6c22903d117ae1ab85c38862093a2cbc9830bd516561bd837d0bf100c60388030864701c419144c180461302294c08d0a5114b6011852c891f05a424744b5811e12d20e3c079038d14ae009852a89e70a9c27942c782920b1a0b9c13d02e5077e04081de8b27091c03144ff813613fa2c7c44b08b1162e15480c689db11442764589860e0f622aac39502a5153e03d804a85470a8c063451f8732121c28f454b847a10ca2a2c39b01e50c8e00983228a6f139c5024525878e149229ac44708860e22299c3c1069114c609886c0863b049403a831c81b70f0406d452b821614aa296c03502f2088a295c071007d14a600981090131135e13184d68647042c191431f802601c418f431d863a09aa293c1c10d7914961e4847e855f05e41574523830a094a290c1f51429147e1ff847e8a3b10ac127417d82fa05ec21942ad80660ab218fc10b063d146e1a68354863f00fc18f80988a2b0fec0af4513880611fa288c23d069602da0c8c4030322055a286c0e907211426235847e8a0f122c23f450588a60a5c0394503860a14061e783d489ff0a3c4da44fb92be259c1fa896e89ef114427444f58316039a279c485070a01ca278c451018d13b615284e9890a031a272c38700e5138e0b882fe89c305c417d44dd860e0d5226ac3190d65134e4a38945020e248a267c23d049d0c5e18b89fe899b0f3c1eb42b3848603a415944c9869a0d5a1b5c427085a0daa262c1c10561130e01b833704bd13060fd8135141112fe09d806a897b0d341c843d9879e0f6225dc21305cd12e61c6827485cb006c17244b78116023c48b42658042099225ac12b01de29fc05444af88aa1102020c1ed042e0104536449f827e02c2197c03b065d126e15d8062859b0b3424cc24900c5125e1cf8047023d12561c3821086bf05c41ca835e89270d2c1b78356891f0e1c1cc83cc88e3089c17f446d854203b2234c09b01d911960c580e488c7027c14e80ec88c30e5423f443b872a04421afc3cd05fe0d7c17d4437890211fa211c42f07b11086040804c881f122411984248817121c23f4197848a065a1fcc4890466) (ReplayFast.packedGroup 6 0x5f42a0824700320944314444f82fa150412482470afa113c1be860b0c9a1f7c2d8444f8a8209242be817d0bdd0946124836082fb113c0be839d08661504124823b04a2178c1bb85be889f10cc2a08249048e006430a859682fb05f42198541049208ec3f1864f0bc505f621985410492091c00c85950c0e05f2219c0190c220f3c2a082490c3616142de844f0866171230dc6110afa0e742a0823b04a118462a082470c35150630885410ed2112c22d83ed0df1184600c85410f210f861f087688a83184432f838106ee192c2a0839d0b360db40c282530122054a2c0c9830b01197e32588350c21192e32583ab00321852325c64b0756150443786168cb71224400465585761f92327c37706fa16b2325c6110c8f1a543af463d830a188641982528b1318bc2c485da8c23184415c80e3003229c43bc461b803218ba308c0190f0d18363ef86428bd3198c3ef862a8bc7260c2c345418afa00642f185e910321fb430685410bf518362e383af0c39181e2cb8983075e161a2f4c5e309fe17a22f7c9830cc517a61be845f07da179e4c186428bc71d0415c80e314e21ce22bec019001215f43cd45d1854a0fe22bec0190afa176a2c4c7df0cd115f600c87a1003215f420e862f030a0f6418287088afb00643ab454b88961134329452387c2194a1d7c1850a460ebc4c0454186fa260428d83d308bd14464c1857c897b205c2f1442784ba12b21fbc42707ad0c6e183858906360d6a1b0c9830bcd0cb60c283d906a6094a153c4dd0e39076e1fe881e8033076c00c80090f15076e00c878d0032076c16682a683b700640ed832d04921dec3b48721069e2172196c019054f26c415341db803226c41cf82a7049211ac30086c50ef617343b481db069e20741c942a78b9a196c3ef862283b7188c3c78185055902de3ef864a8033002400c80b70ee21dfc1d184510a2213cc3a640b786c2006442a82cd08d6076c0ec82a7079e0e4405b860d069a0cb428889890e310cb61d1838d0b7e0cb438c41db83b60a9e3c187750ea20e8c28841db890a0f3c1fb8391054e059c17f820d016e0d3425e898901c614442df8719030a0e7c0ed451186de0eda05bc739016e193a1fbc3cf07220e8c39c87770c6e1bb21c8c75f0cae14443a04361803226c430b862b0c3a21ec1a789890c0629c41cf81670c0e0bae071811883b30e7c3004019801200640ec877f0e4a1e5c26a877083b300640ec89b107220bac1b083f70c561e7c0c28481058a1fa433143f786321acc30b818507b20c0c37642eb8c061c6417585aa872326c400c87830b8e187438f818507b20c0c379438f86320cb218dc09102fe06520ecc0191362076418d85ab06c3175426a85be86370c6c1c7862b0eea061453882c501c60d84331438f86321acc19688550e710c6e301871905d7061453882c501c60d8432441d9936207642e342ad92f60fd43c941d983b2187200cc2ad00120064071877114e21dfa156c01901c611ac1cf860105d60ab40c142eb8b7e29c42e342ad93620ab430e8a710c2d0ab60ec8a710eea20441f586ec83b31e0c40883eb0de5060e3c28a710eed006600c8009136211ac1cf8601064a1b1c31387990f2e17442a087710efe0e8c1a78391071e0c6c0c183610cbd060e109844f0a960b1425d82ed07ee060c16182ad03b100664d8846b073e18042f7883b08d60e7c30083610bd20bac11e801905d10bae333858704260614175814d03b7076c01c811a8bd318f436186bf0bd21b222f7c62d0bde15d430b82130c0e04640a6883b05d5181e048809d0926183a300c3fd086d17ce182851a8bd30f3c05bc23d069e02da2c5c3070a3514fe1838500883b091c1d5c29f08d103be0c7815c80130eac0048247134a211c41f841d0e8e10741d580ee883b20fc1d58009083a1d5c3718381130613fc327441d8756002428a82470572038c29f87870d861bcc2e3841d0f0914fe29f881b0d6e1cbc396841d0b5514fe29f86d68757211c2c583ab1362180a2c5c3ab107e26c42c5453f8e8a14fa2c5c6230b1617ec40d860e8b17181c2f98301134e184229fc81b0e0912d63a286010de50eae125800909da0eac004883f096a145422885e9108e14fc32b82c502fe055c23a858a8a7f186c29f83190d6605740bf82c50ca914fe32486b70b56084c29f80e30c19186e39683190d59183653887190e8a1ce2300c301134e1d7a25ac3ab107e211c25a45e9905a002225ac7510e521c1440d87828833084c20c43ab801213b41d586c50b9a12d43c782130a7e0d8432d453f847a0b14176824f02fe0534048815708fa046225ac3fb0572055c11d87c48757002441f80e30756121442b878d096a038c29f43ab81c620fc1d5878d096a14fe39087450ef512d639d870d130a0d3c39943ab801211ac200839f086e1bdc3c6878f0802038c36285cd0ef6084c1d5841b07ea1fd44bd417d8bc21ecc302401990a6093a004c0090032186c41f86070cf6184200cc83f0012006430688470c0218841a6862910fe262208ec9830bd10066004883f0032183c1be811d0492165a08ec83f108e002408e860e803320fc304867b0c25002642380090f0e1e843c8880b0e5d0026004801902fa0df4138c45d085621620bec83f0e81006641f873b0cf61d62004c8470d3a00241be8019130605f433183190d66))))) (q (q (q (ReplayFast.packedGroup 6 0x9e413984408bdf034449145e9924217960da8922855f00d415745e381ae248a26cc1b31245052e0a5891489a706944914189817e248a0bbc177039e06245218a6c871702140df424187fe08ac12041fb83f6134a078c12b133a136412b80a9071603c22f0c2b90282018a0a1c163079903f60a180fc8bbf0c0c19741578f8a055a147c1a10379065e14781968bb30e8c1db45d5820e055221bc1a104561f0a127c3ff086d02760b3809d092d01fe0f3807f009509060c581e281270904049824e82f705d40bd824c885f10bc12645d3861e23d22e5c4450886112431280970acd17260b885d08b8b110c223877909fe1ce22e0c29511a9167e22184470db90cb62248443088e17e4222832d030a1bc43a5459b888a110c223874b0ea60fac370459582ce1d9a088c39b0221129e2ca84a685b3022c09282d883f707ec2cd859e8b7f0a341b441fb8216167a0cec1fb033916d603780288b630a442d7c1a1036d16b61cd81528b5716ac0848105127116ae49a810b12a5167e49b81051265166e08489508b3308cc1a34597811e02a2013c2e1004d165655282168b1702241a34589889a112c31f453780ca0d1a020c177039e0102296c1f50a59013e490891b009e247a296c52d0a6d161e04f80e68b0b059c2e8458388ea057a28cc19f05bd0e461f48390874f0e9c0788a030a310b560b082d505ed1606119848914750a2e14589b48aff0a2c1b4457d871a25522bcc211132a12041a4441d801a0234082807501e21414014413382660d9420e4577811a048c07844e5857e0b9a1e2c39d078903a60748a7081bf0a9406f426d84860af4136422f87fe1224117842485a3011c168418d880606321afc40102ad0a6622984830532139218bc037062d070e245835e802b070c00a4575824a10722b8c3830aa9104e03484128a8301ec02645118ef21c241b887568a0b280c2524117822e127c06c44ff86fe12f61b986ec891f033c06681bc87bb0f74367444f88d60c6a219c065068910c612380ec83af07040eb441d811602a2205c33d08410d361a685da87bb1abc15e8668879f0064411873e875f08041f3437b8dba11721a6c7a103821aba196c59f0b960dec2d943218e420c643bd431b8732102a0b2c09b01cd056e0b2815a85a30e7c19042cf859e0b42128c3990a0d02de004833d016e0944196800884a302dc128834d05430e3c3d04251816e0a8427f831b04a20eba1d9c8490e710c6e05b82a10766176c1b6831a87670a841a684ff0c5e20443d183eb0e110d3605b836d06360a86004833d016e0024150832d86da0d32150c2a1083a0cb42ea83cf0b6a15d42c385c7089a1aa2196c41d054202dc2f4825184a20cb41f4837f102217ea196c37f065a17da128c25107d21d521d7c3af06fe0dcc2cd43af8b5a0de42cc438f8dd61b7c1bc8734856f0adc1bf83730dc90ade39883790db50a8620e8589016e0024241836d056e002415082b886c311742268666855b127c08c40b7855a02dc004834d8732044218dc00909061412156c009070602da153c9830cad076e14d83f8816f02dc15382470492076c11d858106c1076e15682a70492091c21c80b700120c6c24381db069a26040c285110a36260c1838576869b177c183834d0a3615c21a6c38f09790c6e1538249048e02dc18d881713061b342c1431b8d9a0472156c2a70492091c05b83b31306205c2f042a7869a02dc18d8751054e0024243844903b60ab43c1431b87ba0c6c2e3851b060a168218dc0b7069a0f7418d84310a360c141d785fa886302dc1a683dd0636205c30e431b8012121c22481db063611741fbc44b0e310f761a680b707ba16d405b88170c1d0f760048741090e11240ed8711063221a415c43b3930615e21a6c0b707560d3436680b687230fdc22c434d8c5a205c2ec42a78c56205c2ea417d860e05f205bc0b7054e09241238588856f10f415b42a7801210f42418387056d0946408860e832b1dcc26e8726816f06541288757016e162c397425184a20a9c3a882ad8da6146a153c71b0eb6137439e42518572038c4d882a704a20ab42c5851b060a1b42156c70b0b5a18140c2843084a30d3c15c80e30012120c128858b0b56180c3ef87e90c910a9e38f85c70e821f7430e4251930a1c420cac009032a0cf43d087570f4618dc38441958012065412882a181ee120c1d9848e84a300240b6839908d61e9c199811a832b09440ca87510a360c14382419588d600241cc860104a20a840ca85f30e0d065615082b901c618dc2d08637069a1ad41ab839301220ab40bf8185032a17ea150c46b00120e6430087550572038c2da86bb0e720d3c1c982ad02fe061430782a101c90946276846b00120e64300825109320aec36185c709761e12128c783079e1d041c8825106961d7a128c357012211b430e417d860a1b5205bc2a70eb900661a68828801302dc004878b003202dc00486950ee1006600480b700321e6a05bc17d0a82091c05b861f0b92092432c40b7816e0e741ee8251086502de2c2844f0afa05f42a08249016e16bc2bf85c1089a0d3441040b7865a02da2c2c57d079e05f42a08249048e08ec2f28609089a28fc30c444f8afa09460be854104921c4a0bec44f073a0f742a0817d04a21614124823b0b0309340c285808b0b09440be80190ba6113c1ce863c84a3) (ReplayFast.packedGroup 6 0x1a7c01ac30300690b0e14e89a9013e118c21e84f30d4219dc07988770aa211f42a286850b1a014401d82c302be1a7a161c3ed0606250a158c39d02a50abe35583eb0cfd0ab637d87950f7a1e72149c3890dba25da143c47305fd09ce1cc811884d30a7417b426784121414117425b87461bb2118c3710ef108be006807504d5078621e83e6821b02440f08039021908b62ab83ed0ad104ae17a82b1025614bc290420182460802056c39d01590866091841c816f0f4405b40598112016210bc00b0b690826082857684070a4c16a41c38706070a100c0710ba904ae095859683fb0024202881e82d708c40b582fe810f021c11741f987060f120fac09105d507b61c382a90421072e2028508836f1114289419d86960a1a054c4470151021e32d83f9002b021c00a418382820b720bcc1790a5905de072843d00e505be2a080d8826305bc0984175885e0f5a0a5c30506b504ee38486f906ee1bb209ac3eb07d21c22098c23105fd03d6092815481d70af435a40e1866e12e205fc395013e054a056c0ad017e0e143bc40bf815a0e6c05f83850e5d02fe05f80ad072a03841c284d50f0d03861c28790817f1c04056c0ad072a1e341b687050eea112c2c789bf07da1e7c28a8796815b0e6c05680bf07ee0f7a05fc319072a0e6c3238320815b0e541b683e1015a02fc37986b30dd902fe05f839b01c21c941f6884c81c311f40af40bf86da038405f88390efe0ef419581070ebe145422589bd030503861ca832906560c0c01d878b031a173205fc47d06da1acc05f83ed02be1dc205fc32b017e10a422c40bf877a041c4c240ad8ada0e6c2ad856306320e542b286b30ac102ae1fe8487130d02a62438460814f062c2df40a584920402036c3ff080a0d1a029c0890691013e2358a4505b501061b984dc807b0ab406c403587da0f6a011c47708ea0b2419a4015841612fa000c001004624840f6891e8003000404380351252010448a8015066e02944964035807a00d4000806d002a17cc488403d8002010448a8125015500d601a891e80470224000c04f000200f448e81ef02ee247c15780a7004601ac1058052814f24a44988023014e247c1fa803d123a05e4027800103de148427384ef143209dc12d81cb081a0aac20a8347064a09a4075813a814f24a401b804f000200f448e81ef002a24440bb801f0921014e4928023026a049c496898d1231013e0278931067224a2027c04f125a000401e891d03de05dc00a89110082029c1ae8924809f000401e891d03de05dc00a89110082029c4928023067602b2020c02301c202c201ec03d123e0824498800102ee24bc20b84d3123603d41fa8928807b008c0354001924224bc00a89110046010448e806b123e00042908a07094600f2020c02300a500562f484d9002a24c448d80bf125e05dc0ba860105e50056042802300d605dc10685ef12320824105891d123e249417184d9123606dc0278041002a099c05440a7922a04c40a54055868e0e5c1a44001922201d448c8273122a05dc4908201123a080c4928267123e148450384a309d6267402a80a7000200b418889268277040448b40db8252130a052c0230762029406d4121840a0bc205fc22d123902ae0438918815302fc48a40238152248401185e5122102a6011891100ca04ec1a483b5015602a448e81ef124602a448e81b3123605d450240ab8bde246403c80a9123a07bc090806509d6095c2f1815912560b8c4918925017e052448a892d06ca02aa09dc41501522474011891109b2246c0ba820d036e17bc48c81ef0242019406b80bf1256245409d84fd038e24940a4892d06ca02ac502413b815224740f78a331409008e49780a9123a008c03a8919027204ec48a892504ce086426889e50339016620f8348804724a401b80a9123a07e44968059024207f44988023007b00ac4934023806e02a448e80230242019425184a9145620dc00384c304ae13040fa81ef124a248409d81450282127420f8919122a245c1a484b7071a0ed401e86bd02b1016602c81f9125a0cdc49441f9815224740908147029224543608924815317dc054817780f201dc48c85ef122102a649181ad02ee24940f88911075212ac25081f9125a28ac00f81a5123617e40038837094e24640548601042d05de0a2891502ee0f9449840a9824204e409b813b0432245448b84b7124a0b0c15e80a9006600f41d28a088bf3128c2fc83a9925e17dc1d48926843304e409b8218893b05140a08219843224520fcc149027a12720bbc177027607e448c45f9845a24420bbc22d02ee00cc48b8137093b129c48c4177922224940ff84a7123204dc09e8917125a0cec24e800f1236068c0bb80771241127609e892d067607fc0108121093a01dc2fbc5f9124107e61168149125a0cec0a089170242244403a81f90bed129e2fc84a68433086448b44a79242244449282e303e201d4269891b094e18060e7891e8bf306a44914177806604840bb8a9283f307e448f45f7806617ce5498011124d07f600f81fd092109e60a280b082ef003c0bb422d835a248a056c0ad126105de49181a5123502ae27384eb143208b44ce80ab0152099c000808f096e248c49281b30282246c035891f040605dc4904189824e07c412f40e183120384139c0bd12450626061892281c31f6c3ec818901c2)) (q (ReplayFast.packedGroup 6 0x10f407680c900a60bfa101c485053a031a0fdc9b70e9d06260c486e90dbe0dbc37a4189831219c41b88762831318d43a140f98862039c07c8a6903f5060e22882a2828b02340bc413b889601f2097c3fb07c5047613d827881e3023c07840a9825e0e9a053c0790311000614d82030001013e1ff80a8808b101402285ec807700ec0538116807703bc01d811708aa09140d0828d050a013c14580b303b5013e02781168077021c09d829f0076115412281a1050a05141458001017225dc2bf817f02390516027803a823b021c08e84cd071d04ee01d8455048a068414682810576013c2bf82cd000205fc0a2813583060af201dc457026a1efc043813b007600040c18458827726ac09d818386f20dfc39c403b8f7e11741bc837f00760bcc39c4145810e0e4422c842b08961a442dc84c50ed500ee358865106f20e043dc803b0a4e1a3a09dc08708b1045e04387bf08b501f6043845a807b00f41cf807c807b0a940b3803c80fb059c08b80d9009a127c098847700f9037e14f817105861a640a280de823b1d241b9876c815b02b41be86e681f3050407c40f3848e164c0c182b8810f086c0c6802f023a03cc10d8643089a115c09a83ff010e11ac054813b08b9086e079802f08ae086c09a80ef04520474138844d08ba0db421d422984e209cc079817f045109ce079802f08ae086c0ae813484e303cc138421b8a2a086a138c02f0c8508a616283188437086c08e82f301e61bfc01780f304e2190a10dc0f3005e115c043811d043608a437f89ab01e609c62d087df05e908a6017865081e70fb41f780f3045209c41bc818d0ed908a6114811d03f203cc1f683ef04e20de43b68847061a1c5c2dd832f0abd08a607983ef045209c61f780f3005e0d82114c37907021d92101c18f0b0d03ce08e80f3070610ea079c203031a03ca101c515045103ce079820284530474101822903f203ca114c3ed04060de418680f30b720cf41f68715065e1572101c98307da00bc291411d823a1b8c1148737023b0474101818f02ba080a116c18f06bd047608e827106e617c4138837304060474017822d0c7d09c608e802f04e2177208ec273005e08a41f7837f023909ce1bf827184e2080a116c7d702b908a628a82038406086a055c4490756026c21f80aa843700bc190403584520e2a017c035005e21941658847068d058e057816301b102b6351874680b70cfc03540358a2a00be01a805b005e0d2a02dc035005e09fc02d8035005e02b41b6843b040713fc16e405b806a00bc05681a108aa0a5402d82bb04360ad41c180d3018203343fd828503c210443d782dd07e6025c139822c805f0a44119828f00b6080c01782d300d50d2e02782f58bf60fb431342dd8dc60fb43a640ad815a09fe35a83ed0d8d02b601a8457015a04ec079c38107da1d82056c05b05760a5422b821b056a0e2406680ad01e5016e14a81a108aa296c13f81e1015e1044035805b005e0a3a027c29503421154027421b852a233c0d0896911a2115413082bb056a00bc1f384410822282c12487af129e25c410d8956856b26ec147404f8892091452d8285015e013c22041c3854a0caa095c2a5038503ae0438708817f103c1fe82b4810f190c16e80bf0dfe03ac00082a50bf6021c3ef85a081d711342e4837a817f04ac075834b0c861a042ab86b5017e26b437c40bf8d6a155c4c1836d05d20bd405f8105099e17ea1a5c2bd0bcd04ae095858505b902ae0b483a10a3e02ac210412b8c8604ac0fc813b13050ce61ff87d08257190c34086e302561ad208dc047073e046a195c48b09c50b763848135826a0b7215ec4bd0dc504d637f81350e0d03ae15e80eb0c750c863df845c81d70af4075866a857b1a0415e8642863317d434a85f085e70e0c05f42eb8122218a000c09f00010b762c4845a832f027c0cb421d843a08a403542d587460eea164c3d9055908d616284cf02fe02440b78235092d09be04b89b683cf101402381e684db0fc422d412b84860af4226826d0cf604ac137417d8dc205f437e42c3853a122c27041918916285a0b7c047080a07a2074c09b086102860508876800306441648001006b00d41f483ef0dfd00d63cc83ed0e0d00060c882a5006a0e142a282c909ea05bc00082c307d61cac18180e8859300d415289b5135208cc1fc865b02c2034c28c81bc81d30e142ed832f0add000600082a509ea00d41c2854502de0e0c0744191854a13d42a2816f006a0e141c1800103220b24074c7890ede159c074877c859300d41c283c30a8a05fc1618a130e5d0b0e01a83850e11064615284f50a8a05bc4da819108961134329863f0c8a15ec2ef854c832320f401a4131854a04c201ac09f02a60e6c2b88034807716dc1bc859c806b0d0c15a85d080030a740e18463087a13cc04f83c3053a26a40c888770a8a03fc27a818f00a200d4352867f0d0e154c349869b0b220c0c1d1803b128200044c785aa806b027c1e1818f053a04b41b68545032226a40bf803505860b2433c867307d20e8c33e83b9029a1742164c3ed0bb21a42161c9a902fe027c2a2812d06da063c161812d06da163c33940358cea1a5c1f68034858700d42c78690806b163c01a868282df027c14e89b5073a01f40b3811f093e05ba0c8c29d1352118c04f83c3087a13cc35086770a8a1a140bf82c30322) (ReplayFast.packedGroup 6 0x5e0c1894d002e00fc4aa8029076a0c3c10b84a904ae0804059895a807f02d44894017821e256c00b810300520ed40a980c9007e12b4259825d04ae055402f8129024e25ac4b1835d12ce13ec14141838052005c08183b5019200fc259825701ea05c60b4895a81930c9c4b340b9817225a2014c171005203244ad402982e203344898965030605843768171019a244c4b2801100ea00a4252825506da02444db830a805728ac015896c8307054c0bec325068905c60b889690dba054c030834882e305c40bbc153068905c619281110192256c1a880cd122625940b08075002200a42528255061505be10c895482cb042c1b3857482c30c444b64153810a02240de414b902a204c23f414985d20b9c0a6820d092e19bc0b7407f80fe0ba207cca2f02fe0b9c10680f880ff053403f413180ea0bba097c11707b9040619380e1084e00fa07cc3ff03c502fe05f857281e7116c22586ec81df25fc22d40ed893612ea075c451105d028615480a080cf019c22f40e9854a11c2073c1350a2103962298583018d037e0488570817f16cc04b8546815f16840c285fa81571cbc183875681430e140fb409f870a119a04dc0d3019a125a041c1a907cd01fe11f81f5148501a6011806900fe00bc424877080ff008c034807f0a96201437f407f80461dc4034c00100d201fc39086950e3101fe034807f072a045c017808308be0bac28e4083805e21242ff407f800201a408b802f04da01fc041851d012e116c225870a810717f433d85fe80ff15242ac88510a3901a60008069022e00bc28e809100fe117c1b6812c80ff00bc1368307076501a608b802f0d1a116a01ec2a50079019e1b682b080bb089416782f88047063408b805d052a1ffc2d781a110ca06ec041802280bb01742d8811680bb02242cc4015802a0e0444040158c260de42fa4001889200042358247095e0052000c001053e0054122845503421fdc11480af05b6082c1f3404580e605f2021c3790ebd005614f8015008602ac00a80e9002a11a402180150732026c0b281690232127c06c81a703c2104c0804043802a03a40228343045a0054000811705ae010c07583dd01421b741c487a30f360fac4bc4043873e060c23a8042808b04741208001022e0b5c1ee80be8047081411c4015802a091c000805d00d203ca00ac015031a005403f84650316008c0338045087a26cc1a4407f802a008c0c5818308ea01fa033c38700cd008e00a818b0b0e045c3cd84f5012203ac3ab8305004501fe03f81e280e703b407c874a802b005404f8495025e027c00a833d000201cc06f80ea80e7045c1ee807281bf000408b83dd002a0bcc16b80ed12e6045c1a6409f81be08b400a84950002045c00a83dd00e60bcc08b83dd01d6027c0bf80e50e9e1a243b940e5899a18e41f58754813f039c07280910476027c1828359085a0f5415682af098a00ea06fc0ef002a125407580df002a0bcc3a6813110821e6a098c37106fe1dba06fc0df00a20054179800103ee045c1ee82d701d603b449e813102fe050e16483da8263039c072895d012208ec04f897306b2074c216803b07a9037e00a82f300020db41c380eb022e03b406f850107d60abc01d86cb0a4e1992011c82706b1005600a81310046060a098c0150686047622889b28213080c1db40df832a1d3a05fc055075a0d344ba40738d4a19743ca8243017d005606f818f02fe000403980eb022e0f7400a879b0c721d5a06fc0e50476039c048800100e6037c3ff80eb022e0f7404f8015017e1b740a540f986020c1439140ed86060c1438740df81ca08ec039811701be0d7c1a140df80020f7407587a3013e086c00a40bf8d4a13142e7409f817e16ca039c00105ae027c076843d022e01cc1ee854500a203fc02a83ad12b2252c49f81090add01ce1c2815308ee01ca062c3f5055902fe3a784c50d15019e241817680cb01a4032823880bb03ec15c40558f221e1c1d187788077173c1f585d6802b050c33040018076037c14d803b002a00040c881b102c9000600a800101360a6c01d80150516039c0d8816705ee09e406e403b802a0154242803a80ab015400a8001091600ea000c0010711015602a801480870d0c021833480ab026c2ca403b82ce026c02e4015800200ec14e806700aa0a7424481b106560bfc17c8015017d019e01d8581053a08cc0de820703b60584244813100d5017614e811d05f5015607380c507f100ee01d80f9053a037c02e82a1065606c40738091019a25dc02a82ad06be1c0c033874f06021c9a06fc29d039213a4066843d08d900ee14d80f900ba037c1618171023a0244150803a80bb0a6c07c818903f601740738091007700ec0a4405d81f206240fd8389031e0ab402e41fb853613da0a4c1fb0ee5050e2b586a705661e02033c35b0e9d017614d897680ab0a740a180e706d201740628067019a021c22b822112ee1b7424582c300aa0b7a0a1c29d010e115c0d8832b052503e601d80f880ab052402a81428453115452d406780ce019404182df04d1080e379825b0df10476076811d01b1056603a815881f3080c06f870901be03e4118875681f3037c161829d065605c43ab856f01f20244413835681bf0a74195848b05320e1c0bb81b101bd080e10187090f460d0c1168757043718dc3cd4203853a0724242829d0406))) (q (q (ReplayFast.packedGroup 6 0x155c02e80210dfe190c11a80ae80bb10541a140218c8608f401081568053190c11e80150cda02843714021800217ec01486b508fa0054237805d0dfe217c3838475036e1684382802100c2155c02f85270d01018600a87fd03da1be202fc05d0dfe005423a846f08fa06dc0f680088043008402ec05d0b42183423a805e80bb101400a846f08fa093c02e834280bf1fa400a405d83da0052014c4ed002b1c2400a87090052190a02cc84f145d00be1bf8058802b00bc00a405987021d1a02bc4190d7100c60188074809700c44ff40438062088a020c03104bd00fe0188288806b1bcc01f8787008200d43bf85150f0a0aa427b818d0d8625f42e34035807e1e1c05080350e81010601f8787055201043bf83eb023a1e12020c03f0f0e0aa42c184f0807f00fc020802f054d010622f803f86da010c3c382a904221dec1ba875e806b00fc025817f00821bcc18280010c3a06142e3822b055201840f68035037e0db41a2809b0c62158a025c05700831e1c025871f00821d7a02bc03f00021fbc30e82c50cad012e025877b022e00bc3d5404b867a00fe3c286f307d6140c3c14037806e074c0ea8898806f219c0e8886a8067021c00ac01508bd00c629e8033006e0e4c1a7853a8047201c404847e802b045c09a801506da021c09d8031004605fc07782f30c2d00c609a801506da021c3ba8771099a05fc2aa81970122147430b4015815a00c40488001010e147400a403186da021c01f817f00ce00c201fc00110da188c04380ee806316b4034402d9486041411f40238222008a015c3d1028500a6226807c80431bfc3218017802e0a5c07240178e1200bc0794013909e094a006c21f03c9002e0c28802800f1b3c3c881510add0016003895b000a002c009400592ca00140b089128017002c4a48005122600340168967002e001c4ad84a304ba03844aa813701f605a4101401792ca259c0a98885110e0c94193803112750016003895b01a6001c4ad8029002e002c4a4896912ca0d4c4b3801b000e256c0a9896d0af20c34010893b064e0c2c285850f106e0014099852912d6255409e81730332122402e80fc8043153c2d680870dc1005e005894912d225941a9801b000e256c0a98103017605a44a6834501160c9404c84c704b225b4186830a8027263c4b54007802e001c4b2803f0252259c00589490056004c49d8071064e14ac02c84b1095a0e8c4fd80db0aea017a009c01306a2008400b402b80260d4400b896712ca002c4a4803f066e00ac49d802182a62214443802080570c9c295842704e90086015803106620082018c02b068a0d1c18d804a80570ccc03684208043149423f834909020e22009c00b1292259400d803f12ce00844aa808d020a0e3400980988043005c4b2803f0252259c0058949110a221c01083b500b224ec018807900562582018c021002e00c44a680c100ad0166193832280af0ed40038967007e0cdc09480371226007c09881030db100c600b8021078e0f241da800b1292259400d896702a6221404582d9011e040c49d80ff0096072c024402182a60d244b28967001625244428887006204fc219894d0116023c49d8331004201e41b189608043002c4a4808b00420c940038967007e0cdc094803704ca29e413b8275074615143a3403181f6002c43b801702a6221c1a281d90711005e4b38965007e002c4a48969002e2554053813f110a221c24f80a5095d005e0468105071a0b94009c4d70411001e4b2803f12ce002c4a4815303d601ac0038969014e04b40fb8353027e25541c682b70e7d001e018891302a607ac0358967110a221c060800712aa004c0a0893b12c607c40ff896112de00ac02c40078062244c01f80c1129a015c4b3800b129204141c680f10412145c00380e109b60c9400b8176806325940b0802503d6002c01f814d02a601ac06c8967027e15f4018403f92d601bc01f8969001625244b28353014e051c0fb812d12da1b8401780b0814f002c0a680dc807f25a401f8964811f0c9c18f4075838e029c27c406f953625aa02fc01f129a030448940318016252409c813f02de256a014c0bb1299004e00589490216004c4a6808b024a00a4018826301320d4402f832506460ed41b78969071204740e2405f929a0494005894912ca0c9c19183b502ed00c60058949021601c40a984b109be14ac07a8325081100a6092800b129201c40a9857502ca132c1da8a1d02fa14aa00bc3b507820554094896a8017002c00b8029087600c201fc30d12d900c600080a2801725940188029019a244c01f893b001601bc1da83cb078e0f044ad896b0252259c02f895500ea05641708017110a221c07d814112c60b8c4b0836300c901d626f8a2b05f9017e0838100806307340a98029002e0334489803f1276002c1da888507960f1c1e083c912b625ac03681290062142408380ff12a900fe0148153002e012c0248405110a221c292401792ca005c49d811512b6044c4aa81230052040c1da805f122601d401f405f802e24ec0898955020600a40a98885110e03344b480b5129a017c026851f068d017e04783b5110a221c1998967077e25ac1c68365066e02a2015c1df0a49005e4b28029002e01c40b840178052005c4b4805f129a033408183b512260f2c4ad802b01e9017e00b80b8807f0554015c02b09bd) (ReplayFast.packedGroup 6 0x89c01880130f3606143ab8015060a00aa018c0330bb5004e019875700620004009802e806300cc2038865000200bc1138091012e15bc0ae81b1007900be019862e8053083c2724021891605b4074401f803e1d5c0108091012e1ec42b7402188d600843ab879109261de2010c405072e0082013ca2f02fe079a002c00504a1009600281fc804700142274021800a141a00fc0010c5d0076439833480370c0c00a401781ee056c08d401181be133a007c305002900160078011000a10d40d683e6801f005400788cb061a2352007c00f002203040028011086a005a007c005002210d4007801787ce06b4467400f802e0014008800f08e611e421280850a65005e00b8005001e11e42398425002211ec06b80d1079a071200bc01b0022005c007828701ba0014007847908e610940088085086a23541f381a7004a0d1a00dc011019a233a00bc0d3119d0016002801b08f2003c0f18016803706cc00840178022001406b8015003611142218447002e173c2d98305007e23ba00bc011000a0074152807b009a035c00a801b080e110c2238017003e00a401f833d0b36015c3a9401f801e22fc0e788aa802f005443c801710fa171419e83710b35007600880050196035c00e801b08f6047c01b80150886111c22485b3017e203c1b885bc803b001406880108037021c00a801b000a004406b890480370de42e2400591962354008801508f611cc23c830d119e0f9406680050046030400d8825011605e444e401180220074008836d002a1f1c01d87d28023004401087cc8023004454d801e8043111c00884430071007e00f80148023004400a8021003f019403040178b3e21e2008c02f01aa010400a8021002e007c188853510c2111c2228443002a0cf403983b506220044007847308f210940618831063a040c03481a5004d007e22184470712007c19b88ea803f035442d8341001e22ec00f8415008623dc01888db041601ac0a0884311d60e3413380cf1019010e007847308f21902020c0211212005418888f0807f0dc42e2402f80420054465831111a900863e780210f5a00bc3e683650b8900be223801708860e2419e84450f8e011400a836d010e0c52010c7c108f611cc2218447018602f43e683cd0db9005e00b8021002a00bc01dc30d06221f32017c7c7062623ba00bc021002e003c0df81b9088a110c0178015001e11ec23c80cf054a00941a3808103d2047c034803700750096221819f034200bc00a836d088e00fc040806b010e0f3c2cd8041092e0d5c01283548083021c00784450872110c2f0803b025e0b5c43888b7039e228201fc47b08f20cd201bc00f006e1fac3f081cf0fcd0086010804300821f4c0178017001e230c43e8861037e243c06181f3067600fc4184043802e003c1f281b88083110c223890900730f041c4402f8886111c1e5838880530054223802f065900863e98905003b019400a4017802e005400e80210fa601940308435034a0f9c00880c31062009e00788c3112a07bc03b801f052a0354152853104d6218447284a3024a0b1c0208909066e23f2010c01d002e00540078311061a06943e687b701861eb424787a901160082012c3050b95008600d8026803b005c3e38021054a0072010c435034a0f9a00ec01500ca23bc0d280c31056003c45d888b03de005403288ef003e01dc14a848f01aa14c4406885b11b608bc16384a311e2036c475401791961f0446a83110029003e23d844508f2112400b82050042017c178841f0a6e0cd400781bb03ba064a007c00f00be005401287c7061a1f3401087b7035e033c06187b50f521eb400e808b004f05e43dd4021801e0082012c00f00b900860d581a90f81005e21a83e7001e06ac0d187d50fa61ed4043800f0f92111422187c70f760f4c1fa8794801f10d400780830042009c1688449044e087421c85e1088e028c1158053004a110c0b182d7002d003e00a8029062211e423d8021066a009c168821d0872178407f81dd001e111c22480a308e60f9444a814b10960514457402988f211ec0108335004e0b4410e84390bc203fc0ee800f088e11240518029114a203442183e5011a05e4445402788f211ec0108335007211142248193004d00a623d847900420cd44758039088a110c47b8029034623d401388a504560312014c43507cd00862c58015088e019401084430456010c01485b3033a16f2021c021002a111422184470b4616a42d287ed0b4d00862228449039a064c0e6804300be009c3d287c7002a110c22387d3061a1f341c4840b00420a943e04027811200542218447001e0194030838907820f2c02483110ff2242401388608093111c221801500ca01841c483cb078202243f9885b11e2009e024840b0252040c013802080cb0c4c2e9406191de0c44482400f8022003c43a405f835610d413e83e680bb1f4c0da88d4808700e423d847900860cd42228443088e0114043887d03a622ba021c87503a62292014c117010e1702010c065086a022409083af0471005e09788c6802b00540f68021002e027c00a40178042000400b86ff005214e431186ef0e8e098400a8297034207dc002836d02f6146c264819b0612025402184e68053008400a829703ee0db40844017802e008600a84ed0d6a000400a802101d61c1a010c5fb0c8608f412685fb0052)) (q (ReplayFast.packedGroup 5 0x7200fc03f0086007c00487f10bd602440af8167054a11d423e8401009a047a00fc041003a00940194019842a053c17640098012006401e400b805e002c01840198002005e01f8045005e039c13740098012007400f805d007e014c00b803109760aec00c84990091006602e80170062084c1558001005e01bc02c8032802f003c0248001005e28bc0bf8017041a00e401b80330806078a00bc00f00920004017823f0122017400b82ed029a006201bc06b0a7d00160288033006e28bc00240518002019c002401f8002001403380390002001400e8031038200bc02e805512f500160028048803b007402b4005803e0012004c051000a007c0048069002e00fc029805b02d2024400c405180ba04bc0248069002e01fa00ec03f000200bc28a8033003a28bc0bf8185067200c200ec515003a01243e58023007901060198037830a00c200ec03f0a2a01ca008c01d0685003e007824900a1003e007804100020114006805d007a00bc0088037008501460078001005e003402e803d0572018c07182bb05ce0ba41068007072a18842b8817f0219003e000818d00660034017803f00a2003c2e1405b899e010202ac17f030a0d7c019405180e200fa023c3d90071006601c80510231005e1cc80170032010c31983b680330e7401f401787320152002c0230fea00042358017000a002200bc0230a2a0064017805d00ae0b1400b804080770614034402380120004017803300320614011801f00a6006c211402580d605d2011c0190066008c02087df00d1008e1248001004611ac0028019006600bc02e80570fbe12ec32a8040803f11d4006803a803300340184017849203b2004c009001b00e4000802f001a008402e8017006a01141a780e3130a014c00c82bb0291006600681f900c600d400c8247005e005c11d803501c600e4126898502fe079c0294017801a07e40068075001a05a40068399023202440c68033000200bc03085c3007d00360328025001a123404e801e801b011c006801700b501d60b4811a80a3038c25a404d80a205ac0264073801e00ca037c02f006206140374071805e025c01e406f807200c40eb804880db010c1d18044802b0dd400a406b87d60052006c3ff001901a6000802e80cf009c01740658072011401a8055069e2624029403380661e6a00fc033003d001e019800680c300cc05540558066015200cc0330031017e019854280bb00cc367405780661e8a029c0330e5d012601986ae808b00cc3bc404380661e42020c0330cd100fe0198756807b00cc2b7403b806602dc42b879a807300cc3d0403782a200ae16a8034802700cc0008233005e) (q (ReplayFast.packedGroup 4 0x38c11b40098a2a000a003c84700050016024800300b200ba001c01f000a00cc0068003001201ac005804500a6010c02b80150036000401783bd000e008c00b804880170064004803300d60034007812f0016006c01280568017001402940098012000c01a806d00660f540228043002a0daa004c0050039000e00980090016006415d8003009d0066018803900d20014019805300362112009c00903f2004a00bc42301f2005a009c013000200dc0174013800200bc0198027001a003c018400b801a004c00780230016007a009c001001200bc0fc8005003e00cc01e809300be014c0248057003628bc0108029003206040c382c1006a0c5c1944005801a001400980450086001c015401380d200d419e8005005a00cc02b806b001a003c00f803b007a01141a780130a1a0122009c3a500be004c024403b801a003c01bc01f007a0084024402d800200bc0188033004f061400480df04a500160028068804b10dc0bf8046804300b4174401f801a0172005c001007a00cc0058056803b014c00d8032802f00c401d803280270afc160803300ae05d40c081870032024c025400d801204ac022803500da010c00a83b6801301a4004803d0496005a004c013001a012400980270026007420a800900420d0a009c009003e070c10680130836) (ReplayFast.packedGroup 2 0x600040048007000a11dc23a8010801300240054001823a0002005c1f7000100261c38000800f11440004005818e0002001c2a9000300040c6800280030004006805d006a0024003803100ae0014022805309760aec1a78039130a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19225 : (runProg 6 (evenMask 217) (s19225,get4 s19225 0) p19225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h76 h84 h85 h94 h99 h100 h103 h104 h107 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u40 := (R u104 Z2030 104)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u97 := (R (R (R (R u99 (R Z1813 u67 67) 99) u100 100) u103 103) u107 107)
  have u115 := (R (R (R (R u99 (R Z1816 u67 67) 99) u100 100) u103 103) u107 107)
  have u113 := (R u121 (R u115 (R u97 Z2547 97) 115) 121)
  have u51 := (R u115 Z2613 115)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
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
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u33 := (R u97 Z1659 97)
  have u98 := (R u99 (R u97 (R u65 Z1689 65) 97) 99)
  have u101 := (R u99 (R u97 (R u65 Z1698 65) 97) 99)
  have u105 := (R u99 (R u97 (R u65 Z1700 65) 97) 99)
  have good : Claims4 f s19225 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6120,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1161 71),(R u126 Z2815 126),Z5371⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z6404 u85 85),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,Z1389,(R u126 Z3301 126),(R (R (R Z5531 u63 63) u100 100) u127 127)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R Z6672 u101 101),(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,Z1723,Z3550,(R (R Z5702 u100 100) u117 117)⟩,⟨Z873,Z2259,(R Z5218 u117 117),(R (R Z5833 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6188 u85 85),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z1213 84),(R u104 Z2920 104),Z5401⟩,⟨⟨Z485,(R Z6458 u85 85),Z485,Z485⟩,(R u84 Z1435 84),Z3326,Z5570⟩,⟨⟨Z705,Z6890,Z705,Z705⟩,Z1895,Z3824,(R (R Z5737 u63 63) u127 127)⟩,⟨(R u115 (R u84 Z952 84) 115),Z2401,(R (R (R Z5257 u63 63) u100 100) u127 127),(R (R (R Z5871 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨Z270,Z6260,Z270,Z270⟩,(R u57 Z1245 57),(R u121 (R (R Z2964 u105 105) u113 113) 121),(R Z5447 u100 100)⟩,⟨⟨(R u76 Z581 76),Z6524,(R u76 Z581 76),(R u76 Z581 76)⟩,Z1556,Z3413,(R (R Z5628 u109 109) u117 117)⟩,⟨⟨(R u71 Z745 71),(R Z7013 u98 98),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u104 Z2076 104),(R (R Z4689 u63 63) u127 127),(R (R (R Z5767 u63 63) u109 109) u127 127)⟩,⟨Z1032,(R u104 Z2485 104),(R Z5285 u109 109),(R Z5990 u28 28)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z6342 u116 116),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1341,(R Z3118 u116 116),(R Z5504 u117 117)⟩,⟨⟨(R u76 Z598 76),Z6588,(R u76 Z598 76),(R u76 Z598 76)⟩,Z1606,Z3472,(R Z5670 u100 100)⟩,⟨⟨(R u76 Z790 76),(R Z7578 u28 28),(R u76 Z790 76),(R u76 Z790 76)⟩,(R (R Z2187 u98 98) u105 105),(R (R (R Z5028 u63 63) u107 107) u127 127),(R Z5796 u107 107)⟩,⟨(R (R Z1123 u85 85) u94 94),(R (R Z2611 u98 98) u113 113),Z5317,Z6046⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z6132 u28 28),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,(R u71 Z1174 71),Z2828,Z5375⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z6416,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,Z1393,(R u126 Z3305 126),(R Z5547 u117 117)⟩,⟨⟨Z657,(R Z6702 u116 116),Z657,Z657⟩,Z1732,Z3613,(R (R (R Z5707 u63 63) u100 100) u127 127)⟩,⟨(R Z885 u20 20),(R (R Z2289 u100 100) u107 107),Z5222,Z5841⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6200,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u84 Z1220 84),(R u57 Z2940 57),(R Z5413 u117 117)⟩,⟨⟨(R Z515 u12 12),(R (R Z6472 u85 85) u101 101),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u84 (R u76 Z1440 76) 84),Z3355,(R (R (R Z5583 u63 63) u117 117) u127 127)⟩,⟨⟨(R u7 Z714 7),(R Z6895 u101 101),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z3868,(R (R (R Z5749 u63 63) u117 117) u127 127)⟩,⟨(R u84 Z1001 84),(R Z2425 u63 63),Z5266,Z5958⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z6284,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u121 Z1274 121),(R u126 (R u121 Z2998 121) 126),(R (R Z5463 u63 63) u127 127)⟩,⟨⟨(R u76 Z585 76),(R Z6536 u28 28),(R u76 Z585 76),(R u76 Z585 76)⟩,(R Z1578 u63 63),Z3422,(R (R (R Z5649 u63 63) u117 117) u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z7097 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u104 (R (R Z2081 u100 100) u103 103) 104),Z4941,Z5776⟩,⟨Z1047,(R u104 Z2497 104),(R Z5294 u117 117),(R Z6006 u101 101)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6356 u85 85),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1359,(R Z3123 u116 116),(R (R Z5508 u63 63) u127 127)⟩,⟨⟨Z609,Z6600,Z609,Z609⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3501,(R (R (R Z5676 u100 100) u107 107) u117 117)⟩,⟨⟨(R u76 Z797 76),(R Z7593 u28 28),(R u76 Z797 76),(R u76 Z797 76)⟩,Z2208,(R (R Z5046 u63 63) u127 127),(R (R (R Z5801 u63 63) u107 107) u127 127)⟩,⟨(R Z1128 u94 94),Z2677,Z5324,(R Z6056 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6160,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1196,(R u115 Z2858 115),(R (R Z5382 u107 107) u109 109)⟩,⟨⟨Z440,Z6436,Z440,Z440⟩,(R u84 Z1425 84),Z3318,(R Z5553 u107 107)⟩,⟨⟨Z680,Z6713,Z680,Z680⟩,Z1834,Z3641,(R (R Z5716 u63 63) u127 127)⟩,⟨Z908,(R (R (R Z2318 u46 46) u61 61) u173 173),Z5233,(R (R Z5852 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6226 u116 116),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u84 Z1225 84),(R u57 Z2947 57),Z5418⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u107 107),(R (R Z6488 u85 85) u116 116),(R (R (R Z545 u67 67) u73 73) u107 107),(R (R (R Z545 u67 67) u73 73) u107 107)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),Z3375,(R (R Z5589 u100 100) u107 107)⟩,⟨⟨(R u7 Z722 7),Z6900,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u104 Z1965 104),(R (R Z4367 u63 63) u127 127),(R (R Z5753 u107 107) u109 109)⟩,⟨(R u84 Z1008 84),(R (R (R Z2452 u103 103) u107 107) u127 127),(R Z5273 u117 117),Z5968⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z6300,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 (R u115 Z3046 115) 121),(R Z5474 u107 107)⟩,⟨⟨(R u76 Z589 76),(R Z6556 u28 28),(R u76 Z589 76),(R u76 Z589 76)⟩,Z1582,Z3428,(R (R Z5654 u100 100) u107 107)⟩,⟨⟨Z774,(R Z7297 u28 28),Z774,Z774⟩,Z2136,Z4972,(R (R (R Z5785 u63 63) u117 117) u127 127)⟩,⟨Z1079,Z2560,(R (R Z5302 u63 63) u127 127),Z6020⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6366,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1365 u28 28) u155 155),(R u126 Z3198 126),(R (R Z5520 u63 63) u127 127)⟩,⟨⟨Z621,(R Z6618 u98 98),Z621,Z621⟩,Z1638,Z3517,(R (R (R Z5683 u100 100) u109 109) u117 117)⟩,⟨⟨(R u76 Z803 76),(R (R Z7648 u28 28) u85 85),(R u76 Z803 76),(R u76 Z803 76)⟩,Z2244,(R Z5200 u109 109),(R (R (R Z5806 u63 63) u107 107) u127 127)⟩,⟨(R u7 Z1137 7),Z2731,(R (R Z5354 u100 100) u107 107),Z6068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6172,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1205 u20 20),(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z5390 u109 109)⟩,⟨⟨(R Z462 u12 12),(R Z6450 u85 85),(R Z462 u12 12),(R Z462 u12 12)⟩,(R u76 Z1430 76),Z3322,(R (R Z5562 u109 109) u117 117)⟩,⟨⟨(R Z701 u94 94),Z6886,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1879,Z3752,(R (R (R Z5724 u63 63) u107 107) u127 127)⟩,⟨(R (R Z940 u20 20) u51 51),(R u126 Z2390 126),(R Z5248 u100 100),(R (R Z5861 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z6244,Z247,Z247⟩,Z1232,(R u121 Z2953 121),(R (R Z5430 u63 63) u127 127)⟩,⟨⟨(R u76 Z576 76),Z6500,(R u76 Z576 76),(R u76 Z576 76)⟩,(R (R Z1498 u85 85) u94 94),Z3384,Z5615⟩,⟨⟨(R u71 Z736 71),(R Z6938 u98 98),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1993 7),(R Z4485 u100 100),(R (R (R Z5760 u63 63) u107 107) u127 127)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z5279 u107 107),Z5980⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6316,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1337 u94 94),(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z5490 u117 117)⟩,⟨⟨(R u76 Z593 76),(R Z6568 u28 28),(R u76 Z593 76),(R u76 Z593 76)⟩,(R Z1602 u127 127),Z3446,(R (R Z5663 u100 100) u107 107)⟩,⟨⟨(R Z783 u12 12),Z7367,(R Z783 u12 12),(R Z783 u12 12)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z5002,(R (R Z5789 u107 107) u109 109)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z5311 u63 63) u127 127),Z6030⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6386,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1377,(R u126 Z3204 126),(R Z5526 u100 100)⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z6628 u98 98),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R Z1654 u94 94),Z3545,(R (R (R Z5692 u63 63) u100 100) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z7792 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2250,Z5212,(R (R (R Z5816 u63 63) u107 107) u127 127)⟩,⟨(R u7 Z1145 7),(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z5361 u100 100),(R Z6094 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6124 u85 85),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1163 71),(R u126 Z2816 126),(R (R Z5372 u63 63) u127 127)⟩,⟨⟨(R u71 Z366 71),Z6408,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1390,(R u126 Z3302 126),(R Z5533 u107 107)⟩,⟨⟨Z652,Z6692,Z652,Z652⟩,Z1724,Z3608,(R (R Z5703 u100 100) u117 117)⟩,⟨Z881,(R u76 Z2281 76),Z5219,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6192,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1215 84),(R u104 Z2924 104),(R (R Z5402 u63 63) u127 127)⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R Z6460 u85 85),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R u76 Z1436 76),Z3351,(R (R Z5571 u63 63) u127 127)⟩,⟨⟨(R u7 Z707 7),(R Z6891 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1897 u33 33),Z3825,Z5741⟩,⟨(R u84 Z997 84),Z2402,Z5258,(R (R Z5872 u63 63) u127 127)⟩⟩,⟨⟨⟨Z288,(R Z6262 u98 98),Z288,Z288⟩,(R u57 Z1248 57),(R u126 (R u121 Z2992 121) 126),(R (R (R Z5453 u63 63) u100 100) u127 127)⟩,⟨⟨(R u76 Z582 76),(R Z6526 u116 116),(R u76 Z582 76),(R u76 Z582 76)⟩,Z1558,Z3415,(R (R (R Z5631 u63 63) u109 109) u127 127)⟩,⟨⟨(R u71 Z746 71),(R (R Z7014 u98 98) u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R (R Z4729 u63 63) u127 127),(R Z5770 u117 117)⟩,⟨Z1038,(R u104 Z2488 104),(R (R Z5288 u109 109) u117 117),(R Z5992 u28 28)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z6348,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1352,(R Z3119 u116 116),(R (R (R Z5505 u63 63) u117 117) u127 127)⟩,⟨⟨Z599,Z6592,Z599,Z599⟩,Z1614,Z3489,(R (R (R Z5671 u63 63) u100 100) u127 127)⟩,⟨⟨(R u76 Z791 76),(R Z7588 u28 28),(R u76 Z791 76),(R u76 Z791 76)⟩,(R Z2188 u98 98),(R (R (R Z5035 u63 63) u109 109) u127 127),(R (R Z5798 u107 107) u117 117)⟩,⟨(R (R Z1124 u85 85) u94 94),(R (R Z2612 u98 98) u116 116),(R Z5319 u109 109),Z6048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6136,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1175 71),Z2829,(R Z5378 u117 117)⟩,⟨⟨(R u1 Z389 1),(R Z6418 u98 98),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1421,(R u126 Z3306 126),Z5549⟩,⟨⟨Z663,(R Z6704 u116 116),Z663,Z663⟩,(R Z1734 u33 33),Z3632,(R Z5708 u107 107)⟩,⟨(R u84 Z901 84),Z2308,(R Z5227 u109 109),(R (R Z5842 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z6202 u98 98),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1221 84),(R u57 Z2941 57),(R (R (R Z5414 u63 63) u117 117) u127 127)⟩,⟨⟨(R Z518 u12 12),(R Z6478 u85 85),(R Z518 u12 12),(R Z518 u12 12)⟩,Z1447,Z3357,Z5584⟩,⟨⟨(R u7 Z716 7),Z6897,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z4197,Z5750⟩,⟨(R u84 Z1002 84),(R Z2427 u63 63),(R (R Z5267 u63 63) u127 127),Z5960⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6286 u116 116),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1288,(R u57 Z3021 57),Z5466⟩,⟨⟨(R u76 Z586 76),(R (R Z6538 u28 28) u98 98),(R u76 Z586 76),(R u76 Z586 76)⟩,(R Z1579 u63 63),Z3424,Z5650⟩,⟨⟨Z754,Z7142,Z754,Z754⟩,(R u57 Z2086 57),Z4952,Z5777⟩,⟨Z1049,(R u104 Z2498 104),Z5296,(R Z6008 u101 101)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z6358,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1360,(R u126 (R u121 Z3157 121) 126),(R Z5509 u100 100)⟩,⟨⟨Z615,(R (R Z6606 u98 98) u101 101),Z615,Z615⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),Z3503,(R (R Z5678 u100 100) u107 107)⟩,⟨⟨Z798,(R Z7594 u28 28),Z798,Z798⟩,(R (R Z2210 u35 35) u171 171),(R Z5052 u117 117),(R (R Z5803 u107 107) u117 117)⟩,⟨Z1129,Z2678,(R (R Z5326 u63 63) u127 127),Z6058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6162 u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1197,(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z5383 u107 107)⟩,⟨⟨Z446,Z6440,Z446,Z446⟩,(R u76 Z1426 76),Z3319,(R Z5557 u107 107)⟩,⟨⟨Z683,(R Z6808 u28 28),Z683,Z683⟩,Z1838,Z3661,(R Z5718 u107 107)⟩,⟨(R (R Z915 u66 66) u81 81),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z5234 u63 63) u127 127),(R Z5857 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6232,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u84 Z1226 84),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5422 u107 107)⟩,⟨⟨(R u76 Z573 76),(R Z6492 u85 85),(R u76 Z573 76),(R u76 Z573 76)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),Z3376,(R Z5591 u100 100)⟩,⟨⟨(R u7 Z723 7),(R Z6922 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u104 Z1966 104),Z4369,(R Z5754 u107 107)⟩,⟨(R u84 Z1010 84),(R (R (R (R Z2453 u103 103) u107 107) u109 109) u127 127),Z5275,Z5972⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z6304 u85 85),(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u121 Z3048 121),(R Z5475 u107 107)⟩,⟨⟨(R u76 Z590 76),(R Z6560 u28 28),(R u76 Z590 76),(R u76 Z590 76)⟩,Z1584,Z3441,(R (R Z5659 u100 100) u117 117)⟩,⟨⟨(R Z779 u12 12),(R Z7299 u98 98),(R Z779 u12 12),(R Z779 u12 12)⟩,Z2151,Z4977,Z5786⟩,⟨Z1082,Z2576,(R Z5308 u117 117),(R Z6022 u116 116)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6368,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1370,(R u126 Z3200 126),(R (R Z5523 u100 100) u107 107)⟩,⟨⟨Z623,(R Z6620 u98 98),Z623,Z623⟩,Z1640,Z3519,(R (R (R (R Z5686 u63 63) u100 100) u109 109) u127 127)⟩,⟨⟨Z808,(R (R Z7652 u85 85) u98 98),Z808,Z808⟩,Z2245,Z5206,(R (R Z5812 u107 107) u117 117)⟩,⟨(R u7 Z1139 7),Z2732,(R (R Z5355 u100 100) u109 109),(R Z6070 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6176,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1207 u20 20),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z5395 u109 109)⟩,⟨⟨(R u76 Z478 76),(R Z6452 u85 85),(R u76 Z478 76),(R u76 Z478 76)⟩,(R u84 Z1431 84),Z3323,(R Z5564 u109 109)⟩,⟨⟨(R Z702 u94 94),Z6887,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1885,Z3754,(R (R Z5728 u109 109) u117 117)⟩,⟨(R (R Z941 u20 20) u51 51),(R u126 Z2391 126),(R (R Z5249 u100 100) u107 107),(R (R Z5862 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R Z6248 u85 85),Z267,Z267⟩,Z1235,(R u121 Z2954 121),(R Z5431 u100 100)⟩,⟨⟨(R u76 Z577 76),(R Z6502 u98 98),(R u76 Z577 76),(R u76 Z577 76)⟩,Z1553,Z3385,(R (R Z5616 u63 63) u127 127)⟩,⟨⟨(R u71 Z739 71),(R Z6961 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1997 7),(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z5761 u109 109)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z5282 u107 107),(R Z5982 u85 85)⟩⟩,⟨⟨⟨(R u7 Z313 7),(R Z6318 u98 98),(R u7 Z313 7),(R u7 Z313 7)⟩,Z1338,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z5493 u63 63) u127 127)⟩,⟨⟨(R u76 Z594 76),(R Z6570 u98 98),(R u76 Z594 76),(R u76 Z594 76)⟩,(R Z1603 u127 127),Z3469,(R (R Z5664 u100 100) u109 109)⟩,⟨⟨(R u76 Z785 76),(R Z7413 u28 28),(R u76 Z785 76),(R u76 Z785 76)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z5011 u63 63) u127 127),(R (R (R Z5792 u107 107) u109 109) u117 117)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z5312 u63 63) u127 127),Z6032⟩⟩,⟨⟨⟨(R u71 Z361 71),Z6392,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1379,(R u126 Z3205 126),(R (R Z5528 u100 100) u117 117)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R Z6664 u101 101),(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,(R Z1655 u94 94),Z3546,(R (R Z5694 u100 100) u117 117)⟩,⟨(R u1 Z825 1),Z2253,(R Z5213 u107 107),(R (R (R Z5822 u63 63) u109 109) u127 127)⟩,⟨(R u7 Z1146 7),(R u126 Z2809 126),(R (R (R Z5362 u63 63) u100 100) u127 127),Z6100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z6128,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u71 Z1165 71),(R u126 Z2818 126),(R Z5373 u107 107)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z6410 u28 28),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,Z1391,(R u126 Z3303 126),Z5535⟩,⟨⟨Z653,(R Z6694 u116 116),Z653,Z653⟩,Z1726,Z3609,(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127)⟩,⟨Z882,(R u76 Z2284 76),Z5220,(R (R (R Z5836 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z6194 u28 28),Z141,Z141⟩,Z1217,(R Z2926 u116 116),Z5406⟩,⟨⟨Z493,(R (R Z6462 u85 85) u98 98),Z493,Z493⟩,(R u84 (R u76 Z1437 76) 84),Z3352,Z5575⟩,⟨⟨(R u7 Z710 7),Z6892,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1924,Z3854,(R (R Z5742 u63 63) u127 127)⟩,⟨(R u84 Z998 84),Z2412,Z5262,Z5954⟩⟩,⟨⟨⟨Z289,(R Z6272 u101 101),Z289,Z289⟩,(R u121 Z1265 121),(R u126 (R u121 Z2996 121) 126),(R Z5455 u107 107)⟩,⟨⟨(R u76 Z583 76),Z6532,(R u76 Z583 76),(R u76 Z583 76)⟩,Z1574,Z3417,(R (R Z5637 u63 63) u127 127)⟩,⟨⟨(R u71 Z748 71),(R Z7058 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R Z4929 u109 109),Z5772⟩,⟨Z1044,(R u104 Z2489 104),(R Z5290 u109 109),Z5996⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6352,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1353,Z3120,Z5506⟩,⟨⟨Z605,(R Z6594 u116 116),Z605,Z605⟩,(R (R (R Z1627 u28 28) u30 30) u160 160),Z3498,(R (R (R Z5672 u100 100) u107 107) u109 109)⟩,⟨⟨(R u76 Z795 76),(R (R Z7589 u28 28) u98 98),(R u76 Z795 76),(R u76 Z795 76)⟩,Z2196,(R (R Z5041 u63 63) u127 127),(R Z5799 u107 107)⟩,⟨(R (R Z1126 u85 85) u94 94),(R u115 (R u99 Z2658 99) 115),Z5320,Z6052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6138 u98 98),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1182,(R Z2848 u51 51),Z5380⟩,⟨⟨(R u1 Z392 1),(R Z6420 u98 98),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1422 84),(R Z3315 u127 127),(R (R Z5550 u63 63) u127 127)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6708,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,Z1832,Z3633,Z5710⟩,⟨(R u84 Z903 84),Z2310,Z5228,(R (R (R Z5849 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z6212 u101 101),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z1222,(R u57 Z2945 57),(R (R Z5416 u63 63) u127 127)⟩,⟨⟨Z519,(R Z6484 u85 85),Z519,Z519⟩,Z1459,Z3372,(R (R Z5585 u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),Z6898,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z4221 u109 109),(R (R Z5751 u63 63) u127 127)⟩,⟨(R u84 Z1004 84),(R (R (R (R Z2448 u103 103) u107 107) u109 109) u127 127),(R Z5268 u107 107),Z5962⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z6292,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u57 Z3022 57),(R Z5469 u117 117)⟩,⟨⟨(R u76 Z587 76),(R (R Z6548 u28 28) u101 101),(R u76 Z587 76),(R u76 Z587 76)⟩,Z1580,Z3425,(R (R Z5651 u63 63) u127 127)⟩,⟨⟨Z758,(R Z7217 u28 28),Z758,Z758⟩,(R u57 Z2089 57),(R Z4957 u107 107),(R (R Z5778 u63 63) u127 127)⟩,⟨Z1076,Z2503,(R (R Z5297 u63 63) u127 127),Z6014⟩⟩,⟨⟨⟨Z334,Z6360,Z334,Z334⟩,(R (R Z1363 u28 28) u155 155),(R u126 Z3195 126),(R Z5513 u109 109)⟩,⟨⟨Z618,(R (R Z6608 u98 98) u101 101),Z618,Z618⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3505,(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127)⟩,⟨⟨Z800,(R (R Z7595 u28 28) u116 116),Z800,Z800⟩,Z2242,(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z5804 u107 107)⟩,⟨(R u7 Z1132 7),Z2680,Z5327,Z6060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6164 u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1202,Z2878,(R Z5388 u107 107)⟩,⟨⟨Z450,(R Z6442 u116 116),Z450,Z450⟩,(R u84 (R u76 Z1428 76) 84),Z3320,(R (R (R Z5558 u63 63) u107 107) u127 127)⟩,⟨⟨Z689,Z6884,Z689,Z689⟩,(R (R (R Z1843 u35 35) u40 40) u164 164),Z3663,(R Z5719 u107 107)⟩,⟨Z917,(R u126 Z2386 126),(R Z5239 u109 109),(R Z5858 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6236,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u84 Z1227 84),(R u121 Z2949 121),(R Z5423 u109 109)⟩,⟨⟨(R u76 Z574 76),(R Z6496 u28 28),(R u76 Z574 76),(R u76 Z574 76)⟩,(R (R Z1495 u85 85) u94 94),Z3378,(R (R (R Z5597 u63 63) u100 100) u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z6924 u98 98),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1975 u98 98) u101 101),(R Z4453 u117 117),(R (R Z5757 u107 107) u117 117)⟩,⟨(R u84 Z1013 84),Z2454,(R (R Z5276 u63 63) u127 127),Z5974⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6308,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1328,(R u121 (R u115 Z3059 115) 121),(R (R (R Z5480 u63 63) u107 107) u127 127)⟩,⟨⟨(R u76 Z591 76),(R (R Z6562 u28 28) u116 116),(R u76 Z591 76),(R u76 Z591 76)⟩,Z1585,Z3443,(R Z5661 u100 100)⟩,⟨⟨(R Z780 u12 12),(R Z7322 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z4978 u63 63) u127 127),(R (R Z5787 u63 63) u127 127)⟩,⟨Z1088,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z5309 u63 63) u117 117) u127 127),Z6026⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6370 u98 98),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1372,(R u126 Z3201 126),(R (R Z5524 u100 100) u109 109)⟩,⟨⟨Z625,(R (R Z6622 u98 98) u116 116),Z625,Z625⟩,Z1649,Z3521,(R (R Z5689 u100 100) u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z7657 u85 85),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2247,(R (R Z5207 u63 63) u127 127),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127)⟩,⟨(R u7 Z1141 7),Z2735,(R Z5356 u100 100),(R Z6080 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6180,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1209 84),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R Z5396 u63 63) u109 109) u127 127)⟩,⟨⟨(R u76 Z479 76),(R (R Z6454 u28 28) u85 85),(R u76 Z479 76),(R u76 Z479 76)⟩,(R u76 Z1432 76),Z3324,(R (R (R Z5565 u63 63) u109 109) u127 127)⟩,⟨⟨(R Z703 u94 94),Z6888,(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1893 u33 33),Z3756,(R Z5730 u109 109)⟩,⟨(R (R Z942 u20 20) u51 51),(R u126 Z2393 126),(R Z5251 u100 100),(R Z5869 u117 117)⟩⟩,⟨⟨⟨Z268,Z6252,Z268,Z268⟩,(R u57 Z1239 57),(R u121 Z2957 121),(R (R Z5442 u63 63) u127 127)⟩,⟨⟨(R u76 Z578 76),(R Z6512 u101 101),(R u76 Z578 76),(R u76 Z578 76)⟩,Z1554,Z3386,(R Z5618 u107 107)⟩,⟨⟨(R u71 Z740 71),(R Z7001 u98 98),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u104 Z2070 104),(R (R (R Z4647 u63 63) u109 109) u127 127),(R (R Z5764 u109 109) u117 117)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z5283 u107 107),(R Z5984 u85 85)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z6328 u101 101),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1339 u94 94),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5497⟩,⟨⟨(R u76 Z595 76),(R Z6572 u98 98),(R u76 Z595 76),(R u76 Z595 76)⟩,(R Z1604 u127 127),Z3470,(R Z5665 u100 100)⟩,⟨⟨Z787,(R Z7531 u98 98),Z787,Z787⟩,(R (R Z2183 u98 98) u105 105),(R Z5023 u107 107),(R (R Z5794 u107 107) u109 109)⟩,⟨Z1114,(R (R (R Z2607 u98 98) u113 113) u116 116),(R Z5315 u100 100),Z6036⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z6394 u116 116),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1384,(R u126 Z3207 126),(R Z5529 u100 100)⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R Z6666 u101 101) u116 116),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,(R Z1656 u94 94),Z3547,(R Z5696 u100 100)⟩,⟨(R u1 Z827 1),Z2254,(R Z5214 u109 109),(R Z5826 u109 109)⟩,⟨(R u7 Z1148 7),(R u126 Z2812 126),Z5363,Z6104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6130 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1172 71),Z2825,(R Z5374 u109 109)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z6412 u28 28),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,Z1392,(R u126 Z3304 126),Z5540⟩,⟨⟨Z654,Z6700,Z654,Z654⟩,Z1729,Z3610,(R (R (R Z5706 u63 63) u100 100) u127 127)⟩,⟨Z884,(R u76 Z2287 76),(R (R Z5221 u63 63) u127 127),(R (R (R Z5837 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z6196 u28 28),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u84 Z1219 84),(R u57 Z2939 57),(R (R Z5407 u63 63) u127 127)⟩,⟨⟨(R Z514 u12 12),(R (R Z6464 u85 85) u98 98),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u76 Z1439 76),Z3353,(R Z5582 u117 117)⟩,⟨⟨(R u7 Z713 7),(R Z6893 u98 98),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1931,Z3866,(R Z5748 u117 117)⟩,⟨(R u84 Z999 84),Z2423,(R Z5264 u117 117),Z5956⟩⟩,⟨⟨⟨Z293,Z6280,Z293,Z293⟩,(R u121 Z1268 121),(R u126 (R u121 Z2997 121) 126),Z5457⟩,⟨⟨(R u76 Z584 76),(R Z6534 u28 28),(R u76 Z584 76),(R u76 Z584 76)⟩,(R Z1577 u63 63),Z3420,(R (R Z5642 u63 63) u127 127)⟩,⟨⟨(R u71 Z749 71),(R Z7072 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u104 (R (R Z2079 u100 100) u103 103) 104),Z4935,(R (R Z5773 u63 63) u127 127)⟩,⟨Z1046,(R u104 Z2491 104),(R (R (R Z5291 u63 63) u109 109) u127 127),(R Z5998 u98 98)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6354 u85 85),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1358,(R Z3121 u116 116),(R (R Z5507 u63 63) u127 127)⟩,⟨⟨Z606,(R Z6596 u116 116),Z606,Z606⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3500,(R (R Z5673 u100 100) u107 107)⟩,⟨⟨(R u76 Z796 76),(R (R Z7591 u28 28) u101 101),(R u76 Z796 76),(R u76 Z796 76)⟩,Z2202,Z5045,(R Z5800 u107 107)⟩,⟨(R (R Z1127 u85 85) u94 94),(R (R u115 (R Z2661 u113 113) 115) u116 116),(R Z5323 u117 117),(R Z6054 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6154,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1191,(R (R Z2850 u51 51) u63 63),(R (R Z5381 u63 63) u127 127)⟩,⟨⟨(R u1 Z398 1),(R Z6428 u101 101),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u76 Z1423 76),Z3317,(R Z5552 u107 107)⟩,⟨⟨Z679,(R Z6710 u116 116),Z679,Z679⟩,Z1833,Z3637,Z5715⟩,⟨(R u84 Z905 84),(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z5231 u117 117),(R (R Z5851 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z6224,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,Z1223,(R u57 Z2946 57),(R (R Z5417 u63 63) u127 127)⟩,⟨⟨(R u76 Z525 76),(R (R Z6486 u85 85) u116 116),(R u76 Z525 76),(R u76 Z525 76)⟩,Z1461,Z3373,(R (R Z5586 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z6899 u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R Z4249 u63 63) u127 127),(R (R Z5752 u63 63) u127 127)⟩,⟨(R u84 Z1007 84),(R (R (R Z2451 u103 103) u109 109) u127 127),Z5270,Z5964⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6296,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u57 Z3034 57),(R (R Z5472 u63 63) u127 127)⟩,⟨⟨(R u76 Z588 76),(R Z6554 u28 28),(R u76 Z588 76),(R u76 Z588 76)⟩,Z1581,Z3427,(R (R Z5652 u63 63) u127 127)⟩,⟨⟨Z772,(R Z7253 u28 28),Z772,Z772⟩,(R u57 Z2095 57),(R (R Z4965 u63 63) u127 127),(R Z5784 u117 117)⟩,⟨Z1077,(R u57 Z2512 57),Z5301,Z6018⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6364 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1364 u28 28) u155 155),(R u126 Z3197 126),(R Z5517 u117 117)⟩,⟨⟨Z620,(R Z6614 u98 98),Z620,Z620⟩,Z1637,Z3506,(R (R Z5680 u100 100) u109 109)⟩,⟨⟨(R u76 Z801 76),(R Z7596 u28 28),(R u76 Z801 76),(R u76 Z801 76)⟩,Z2243,(R (R Z5056 u63 63) u127 127),(R Z5805 u107 107)⟩,⟨(R u7 Z1135 7),Z2683,(R (R Z5351 u63 63) u127 127),(R Z6064 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6168,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1203 u20 20),Z2885,(R (R (R Z5389 u63 63) u107 107) u127 127)⟩,⟨⟨Z459,Z6448,Z459,Z459⟩,(R u84 Z1429 84),Z3321,(R Z5560 u109 109)⟩,⟨⟨(R Z699 u94 94),Z6885,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1873,Z3666,(R Z5722 u107 107)⟩,⟨(R Z938 u20 20),(R u126 Z2388 126),(R (R Z5246 u63 63) u127 127),(R (R (R Z5859 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6240,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1228,(R u121 Z2950 121),Z5429⟩,⟨⟨(R u76 Z575 76),Z6498,(R u76 Z575 76),(R u76 Z575 76)⟩,(R (R Z1497 u85 85) u94 94),Z3382,(R (R Z5607 u63 63) u127 127)⟩,⟨⟨(R u71 Z733 71),(R Z6936 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u7 Z1992 7),Z4457,(R Z5759 u107 107)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z5278 u107 107),Z5978⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z6312 u28 28),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1336 u94 94),Z3071,(R (R (R Z5487 u63 63) u109 109) u127 127)⟩,⟨⟨(R u76 Z592 76),(R (R Z6564 u28 28) u116 116),(R u76 Z592 76),(R u76 Z592 76)⟩,(R Z1601 u127 127),Z3445,(R (R (R Z5662 u63 63) u100 100) u127 127)⟩,⟨⟨Z782,(R Z7358 u28 28),Z782,Z782⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z5001 u63 63) u100 100) u127 127),(R (R Z5788 u63 63) u127 127)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z2582 u54 54) u58 58) u178 178),Z5310,Z6028⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6380 u101 101),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1373,(R u126 Z3202 126),(R Z5525 u100 100)⟩,⟨⟨Z628,(R Z6626 u98 98),Z628,Z628⟩,(R Z1653 u94 94),Z3524,(R Z5691 u100 100)⟩,⟨⟨(R u1 Z817 1),(R (R Z7764 u28 28) u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2248,Z5211,(R (R (R Z5815 u63 63) u107 107) u127 127)⟩,⟨(R u7 Z1143 7),Z2738,(R Z5360 u100 100),Z6092⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6184,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1212,(R u104 Z2914 104),(R Z5399 u117 117)⟩,⟨⟨(R u76 Z482 76),(R (R Z6456 u28 28) u85 85),(R u76 Z482 76),(R u76 Z482 76)⟩,(R u84 (R u76 Z1434 76) 84),Z3325,Z5566⟩,⟨⟨(R Z704 u94 94),(R Z6889 u85 85),(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1894 u33 33),Z3823,(R (R (R Z5731 u63 63) u109 109) u127 127)⟩,⟨(R u115 (R u84 Z950 84) 115),(R u126 Z2394 126),(R Z5256 u100 100),(R (R (R Z5870 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨Z269,(R Z6256 u28 28),Z269,Z269⟩,(R u57 Z1242 57),(R u121 Z2960 121),(R (R Z5445 u100 100) u107 107)⟩,⟨⟨(R u76 Z580 76),Z6518,(R u76 Z580 76),(R u76 Z580 76)⟩,Z1555,Z3388,(R (R (R Z5624 u63 63) u107 107) u127 127)⟩,⟨⟨(R u71 Z742 71),Z7006,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u104 Z2072 104),(R (R Z4669 u63 63) u127 127),(R Z5766 u109 109)⟩,⟨(R (R u84 Z1022 84) u116 116),(R u104 Z2482 104),(R (R (R Z5284 u63 63) u107 107) u127 127),Z5988⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6340,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1340 u94 94),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z5498 u63 63) u127 127)⟩,⟨⟨(R u76 Z597 76),(R Z6580 u101 101),(R u76 Z597 76),(R u76 Z597 76)⟩,(R Z1605 u127 127),Z3471,(R (R Z5668 u100 100) u117 117)⟩,⟨⟨Z788,(R (R Z7568 u28 28) u85 85),Z788,Z788⟩,(R (R Z2186 u98 98) u105 105),(R Z5026 u107 107),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127)⟩,⟨Z1118,(R (R (R Z2610 u98 98) u113 113) u116 116),Z5316,Z6044⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6400,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1388,(R u126 (R Z3210 u94 94) 126),(R Z5530 u100 100)⟩,⟨⟨(R (R (R Z650 u69 69) u73 73) u109 109),(R (R Z6668 u101 101) u116 116),(R (R (R Z650 u69 69) u73 73) u109 109),(R (R (R Z650 u69 69) u73 73) u109 109)⟩,(R Z1658 u94 94),Z3548,(R (R (R Z5697 u63 63) u100 100) u127 127)⟩,⟨Z864,Z2256,Z5215,(R (R (R Z5827 u63 63) u109 109) u127 127)⟩,⟨(R u7 Z1149 7),(R u126 Z2813 126),(R Z5364 u107 107),Z6112⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19225 ok19225)
